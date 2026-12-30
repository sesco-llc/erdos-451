"""Compile selected proof graphs in empty, disjoint object directories."""

import argparse
import concurrent.futures as futures
import graphlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
PROJECTS = ["base", "refined"]
IMPORT = re.compile(
    r"^\s*(?:(?:public|meta|private)\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.]+)", re.M
)
STRICT = {"OAI", "Refined"}
LIBS = set("Mathlib Lean Std Init Batteries Qq Aesop Plausible".split())


def path(name):
    return Path(*name.split("."))


def sources():
    groups = {g: {} for g in PROJECTS}
    for line in (LEAN / "projects.tsv").read_text().splitlines():
        filename, selected = line.split("\t")
        name = ".".join(Path(filename).with_suffix("").parts[2:])
        for g in selected.split(","):
            if name in groups[g]:
                raise ValueError(f"duplicate {g} {name}")
            groups[g][name] = ROOT / filename
    return groups


def dependencies():
    manifest = json.loads((LEAN / "lake-manifest.json").read_text())
    env = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "ELAN_TOOLCHAIN"):
        env.pop(key, None)
    env["ELAN_TOOLCHAIN"] = (LEAN / "lean-toolchain").read_text().strip()
    env["LEAN_NUM_THREADS"] = "1"
    version = subprocess.check_output(["lean", "--version"], text=True, env=env)
    print(version.strip(), flush=True)
    if "5045d0056413266e57c625dcd7c365b10e377c52" not in version:
        raise ValueError("unexpected Lean revision")
    libs = []
    for pkg in manifest["packages"]:
        d = LEAN / ".lake/packages" / pkg["name"]
        if (
            subprocess.check_output(
                ["git", "rev-parse", "HEAD"], cwd=d, text=True
            ).strip()
            != pkg["rev"]
        ):
            raise ValueError(pkg["name"])
        subprocess.run(["git", "diff", "--quiet", "HEAD", "--"], check=True, cwd=d)
        libs.append(str(d / ".lake/build/lib/lean"))
    env["LEAN_PATH"] = os.pathsep.join(libs)
    return env


def plan(selected):
    # Intern a node only after all of its local dependencies have been interned.
    # No objects from earlier invocations are consulted.
    nodes, graph, owners = {}, {}, {}
    groups = sources()
    texts = {}
    for g in selected:
        files = groups[g]
        deps = {}
        for name, file in files.items():
            if file not in texts:
                texts[file] = file.read_text()
            deps[name] = sorted(
                {m for m in IMPORT.findall(texts[file]) if m.split(".")[0] not in LIBS}
            )
        keys = {}
        for name in graphlib.TopologicalSorter(deps).static_order():
            inputs = tuple(keys[m] for m in deps[name])
            identity = (name, files[name], inputs)
            n = keys[name] = nodes.setdefault(identity, len(nodes))
            graph[n] = inputs
            owners.setdefault(n, []).append(g)
    return graph, [(name, file, owners[n]) for (name, file, _), n in nodes.items()]


def compile_module(item, out, env):
    name, file, groups = item
    stem = out / groups[0] / path(name)
    stem.parent.mkdir(exist_ok=True, parents=True)
    flags = ["-j1", "-DwarningAsError=true"]
    if name.split(".")[0] in STRICT:
        flags.append("-DautoImplicit=false")
    cmd = [
        "lean",
        *flags,
        "-o",
        str(stem.with_suffix(".olean")),
        str(path(name).with_suffix(".lean")),
    ]
    local = dict(env, LEAN_PATH=str(out / groups[0]) + os.pathsep + env["LEAN_PATH"])
    log = stem.with_suffix(".log")
    with log.open("w") as handle:
        result = subprocess.run(
            cmd,
            cwd=file.parents[len(path(name).parts) - 1],
            env=local,
            stdout=handle,
            stderr=subprocess.STDOUT,
        )
    if result.returncode:
        raise RuntimeError(f"{name} ({result.returncode})\n{log.read_text()[-2000:]}")
    for g in groups[1:]:
        target = out / g / path(name).parent
        target.mkdir(parents=True, exist_ok=True)
        for f in stem.parent.glob(stem.name + ".*"):
            if f.is_file():
                shutil.copyfile(f, target / f.name)


def build(out, selected, jobs):
    env = dependencies()
    graph, items = plan(selected)
    out.mkdir(parents=True)
    order = graphlib.TopologicalSorter(graph)
    order.prepare()
    start = time.monotonic()
    done = 0
    failures = []
    with futures.ThreadPoolExecutor(jobs) as pool:
        pending = {}
        while True:
            for n in order.get_ready():
                pending[pool.submit(compile_module, items[n], out, env)] = n
            if not pending:
                break
            for f in futures.wait(pending, return_when=futures.FIRST_COMPLETED).done:
                n = pending.pop(f)
                if f.exception():
                    print(f.exception(), flush=True)
                    failures.append(n)
                    continue
                done += 1
                order.done(n)
                print(
                    f"{done}/{len(items)} {time.monotonic() - start:.1f}s {items[n][2][0]} {items[n][0]}",
                    flush=True,
                )
    if failures or done != len(items):
        raise RuntimeError(f"failed modules: {[items[n][0] for n in failures]}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--projects", nargs="+", choices=PROJECTS, default=PROJECTS)
    opt = parser.parse_args()
    build(opt.out.resolve(), opt.projects, opt.jobs)
