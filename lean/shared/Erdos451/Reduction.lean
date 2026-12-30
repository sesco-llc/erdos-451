module

public import Erdos451.Application
public import Erdos451.Cluster
public import Erdos451.Fourier
public import Erdos451.Marks
public import Erdos451.Rational

@[expose] public section

/-!
# From the joint radical inequality to Erdős's upper bound

This file isolates the entire deduction with the exact public statement of
the upstream input. The final file instantiates that input with its proof.
-/

namespace Erdos451

open OAI.NumberTheory.Vojta.Unbounded.LinearForms

theorem simultaneous_of_marked (h : MarkedBound) : HitBound :=
  fun {_ _} => simultaneous_hits (clusterBound h)

/-- The short prime-avoidance conclusion needs only the joint radical bound. -/
theorem upper_of_joint (h : JointRadicalBound) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    (least k : ℝ) < Real.exp (ε * (k : ℝ)) :=
  upper_bound_of_hits (simultaneous_of_marked (markedBound (joint_of_oai h)))

end Erdos451

