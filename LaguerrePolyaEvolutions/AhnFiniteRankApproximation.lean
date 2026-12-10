module

public import GLNSpde.Entire.PositiveApproximation
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-! The finite GL approximations preserve a zero tail for exact-mass states. -/

@[expose] public section

open GLNSpde GLNSpde.Draft
open scoped BigOperators

namespace LaguerrePolyaEvolutions

/-- The pinned positive approximation retains the zero tail of an exact-mass
state once the approximating rank contains the indicated coordinate. -/
theorem positiveApproximation_coordinate_eq_zero_of_exactMass (v : UpsilonPlus)
    (hMass : (∑' j, v.val.1 j) = v.val.2) (k : ℕ) (hk : v.val.1 k = 0)
    {n : ℕ} (i : Fin (n + 1)) (hi : k ≤ i.val) :
    (positiveApproximation v n).val i = 0 := by
  have htail (j : ℕ) (hj : k ≤ j) : v.val.1 j = 0 :=
    le_antisymm ((v.property.1.1 hj).trans_eq hk) (v.property.1.2 j)
  have hexcess : positiveApproximationExcess v n = 0 := by
    unfold positiveApproximationExcess
    rw [Fin.sum_univ_eq_sum_range, ← hMass, tsum_eq_sum (s := Finset.range (n + 1)), sub_self]
    intro j hj
    exact htail j (hi.trans (i.isLt.le.trans (Nat.le_of_not_gt (by simpa using hj))))
  simp [positiveApproximation, htail i.val hi, hexcess]

end LaguerrePolyaEvolutions
