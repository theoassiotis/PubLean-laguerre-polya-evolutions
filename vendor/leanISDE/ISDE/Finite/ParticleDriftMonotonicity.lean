import ISDE.Finite.VandermondeTransform
import LaguerreGeneral.Internal.FinitePairSums
import Mathlib.Algebra.Order.Chebyshev

/-! A one-sided square-distance estimate for the singular drift of (4)
in arXiv:2408.00717v2. The paired estimate is independent of the size of
the two positive gaps and remains uniform when a gap tends to zero. -/

open Finset
open scoped BigOperators

namespace ISDE.Finite

open LaguerreGeneral.Internal

private theorem gapRatio_sub_le_sq (a b u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    (u-v) * (a^2/u-b^2/v) ≤ (a-b)^2 := by
  have he : (a-b)^2 - (u-v)*(a^2/u-b^2/v) = (a*v-b*u)^2/(u*v) := by
    field_simp [hu.ne', hv.ne']
    ring
  exact sub_nonneg.mp (he ▸ div_nonneg (sq_nonneg _) (mul_nonneg hu.le hv.le))

/-- The difference of two opposite pair forces contributes at most the
product of the two coordinate differences. Both rows can be arbitrarily
close to collision. -/
theorem particleInteraction_pair_difference_le (p q r s : ℝ)
    (hpq : q < p) (hrs : s < r) :
    ((p-r)-(q-s)) * (p*q/(p-q) - r*s/(r-s)) ≤ (p-r)*(q-s) := by
  have hu : 0 < p-q := sub_pos.mpr hpq
  have hv : 0 < r-s := sub_pos.mpr hrs
  have hp : p*q/(p-q) = ((p+q)^2/(p-q)-(p-q))/4 := by
    field_simp [hu.ne']
    ring
  have hr : r*s/(r-s) = ((r+s)^2/(r-s)-(r-s))/4 := by
    field_simp [hv.ne']
    ring
  have h := gapRatio_sub_le_sq (p+q) (r+s) (p-q) (r-s) hu hv
  have he : ((p-r)-(q-s)) * (p*q/(p-q) - r*s/(r-s)) =
      (((p-q)-(r-s))*((p+q)^2/(p-q)-(r+s)^2/(r-s)) - ((p-q)-(r-s))^2)/4 := by
    rw [hp, hr]
    ring
  rw [he]
  linarith only [h, show ((p+q)-(r+s))^2 - ((p-q)-(r-s))^2 = 4*((p-r)*(q-s)) by ring]

private theorem pair_product_sum_le {N : ℕ} (d : Fin N → ℝ) :
    (∑ i, ∑ j ∈ univ.filter (i < ·), d i*d j) ≤
      ((N:ℝ)-1)/2 * ∑ i, d i^2 := by
  have hc := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin N))) (f := d)
  simp only [card_univ, Fintype.card_fin] at hc
  have he : (∑ i, d i)^2 = (∑ i, d i^2) +
      2*(∑ i, ∑ j ∈ univ.filter (i < ·), d i*d j) := by
    rw [pow_two, Fintype.sum_mul_sum, sum_sum_eq_diagonal_add_lt_pair]
    simp only [pow_two]
    congr 1
    rw [mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he] at hc
  calc
    _ ≤ ((N:ℝ)*(∑ i, d i^2) - (∑ i, d i^2))/2 := by linarith
    _ = _ := by ring

/-- One-sided Lipschitz bound in squared Euclidean distance for the exact
unscaled drift. The hypothesis is strict ordering of each row. Positivity
and a quantitative separation are unnecessary. -/
theorem unscaledInteractingDrift_oneSided {N : ℕ} (η : ℝ)
    (x y : Fin N → ℝ) (hx : StrictAnti x) (hy : StrictAnti y) :
    (∑ i, (x i-y i)*(unscaledInteractingDrift η x i - unscaledInteractingDrift η y i)) ≤
      ((N:ℝ)-1-η)/2 * ∑ i, (x i-y i)^2 := by
  let d (i : Fin N) := x i-y i
  let F (i j : Fin N) := d i*(interaction x i j - interaction y i j)
  have hsum :
      (∑ i, d i*(unscaledInteractingDrift η x i - unscaledInteractingDrift η y i)) =
        -(η/2)*(∑ i, d i^2) + ∑ i, ∑ j, F i j := by
    rw [mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [unscaledInteractingDrift, unscaledInteractingDrift]
    have he : (∑ j, F i j) = d i*((∑ j, interaction x i j) - ∑ j, interaction y i j) := by
      simp only [F, ← mul_sum, sum_sub_distrib]
    rw [he]
    dsimp [d]
    ring
  have hpair (i j : Fin N) (hij : i < j) : F i j + F j i ≤ d i*d j := by
    have h₁ : j ≠ i := hij.ne.symm
    have h₂ : i ≠ j := hij.ne
    have hswap (z : Fin N → ℝ) : z j*z i/(z j-z i) = -(z i*z j/(z i-z j)) := by
      rw [show z j-z i = -(z i-z j) by ring, div_neg, mul_comm (z j) (z i)]
    simp only [F, interaction, ite_eq_right h₁, ite_eq_right h₂, hswap]
    rw [show d i*(x i*x j/(x i-x j) - y i*y j/(y i-y j)) +
          d j*(-(x i*x j/(x i-x j)) - -(y i*y j/(y i-y j))) =
        (d i-d j)*(x i*x j/(x i-x j) - y i*y j/(y i-y j)) by ring]
    exact particleInteraction_pair_difference_le _ _ _ _ (hx hij) (hy hij)
  have hdiag : (∑ i, F i i) = 0 := by simp [F, interaction]
  have hTail : (∑ i, ∑ j, F i j) ≤ (((N:ℝ)-1)/2) * ∑ i, d i^2 := by
    rw [sum_sum_eq_diagonal_add_lt_pair, hdiag, zero_add]
    apply le_trans _ (pair_product_sum_le d)
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j hj
    exact hpair i j (Finset.mem_filter.mp hj).2
  change (∑ i, d i*(unscaledInteractingDrift η x i - unscaledInteractingDrift η y i)) ≤
    ((N:ℝ)-1-η)/2 * ∑ i, d i^2
  rw [hsum]
  linarith only [hTail, show
    -(η/2)*(∑ i, d i^2) + ((N:ℝ)-1)/2 * (∑ i, d i^2) =
      ((N:ℝ)-1-η)/2 * (∑ i, d i^2) by ring]

/-- The complete square-distance drift from Itô with common diagonal
drivers, including the exact quadratic-variation term of (4). -/
theorem unscaledInteractingDrift_squareDistance_drift_le {N : ℕ} (η : ℝ)
    (x y : Fin N → ℝ) (hx : StrictAnti x) (hy : StrictAnti y) :
    (∑ i, (2*(x i-y i)*(unscaledInteractingDrift η x i - unscaledInteractingDrift η y i) +
        (x i-y i)^2)) ≤ ((N:ℝ)-η) * ∑ i, (x i-y i)^2 := by
  have h := unscaledInteractingDrift_oneSided η x y hx hy
  rw [sum_add_distrib]
  have he : (∑ i, 2*(x i-y i)*(unscaledInteractingDrift η x i - unscaledInteractingDrift η y i)) =
      2*(∑ i, (x i-y i)*(unscaledInteractingDrift η x i - unscaledInteractingDrift η y i)) := by
    rw [mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he]
  linarith only [h, show
    2*(((N:ℝ)-1-η)/2 * ∑ i, (x i-y i)^2) + (∑ i, (x i-y i)^2) =
      ((N:ℝ)-η) * ∑ i, (x i-y i)^2 by ring]

end ISDE.Finite
