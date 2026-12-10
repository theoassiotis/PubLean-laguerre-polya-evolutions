module

public import OV.Coordinates
public import OV.CanonicalProduct

@[expose] public section

open Filter Finset
open scoped Topology

namespace OV
namespace Tuple

/-- Positive and negative coordinates give the first signed moment in Definition 2.3. -/
theorem sum_split {N : ℕ} (x : Tuple N) :
    (∑ i : Fin N, x.pos i) - (∑ i : Fin N, x.neg i) = x.sum := by
  simp only [pos_fin, neg_fin]
  have he := Equiv.sum_comp Fin.revPerm (fun i : Fin N => max (-x.x i) 0)
  change (∑ i : Fin N, max (-x.x i.rev) 0) = _ at he
  rw [he, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases le_total (x.x i) 0 with hi | hi
  · rw [max_eq_right hi, max_eq_left (_root_.neg_nonneg.mpr hi)]
    ring
  · rw [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi)]
    ring

/-- Splitting signs preserves the polynomial exactly, including zero entries
and repeated entries. -/
theorem polynomial_split {N : ℕ} (x : Tuple N) (z : ℂ) :
    x.polynomial z = (∏ i : Fin N, (1 - z * (x.pos i : ℂ))) *
      (∏ i : Fin N, (1 + z * (x.neg i : ℂ))) := by
  have he := Equiv.prod_comp Fin.revPerm (fun i : Fin N => (1 + z * ((max (-x.x i) 0 : ℝ) : ℂ)))
  simp only [pos_fin, neg_fin]
  change (∏ i : Fin N, (1 + z * ((max (-x.x i.rev) 0 : ℝ) : ℂ))) = _ at he
  rw [he, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rcases le_total (x.x i) 0 with hi | hi
  · rw [max_eq_right hi, max_eq_left (_root_.neg_nonneg.mpr hi)]
    simp [sub_eq_add_neg]
  · rw [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi)]
    simp [sub_eq_add_neg]

/-- Extracting the linear exponential from a finite product. -/
theorem prod_factor_eq_polynomial {N : ℕ} (x : Tuple N) (z : ℂ) :
    (∏ i : Fin N, factor (z * (x.x i : ℂ))) =
      x.polynomial z * Complex.exp (z * (x.sum : ℂ)) := by
  simp only [factor, Finset.prod_mul_distrib, ← Complex.exp_sum,
    ← Finset.mul_sum, ← Complex.ofReal_sum]
  rfl

end Tuple
end OV
