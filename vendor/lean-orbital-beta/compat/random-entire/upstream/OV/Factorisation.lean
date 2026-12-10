module

public import OV.QuadraticProduct
public import OV.Split

@[expose] public section

open Filter Finset
open scoped Topology

namespace OV

/-- Relation between the intermediate genus-two product and equation (1). -/
theorem quadraticProduct_eq_canonicalProduct {a : ℕ → ℝ}
    (ha : Summable (fun i => (a i) ^ 2)) (z : ℂ) :
    quadraticProduct a z = canonicalProduct a z *
      Complex.exp (z ^ 2 / 2 * (↑(∑' i, (a i) ^ 2) : ℂ)) := by
  have hs : HasSum (fun i => ((a i) ^ 2 : ℂ)) (↑(∑' i, (a i) ^ 2) : ℂ) :=
    by simpa only [Complex.ofReal_pow] using Complex.hasSum_ofReal.mpr ha.hasSum
  have he := (hs.mul_left (z ^ 2 / 2)).cexp
  have hc := (canonicalProduct_hasProdLocallyUniformlyOn ha).hasProd (Set.mem_univ z)
  have hp := hc.mul he
  unfold quadraticProduct
  calc
    _ = ∏' i, factor (z * (a i : ℂ)) * Complex.exp (z ^ 2 / 2 * (↑((a i) ^ 2) : ℂ)) := by
      apply tprod_congr
      intro i
      simp only [quadraticFactor, factor, Complex.ofReal_pow]
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      ring
    _ = _ := by simpa only [Function.comp_apply, Complex.ofReal_pow] using hp.tprod_eq

/-- Re-expression of equation (1) with the quadratic term extracted from the tail. -/
theorem E_eq_quadraticProduct (ω : Parameters) (z : ℂ) :
    E ω z = Complex.exp (-(ω.gamma1 : ℂ) * z - (ω.delta : ℂ) / 2 * z ^ 2) *
      quadraticProduct ω.pos z * quadraticProduct (fun i => -ω.neg i) z := by
  have hn : Summable (fun i => (-ω.neg i) ^ 2) := by simpa using ω.neg_sq_summable
  rw [quadraticProduct_eq_canonicalProduct ω.pos_sq_summable,
    quadraticProduct_eq_canonicalProduct hn]
  simp only [neg_sq]
  have hδ : (ω.delta : ℂ) = (ω.gamma2 : ℂ) +
      (↑(∑' i, (ω.pos i) ^ 2) : ℂ) + (↑(∑' i, (ω.neg i) ^ 2) : ℂ) := by
    exact_mod_cast ω.delta_eq
  have he :
      Complex.exp (-(ω.gamma1 : ℂ) * z - (ω.delta : ℂ) / 2 * z ^ 2) *
        Complex.exp (z ^ 2 / 2 * (↑(∑' i, (ω.pos i) ^ 2) : ℂ)) *
        Complex.exp (z ^ 2 / 2 * (↑(∑' i, (ω.neg i) ^ 2) : ℂ)) =
      Complex.exp (-(ω.gamma1 : ℂ) * z - (ω.gamma2 : ℂ) / 2 * z ^ 2) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [hδ]
    ring
  unfold E
  rw [← he]
  ring

namespace Tuple

/-- The same re-expression for finite tuples. -/
theorem polynomial_eq_quadraticProduct {N : ℕ} (x : Tuple N) (z : ℂ) :
    x.polynomial z = Complex.exp (-(x.sum : ℂ) * z - (x.sumSq : ℂ) / 2 * z ^ 2) *
      quadraticProduct x.pos z * quadraticProduct (fun i => -x.neg i) z := by
  have hp : quadraticProduct x.pos z = ∏ i : Fin N, quadraticFactor (z * (x.pos i : ℂ)) := by
    unfold quadraticProduct
    rw [tprod_eq_prod (s := range N) (by
      intro i hi
      simp only [mem_range, not_lt] at hi
      simp [x.pos_of_ge hi, quadraticFactor])]
    exact (Fin.prod_univ_eq_prod_range (fun i => quadraticFactor (z * (x.pos i : ℂ))) N).symm
  have hn : quadraticProduct (fun i => -x.neg i) z =
      ∏ i : Fin N, quadraticFactor (z * (-x.neg i : ℂ)) := by
    unfold quadraticProduct
    rw [tprod_eq_prod (s := range N) (by
      intro i hi
      simp only [mem_range, not_lt] at hi
      simp [x.neg_of_ge hi, quadraticFactor])]
    simp only [Complex.ofReal_neg]
    exact (Fin.prod_univ_eq_prod_range (fun i => quadraticFactor (z * (-x.neg i : ℂ))) N).symm
  rw [hp, hn]
  simp only [quadraticFactor, Finset.prod_mul_distrib, ← Complex.exp_sum]
  have he :
      Complex.exp (-(x.sum : ℂ) * z - (x.sumSq : ℂ) / 2 * z ^ 2) *
        Complex.exp (∑ i : Fin N, (z * (x.pos i : ℂ) + (z * (x.pos i : ℂ)) ^ 2 / 2)) *
        Complex.exp (∑ i : Fin N, (z * (-x.neg i : ℂ) + (z * (-x.neg i : ℂ)) ^ 2 / 2)) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    have hsum : (∑ i : Fin N, (x.pos i : ℂ)) - (∑ i : Fin N, (x.neg i : ℂ)) = (x.sum : ℂ) := by
      exact_mod_cast x.sum_split
    have hsq : (∑ i : Fin N, (x.pos i : ℂ) ^ 2) +
        (∑ i : Fin N, (x.neg i : ℂ) ^ 2) = (x.sumSq : ℂ) := by
      exact_mod_cast x.sumSq_split
    have hz : -(x.sum : ℂ) * z - (x.sumSq : ℂ) / 2 * z ^ 2 +
        (∑ i : Fin N, (z * (x.pos i : ℂ) + (z * (x.pos i : ℂ)) ^ 2 / 2)) +
        (∑ i : Fin N, (z * (-x.neg i : ℂ) + (z * (-x.neg i : ℂ)) ^ 2 / 2)) = 0 := by
      simp only [mul_neg, neg_sq, mul_pow, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        ← Finset.mul_sum, ← Finset.sum_div]
      rw [← hsum, ← hsq]
      ring
    rw [hz, Complex.exp_zero]
  rw [x.polynomial_split]
  simp only [mul_neg, sub_neg_eq_add]
  calc
    _ = 1 * ((∏ i : Fin N, (1 - z * (x.pos i : ℂ))) *
      (∏ i : Fin N, (1 + z * (x.neg i : ℂ)))) := by ring
    _ = _ := by rw [← he]; simp only [mul_neg]; ring

end Tuple
end OV
