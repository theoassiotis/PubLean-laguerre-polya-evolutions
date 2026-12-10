module

public import OV.HuaArgumentBounds
public import OV.LaguerreProductIdentities

/-! # Modulus and principal-argument identities in the Hua chart -/

@[expose] public section

open Finset

namespace OV.Orbital

noncomputable def huaScale {N : ℕ} (r : Fin (N + 1) → ℝ) : ℝ := 1 + ∑ i : Fin N, r i.castSucc

noncomputable def huaTrace {N : ℕ} (r : Fin (N + 1) → ℝ) : ℝ := r (Fin.last N)

theorem huaScale_pos {N : ℕ} (r : Fin (N + 1) → ℝ) (hr : r ∈ HuaDomain N) : 0 < huaScale r := by
  have h : 0 ≤ ∑ i : Fin N, r i.castSucc := Finset.sum_nonneg (fun i _ => (hr i).le)
  dsimp [huaScale]
  linarith

theorem huaRootMap_modulus_product {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x)
    (y : Fin (N + 1) → ℝ) (hy : y ∈ UpperGapCoordinates x) :
    (∏ j, (1 + (y j)^2)) = (∏ i, (1 + (x.x i)^2)) *
      ((huaScale (huaRootMap x y))^2 + (huaTrace (huaRootMap x y))^2) := by
  have he := congrArg Complex.normSq (huaRootMap_complex_product x hx y hy)
  simpa [map_prod, map_mul, Complex.normSq_apply, huaLinearFactor, huaScale, huaTrace,
    Complex.mul_re, Complex.mul_im, sq] using he

theorem arg_hua_complex (A u : ℝ) (hA : 0 < A) :
    Complex.arg ((A : ℂ) + Complex.I * (u : ℂ)) = Real.arctan (u / A) := by
  have he : (A : ℂ) + Complex.I * (u : ℂ) = (A : ℂ) * (1 + Complex.I * ((u / A : ℝ) : ℂ)) := by
    push_cast
    field_simp [hA.ne']
  rw [he, Complex.arg_real_mul _ hA, OV.Ensembles.arg_one_add_I_mul]

/-- The logarithm is taken after subtracting the sums. Interlacing keeps
its imaginary part inside the principal strip, so no branch is lost. -/
theorem huaRootMap_log_difference {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x)
    (y : Fin (N + 1) → ℝ) (hy : y ∈ UpperGapCoordinates x) :
    (∑ j, Complex.log (huaLinearFactor (y j))) - ∑ i, Complex.log (huaLinearFactor (x.x i)) =
      Complex.log ((huaScale (huaRootMap x y) : ℂ) +
        Complex.I * (huaTrace (huaRootMap x y) : ℂ)) := by
  let L := (∑ j, Complex.log (huaLinearFactor (y j))) - ∑ i, Complex.log (huaLinearFactor (x.x i))
  have hIm : L.im = (∑ j, Real.arctan (y j)) - ∑ i, Real.arctan (x.x i) := by
    simp [L, Complex.log_im, huaLinearFactor, OV.Ensembles.arg_one_add_I_mul]
  have hb := interlacing_arctan_sum_bounds x y hy
  have he : Complex.exp L = (huaScale (huaRootMap x y) : ℂ) +
      Complex.I * (huaTrace (huaRootMap x y) : ℂ) := by
    dsimp only [L]
    rw [Complex.exp_sub, Complex.exp_sum, Complex.exp_sum]
    simp_rw [Complex.exp_log (huaLinearFactor_ne_zero _)]
    rw [huaRootMap_complex_product x hx y hy]
    exact mul_div_cancel_left₀ _ (Finset.prod_ne_zero_iff.mpr (fun i _ => huaLinearFactor_ne_zero _))
  have hl : Complex.log (Complex.exp L) = L := by
    apply Complex.log_exp <;> rw [hIm] <;> linarith [Real.pi_pos]
  rw [he] at hl
  exact hl.symm

theorem huaRootMap_arctan_sum {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x)
    (y : Fin (N + 1) → ℝ) (hy : y ∈ UpperGapCoordinates x) :
    (∑ j, Real.arctan (y j)) = (∑ i, Real.arctan (x.x i)) +
      Real.arctan (huaTrace (huaRootMap x y) / huaScale (huaRootMap x y)) := by
  have he := congrArg Complex.im (huaRootMap_log_difference x hx y hy)
  simp only [Complex.sub_im, Complex.im_sum, Complex.log_im] at he
  simp only [huaLinearFactor, OV.Ensembles.arg_one_add_I_mul] at he
  rw [arg_hua_complex _ _ (huaScale_pos _ (huaRootMap_pos x hx y hy))] at he
  linarith

end OV.Orbital
