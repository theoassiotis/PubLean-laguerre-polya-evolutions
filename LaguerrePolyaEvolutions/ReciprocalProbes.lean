module

public import LaguerrePolyaEvolutions.CanonicalCoordinates
public import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! Reciprocal evaluations from Definitions 2.1 and 2.5, and their canonical-product
identities in (16), (19) and (29) of arXiv:2611.08073v1. -/

@[expose] public section

open Filter
open scoped BigOperators ComplexConjugate Topology

namespace LaguerrePolyaEvolutions

open GLNSpde.Draft

noncomputable def positiveProbe (g : EPlus) (s : ℝ) : ℝ :=
  (g.1.1 (-s : ℂ)).re⁻¹

noncomputable def signedProbe (g : E) (u : ℝ) : ℂ :=
  (g.1.1 (Complex.I * (u : ℂ)))⁻¹

theorem multipliable_positiveFactors (g : EPlus) (s : ℝ) :
    Multipliable (fun i => 1 + s * positiveRoot g i) :=
  Real.multipliable_one_add_of_summable ((summable_positiveRoot g).mul_left s)

theorem positive_eval_neg_real (g : EPlus) (s : ℝ) :
    g.1.1 (-s : ℂ) =
      ((Real.exp (s * positiveDust g) * ∏' i, (1 + s * positiveRoot g i) : ℝ) : ℂ) := by
  have h := (multipliable_positiveFactors g s).hasProd.map Complex.ofRealHom
    Complex.continuous_ofReal
  have hprod : (∏' i, (1 + (s : ℂ) * (positiveRoot g i : ℂ))) =
      ((∏' i, (1 + s * positiveRoot g i) : ℝ) : ℂ) := by
    have he : (∏' i, ((1 + s * positiveRoot g i : ℝ) : ℂ)) =
        ((∏' i, (1 + s * positiveRoot g i) : ℝ) : ℂ) := h.tprod_eq
    simpa only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul] using he
  rw [positive_eval, Complex.ofReal_mul, Complex.ofReal_exp, hprod.symm]
  simp only [Complex.ofReal_mul, neg_mul, sub_neg_eq_add, neg_neg, mul_comm (positiveDust g : ℂ)]

theorem positiveFactors_tprod_ge_one (g : EPlus) (s : ℝ) (hs : 0 ≤ s) :
    1 ≤ ∏' i, (1 + s * positiveRoot g i) :=
  le_hasProd_of_le_prod (multipliable_positiveFactors g s).hasProd fun _ =>
    Finset.one_le_prod₀ fun i _ => le_add_of_nonneg_right (mul_nonneg hs (positiveRoot_nonneg g i))

theorem positive_eval_neg_re_ge_one (g : EPlus) (s : ℝ) (hs : 0 ≤ s) :
    1 ≤ (g.1.1 (-s : ℂ)).re := by
  rw [positive_eval_neg_real, Complex.ofReal_re]
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (mul_nonneg hs (positiveDust_nonneg g)))
    (positiveFactors_tprod_ge_one g s hs)

theorem positiveProbe_pos (g : EPlus) (s : ℝ) (hs : 0 ≤ s) : 0 < positiveProbe g s :=
  inv_pos.mpr (lt_of_lt_of_le zero_lt_one (positive_eval_neg_re_ge_one g s hs))

theorem positiveProbe_le_one (g : EPlus) (s : ℝ) (hs : 0 ≤ s) : positiveProbe g s ≤ 1 :=
  inv_le_one_of_one_le₀ (positive_eval_neg_re_ge_one g s hs)

theorem positiveProbe_eq_prod (g : EPlus) (s : ℝ) (hs : 0 ≤ s) :
    positiveProbe g s =
      Real.exp (-s * positiveDust g) * ∏' i, (1 + s * positiveRoot g i)⁻¹ := by
  rw [positiveProbe, positive_eval_neg_real, Complex.ofReal_re, mul_inv, ← Real.exp_neg]
  have hne : (∏' i, (1 + s * positiveRoot g i)) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le zero_lt_one
      (positiveFactors_tprod_ge_one g s hs))
  rw [← (multipliable_positiveFactors g s).tprod_inv₀ hne]
  congr 2
  ring

theorem continuous_positiveProbe (s : ℝ) (hs : 0 ≤ s) :
    Continuous (fun g => positiveProbe g s) := by
  have h : Continuous (fun g : EPlus => (g.1.1 (-s : ℂ)).re) :=
    Complex.continuous_re.comp ((continuous_eval_const _).comp
      (continuous_subtype_val.comp continuous_subtype_val))
  exact h.inv₀ fun g => ne_of_gt (lt_of_lt_of_le zero_lt_one (positive_eval_neg_re_ge_one g s hs))

theorem signedFactors_hasProd (g : E) (z : ℂ) :
    HasProd (fun i => canonicalFactor (signedRoot g i) z)
      (∏' i, canonicalFactor (signedRoot g i) z) := by
  have h := (OV.canonicalProduct_hasProdLocallyUniformlyOn (summable_signedRoot_sq g)).hasProd
    (Set.mem_univ z)
  exact (show Multipliable (fun i => canonicalFactor (signedRoot g i) z) by
    simpa only [OV.factor, canonicalFactor] using h.multipliable).hasProd

private theorem normSq_canonicalFactor_imaginary (a u : ℝ) :
    Complex.normSq (canonicalFactor a (Complex.I * (u : ℂ))) = 1 + a ^ 2 * u ^ 2 := by
  rw [canonicalFactor, map_mul, Complex.normSq_eq_norm_sq (Complex.exp _), Complex.norm_exp]
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, mul_zero, sub_zero, Real.exp_zero, one_pow, mul_one]
  rw [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, one_mul, mul_zero, sub_zero, zero_sub, zero_add]
  ring

theorem signed_eval_imaginary_normSq (g : E) (u : ℝ) :
    Complex.normSq (g.1.1 (Complex.I * (u : ℂ))) =
      Real.exp (signedGaussian g * u ^ 2) * ∏' i, (1 + (signedRoot g i) ^ 2 * u ^ 2) := by
  rw [signed_eval, map_mul]
  have h := (signedFactors_hasProd g (Complex.I * (u : ℂ))).map Complex.normSq
    Complex.continuous_normSq
  have hprod := h.tprod_eq
  simp only [Function.comp_apply, normSq_canonicalFactor_imaginary] at hprod
  rw [← hprod]
  congr 1
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp, ← Real.exp_nat_mul]
  congr 1
  rw [mul_pow, Complex.I_sq]
  simp [Complex.sub_re, Complex.mul_re, Complex.neg_re, pow_two]
  ring

theorem signed_eval_imaginary_normSq_ge_one (g : E) (u : ℝ) :
    1 ≤ Complex.normSq (g.1.1 (Complex.I * (u : ℂ))) := by
  rw [signed_eval_imaginary_normSq]
  exact one_le_mul_of_one_le_of_one_le
    (Real.one_le_exp (mul_nonneg (signedGaussian_nonneg g) (sq_nonneg u)))
    (le_hasProd_of_le_prod
      (Real.multipliable_one_add_of_summable ((summable_signedRoot_sq g).mul_right (u ^ 2))).hasProd
      fun _ => Finset.one_le_prod₀ fun i _ =>
        le_add_of_nonneg_right (mul_nonneg (sq_nonneg (signedRoot g i)) (sq_nonneg u)))

theorem signed_eval_imaginary_ne_zero (g : E) (u : ℝ) :
    g.1.1 (Complex.I * (u : ℂ)) ≠ 0 := by
  intro he
  have h := signed_eval_imaginary_normSq_ge_one g u
  rw [he, map_zero] at h
  norm_num at h

theorem signedFactors_imaginary_tprod_ne_zero (g : E) (u : ℝ) :
    (∏' i, canonicalFactor (signedRoot g i) (Complex.I * (u : ℂ))) ≠ 0 := by
  intro h
  apply signed_eval_imaginary_ne_zero g u
  rw [signed_eval, h, mul_zero]

private theorem canonicalFactor_imaginary_inv (a u : ℝ) :
    (canonicalFactor a (Complex.I * (u : ℂ)))⁻¹ =
      Complex.exp (-Complex.I * (u : ℂ) * (a : ℂ)) /
        (1 - Complex.I * (u : ℂ) * (a : ℂ)) := by
  rw [canonicalFactor, mul_inv, ← Complex.exp_neg, div_eq_mul_inv]
  ring_nf

theorem signedReciprocalFactors_hasProd (g : E) (u : ℝ) :
    HasProd (fun i => Complex.exp (-Complex.I * (u : ℂ) * (signedRoot g i : ℂ)) /
      (1 - Complex.I * (u : ℂ) * (signedRoot g i : ℂ)))
      (∏' i, (Complex.exp (-Complex.I * (u : ℂ) * (signedRoot g i : ℂ)) /
        (1 - Complex.I * (u : ℂ) * (signedRoot g i : ℂ)))) := by
  have h := (signedFactors_hasProd g (Complex.I * (u : ℂ))).inv₀
    (signedFactors_imaginary_tprod_ne_zero g u)
  simp only [canonicalFactor_imaginary_inv] at h
  exact h.multipliable.hasProd

theorem signedProbe_eq_prod (g : E) (u : ℝ) :
    signedProbe g u =
      Complex.exp (Complex.I * (u : ℂ) * (signedGamma g : ℂ) -
        (signedGaussian g : ℂ) * (u : ℂ) ^ 2 / 2) *
      ∏' i, (Complex.exp (-Complex.I * (u : ℂ) * (signedRoot g i : ℂ)) /
        (1 - Complex.I * (u : ℂ) * (signedRoot g i : ℂ))) := by
  rw [signedProbe, signed_eval, mul_inv, ← Complex.exp_neg]
  rw [← (signedFactors_hasProd g (Complex.I * (u : ℂ))).multipliable.tprod_inv₀
    (signedFactors_imaginary_tprod_ne_zero g u)]
  congr 1
  · congr 1
    rw [mul_pow, Complex.I_sq]
    ring
  · simp only [canonicalFactor_imaginary_inv]

theorem continuous_signedProbe (u : ℝ) : Continuous (fun g => signedProbe g u) :=
  ((continuous_eval_const _).comp
    (continuous_subtype_val.comp continuous_subtype_val)).inv₀
      (fun g => signed_eval_imaginary_ne_zero g u)

theorem norm_signedProbe_le_one (g : E) (u : ℝ) : ‖signedProbe g u‖ ≤ 1 := by
  rw [signedProbe, norm_inv]
  apply inv_le_one_of_one_le₀
  have h := signed_eval_imaginary_normSq_ge_one g u
  rw [Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg (g.1.1 (Complex.I * (u : ℂ)))]

private theorem one_add_sum_le_prod {ι : Type*} (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i)
    (s : Finset ι) : 1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have hsum : 0 ≤ ∑ j ∈ s, f j := Finset.sum_nonneg fun j _ => hf j
    have hmul := mul_le_mul_of_nonneg_left ih (add_nonneg zero_le_one (hf i))
    nlinarith [mul_nonneg (hf i) hsum]

private theorem one_add_tsum_le_tprod {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hs : Summable f) : 1 + ∑' i, f i ≤ ∏' i, (1 + f i) := by
  have hsum := hs.hasSum.tendsto_sum_nat.const_add (1 : ℝ)
  have hprod := (Real.multipliable_one_add_of_summable hs).hasProd.tendsto_prod_nat
  exact le_of_tendsto_of_tendsto' hsum hprod fun n => one_add_sum_le_prod f hf (Finset.range n)

/-- The canonical product gives the exact squared modulus in (19). -/
theorem norm_signedProbe_sq_eq_prod (g : E) (u : ℝ) :
    ‖signedProbe g u‖ ^ 2 = Real.exp (-signedGaussian g * u ^ 2) *
      ∏' i, (1 + (signedRoot g i) ^ 2 * u ^ 2)⁻¹ := by
  rw [signedProbe, norm_inv, inv_pow, ← Complex.normSq_eq_norm_sq,
    signed_eval_imaginary_normSq, mul_inv, ← Real.exp_neg, neg_mul]
  have hm := Real.multipliable_one_add_of_summable
    ((summable_signedRoot_sq g).mul_right (u ^ 2))
  have hle : 1 ≤ ∏' i, (1 + (signedRoot g i) ^ 2 * u ^ 2) :=
    le_hasProd_of_le_prod hm.hasProd fun _ => Finset.one_le_prod₀ fun i _ =>
      le_add_of_nonneg_right (mul_nonneg (sq_nonneg (signedRoot g i)) (sq_nonneg u))
  rw [hm.tprod_inv₀ (ne_of_gt (zero_lt_one.trans_le hle))]

/-- The last bound of (19), with the full second coordinate `δ`. -/
theorem norm_signedProbe_sq_le (g : E) (u : ℝ) :
    ‖signedProbe g u‖ ^ 2 ≤ (1 + signedDelta g * u ^ 2)⁻¹ := by
  have hsum : 0 ≤ (∑' i, (signedRoot g i) ^ 2) * u ^ 2 :=
    mul_nonneg (tsum_nonneg fun i => sq_nonneg (signedRoot g i)) (sq_nonneg u)
  have hq := mul_nonneg (signedGaussian_nonneg g) (sq_nonneg u)
  have hδ : signedDelta g = signedGaussian g + ∑' i, (signedRoot g i) ^ 2 := by
    rw [signedGaussian_eq_sub_tsum, sub_add_cancel]
  have hb := one_add_tsum_le_tprod
    (fun i => mul_nonneg (sq_nonneg (signedRoot g i)) (sq_nonneg u))
    ((summable_signedRoot_sq g).mul_right (u ^ 2))
  rw [tsum_mul_right] at hb
  have hbound : 1 + signedDelta g * u ^ 2 ≤
      Real.exp (signedGaussian g * u ^ 2) * ∏' i, (1 + (signedRoot g i) ^ 2 * u ^ 2) := by
    refine le_trans ?_ (mul_le_mul (Real.add_one_le_exp _) hb (by linarith)
      (Real.exp_nonneg _))
    rw [hδ, add_mul]
    nlinarith [mul_nonneg hq hsum]
  rw [signedProbe, norm_inv, inv_pow, ← Complex.normSq_eq_norm_sq,
    signed_eval_imaginary_normSq]
  apply inv_anti₀ _ hbound
  rw [hδ, add_mul]
  linarith

/-- The entire functions in the signed class are of real type. -/
theorem signed_eval_conj (g : E) (z : ℂ) :
    g.1.1 (star z) = star (g.1.1 z) := by
  change g.1.1 (conj z) = conj (g.1.1 z)
  have h := (signedFactors_hasProd g z).map (conj : ℂ →+* ℂ) Complex.continuous_conj
  have hp := h.tprod_eq
  simp only [Function.comp_apply, canonicalFactor, map_mul, map_sub, map_one,
    Complex.conj_ofReal, ← Complex.exp_conj] at hp
  rw [signed_eval, signed_eval, map_mul, ← Complex.exp_conj]
  simp only [map_sub, map_mul, map_neg, map_pow, map_div₀, map_ofNat, Complex.conj_ofReal]
  exact congrArg (_ * ·) hp

theorem signedProbe_neg (g : E) (u : ℝ) : signedProbe g (-u) = star (signedProbe g u) := by
  have h : star (Complex.I * (u : ℂ)) = Complex.I * ((-u : ℝ) : ℂ) := by
    simp
  rw [signedProbe, signedProbe, ← h, signed_eval_conj]
  exact (map_inv₀ (conj : ℂ →+* ℂ) _).symm

end LaguerrePolyaEvolutions
