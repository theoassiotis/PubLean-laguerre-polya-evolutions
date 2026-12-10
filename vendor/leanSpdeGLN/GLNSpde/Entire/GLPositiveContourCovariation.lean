import GLNSpde.Entire.GLLogarithmicPathResidual
import GLNSpde.Entire.HuaPickrellContourCovariation

/-! The normalized positive logarithmic covariance and its mixed spectral
derivative at all zero-free pairs, including contours crossing the real
axis. The signed series proof applies with no negative particles and
zero Gaussian excess. -/

noncomputable section

open Set
open scoped Topology

namespace GLNSpde
open Draft

/-- The same positive canonical function in signed coordinates, with
zero negative coordinates and zero Gaussian excess. -/
def glPurePositiveSignedState (v : UpsilonPlus) : Upsilon :=
  signedStateOfOVParameters (positiveOVParameters v)

@[simp] theorem signedParticle_glPurePositiveSignedState_inr (v : UpsilonPlus) (j : ℕ) :
    signedParticle (glPurePositiveSignedState v) (.inr j) = v.val.1 j := rfl

@[simp] theorem signedParticle_glPurePositiveSignedState_inl (v : UpsilonPlus) (j : ℕ) :
    signedParticle (glPurePositiveSignedState v) (.inl j) = 0 := neg_zero

theorem glPurePositiveSignedState_excess_eq_zero (v : UpsilonPlus) :
    (glPurePositiveSignedState v).val.2.2.2 - sumSquares (glPurePositiveSignedState v).val = 0 := by
  simp [glPurePositiveSignedState, signedStateOfOVParameters, positiveOVParameters, sumSquares]

/-- Both canonical parametrizations give the exact same entire function. -/
theorem signedCanonical_glPurePositiveSignedState (v : UpsilonPlus) :
    (signedCanonicalHomeomorph (glPurePositiveSignedState v)).val = (positiveCanonicalHomeomorph v).val := by
  apply Subtype.ext
  ext z
  change (signedCanonicalHomeomorph (glPurePositiveSignedState v)).val.val z =
    (positiveCanonicalHomeomorph v).val.val z
  rw [signedCanonicalHomeomorph_apply, positiveCanonicalHomeomorph_apply, ← E_signedOVParameters, ← E_positiveOVParameters]
  congr 2

private theorem tsum_glPurePositiveSignedState (v : UpsilonPlus) (F : ℝ → ℂ) (h₀ : F 0 = 0) :
    (∑' i, F (signedParticle (glPurePositiveSignedState v) i)) = ∑' i, F (v.val.1 i) := by
  symm
  have hS : Function.support (fun i => F (signedParticle (glPurePositiveSignedState v) i)) ⊆
      range (Sum.inr : ℕ → ℕ ⊕ ℕ) := by
    intro i hi
    cases i with
    | inl i => exact False.elim (hi (by simpa using h₀))
    | inr i => exact mem_range_self i
  exact Sum.inr_injective.tsum_eq hS

/-- Every canonical linear factor is nonzero at a zero-free spectral
point of the positive entire function. -/
theorem glPositive_factor_ne_zero (v : UpsilonPlus) {z : ℂ}
    (hF : (positiveCanonicalHomeomorph v).val.val z ≠ 0) (i : ℕ) :
    1 - z * (v.val.1 i : ℂ) ≠ 0 := by
  intro h
  apply hF
  rw [positiveCanonicalHomeomorph_apply, positiveProduct_eq_zero_iff]
  exact ⟨i, (sub_eq_zero.mp h).symm⟩

/-- A common bound for the positive noise kernels on a compact set
avoiding the zero set. The bound is linear in each particle. -/
theorem exists_glPositiveLogParticle_bounds_on_compact (v : UpsilonPlus) {K : Set ℂ} (hK : IsCompact K)
    (hF : ∀ z ∈ K, (positiveCanonicalHomeomorph v).val.val z ≠ 0) :
    ∃ C ≥ (0 : ℝ), ∀ z ∈ K, ∀ i,
      ‖glLogNormalizedParticle (v.val.1 i) z‖ ≤ C * v.val.1 i ∧
      ‖glLogParticleNoise (v.val.1 i) z‖ ≤ C * v.val.1 i := by
  let x := glPurePositiveSignedState v
  have hN : ∀ z ∈ K, ∀ i, 1 - z * (signedParticle x i : ℂ) ≠ 0 := by
    intro z hz i
    cases i with
    | inl i => simp [x]
    | inr i => exact glPositive_factor_ne_zero v (hF z hz) i
  obtain ⟨C,hC,hB⟩ := exists_hpLogParticle_bounds_on_compact x hK hN
  refine ⟨C,hC, fun z hz i => ?_⟩
  simpa only [x, signedParticle_glPurePositiveSignedState_inr, abs_of_nonneg (v.property.1.2 i)] using
    hB z hz (.inr i)

/-- The positive normalized logarithmic bracket in (54), with exact
particle series on every zero-free pair and on the diagonal. -/
theorem glPositiveLogCovariationKernel_eq_tsum_offZero (v : UpsilonPlus) {z w : ℂ}
    (hz : (positiveCanonicalHomeomorph v).val.val z ≠ 0)
    (hw : (positiveCanonicalHomeomorph v).val.val w ≠ 0) :
    logarithmicCovariationKernel (positiveCanonicalHomeomorph v).val z w =
      ∑' i, glLogNormalizedParticle (v.val.1 i) z * glLogNormalizedParticle (v.val.1 i) w := by
  let vS := glPurePositiveSignedState v
  let f := signedCanonicalHomeomorph vS
  have hF : f.val = (positiveCanonicalHomeomorph v).val := signedCanonical_glPurePositiveSignedState v
  have h := hpNormalizedLogCovariation_signed f (hF ▸ hz) (hF ▸ hw)
  dsimp only [f] at h
  rw [Homeomorph.symm_apply_apply, glPurePositiveSignedState_excess_eq_zero, hF] at h
  have hS := tsum_glPurePositiveSignedState v
    (fun a => glLogNormalizedParticle a z * glLogNormalizedParticle a w) (by simp [glLogNormalizedParticle])
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_add] at h
  change 2 * logarithmicCovariationKernel (positiveCanonicalHomeomorph v).val z w =
    2 * ∑' i, glLogNormalizedParticle (signedParticle (glPurePositiveSignedState v) i) z *
      glLogNormalizedParticle (signedParticle (glPurePositiveSignedState v) i) w at h
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (h.trans (congrArg (fun u : ℂ => 2*u) hS))

/-- Both spectral derivatives of (54) extend to every zero-free pair,
including real arguments and coincident spectral arguments. -/
theorem glPositiveLogCovariationDensity_eq_tsum_offZero (v : UpsilonPlus) {z w : ℂ}
    (hz : (positiveCanonicalHomeomorph v).val.val z ≠ 0)
    (hw : (positiveCanonicalHomeomorph v).val.val w ≠ 0) :
    glLogCovariationDensity (positiveCanonicalHomeomorph v).val z w =
      ∑' i, glLogParticleNoise (v.val.1 i) z * glLogParticleNoise (v.val.1 i) w := by
  let vS := glPurePositiveSignedState v
  let f := signedCanonicalHomeomorph vS
  have hF : f.val = (positiveCanonicalHomeomorph v).val := signedCanonical_glPurePositiveSignedState v
  have h := mixed_deriv_hpNormalizedLogCovariation f (hF ▸ hz) (hF ▸ hw)
  dsimp only [f] at h
  rw [Homeomorph.symm_apply_apply, glPurePositiveSignedState_excess_eq_zero, hF] at h
  simp only [Complex.ofReal_zero, mul_zero, zero_add, deriv_const_mul_field] at h
  have hS := tsum_glPurePositiveSignedState v
    (fun a => glLogParticleNoise a z * glLogParticleNoise a w) (by simp [glLogParticleNoise])
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (h.trans (congrArg (fun u : ℂ => 2*u) hS))

end GLNSpde
