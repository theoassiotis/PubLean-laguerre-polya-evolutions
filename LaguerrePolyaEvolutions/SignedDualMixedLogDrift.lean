import LaguerrePolyaEvolutions.SignedDualMixedGenerator
import LaguerrePolyaEvolutions.SignedDualMixedLogGenerator

/-! The exact logarithmic drift after the full signed Vandermonde transform. -/

noncomputable section

open GLNSpde InterlacingDiffusions LaguerreGeneral.Internal Finset
open scoped BigOperators

namespace LaguerrePolyaEvolutions

private theorem signedExpRow_update {n : ℕ} (x z : Fin n → ℝ) (i : Fin n) (r : ℝ) :
    signedExpRow x (Function.update z i r) =
      Function.update (signedExpRow x z) i (x i * Real.exp r) := by
  ext j
  by_cases hj : j = i
  · subst j
    simp [signedExpRow]
  · simp [signedExpRow, Function.update_of_ne hj]

/-- The log-direction derivative of the complete signed Vandermonde on the
simple spectrum locus. -/
theorem vectorPartial_signedLogVandermonde {n : ℕ} (x z : Fin n → ℝ)
    (hz : Function.Injective (signedExpRow x z)) (i : Fin n) :
    vectorPartial (signedLogVandermonde x) i z =
      signedLogVandermonde x z * (signedExpRow x z i *
        ∑ j ∈ univ.erase i, (signedExpRow x z i - signedExpRow x z j)⁻¹) := by
  let u := signedExpRow x z
  have hp := (hasDerivAt_vandermonde_coordinate u hz i).comp (z i)
    ((Real.hasDerivAt_exp (z i)).const_mul (x i))
  change HasDerivAt (fun r => vandermonde (Function.update u i (x i * Real.exp r))) _ (z i) at hp
  have hchart : (fun r => vandermonde (Function.update u i (x i * Real.exp r))) =
      fun r => vandermonde (signedExpRow x (Function.update z i r)) := by
    funext r
    rw [signedExpRow_update]
  rw [hchart] at hp
  let v : Fin n → ℝ := Pi.single i 1
  let F : ℝ → Fin n → ℝ := fun r => z + (r - z i) • v
  have he : F = fun r => Function.update z i r := by
    funext r j
    by_cases hj : j = i
    · subst j
      simp [F, v]
    · simp [F, v, Function.update_of_ne hj, Pi.single_eq_of_ne hj]
  have hF : HasDerivAt F v (z i) := by
    simpa [F] using ((((hasDerivAt_id (z i)).sub_const (z i)).smul_const v).const_add z)
  have hF0 : F (z i) = z := by simp [F]
  have hd := ((contDiff_signedLogVandermonde x).differentiable (by norm_num) z).hasFDerivAt
  rw [← hF0] at hd
  have h := hd.comp_hasDerivAt (z i) hF
  rw [hF0, he] at h
  change HasDerivAt (fun r => vandermonde (signedExpRow x (Function.update z i r)))
    (vectorPartial (signedLogVandermonde x) i z) (z i) at h
  rw [h.unique hp]
  change vandermonde u * (∑ j ∈ univ.erase i, (u i - u j)⁻¹) * u i =
    vandermonde u * (u i * ∑ j ∈ univ.erase i, (u i - u j)⁻¹)
  ring

/-- The log drift after time doubling equals the physical drift divided by
the nonzero coordinate, minus the Itô correction. -/
theorem signedDualLogDrift_eq_logDoob {n : ℕ} (a : ℝ) (x z : Fin n → ℝ)
    (hz : Function.Injective (signedExpRow x z)) (i : Fin n)
    (hi : signedExpRow x z i ≠ 0) :
    signedDualDrift a (signedExpRow x z) i / signedExpRow x z i - 1 =
      2 * (glLogDrift (-2 * a) n +
        vectorPartial (signedLogVandermonde x) i z / signedLogVandermonde x z) := by
  let u := signedExpRow x z
  have hv : signedLogVandermonde x z ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hz
  rw [vectorPartial_signedLogVandermonde x z hz, mul_div_cancel_left₀ _ hv,
    signedDualDrift_eq_glFiniteDrift, glFiniteDrift_eq_DoobCorrection _ _ hz, glLogDrift_eq]
  change (2 * (glGeometricDrift (-2 * a) n * u i +
    (u i)^2 * ∑ j ∈ univ.erase i, (u i - u j)⁻¹)) / u i - 1 = _
  field_simp [show u i ≠ 0 from hi]
  ring

end LaguerrePolyaEvolutions
