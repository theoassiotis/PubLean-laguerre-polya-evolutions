module

public import MatrixBougerol.HermitianAffineExpectationMoments

/-! Genuine C² backward-test regularity and squared derivative decay for the
literal Hermitian affine one-time law, from actual finite-prefix moments. -/

@[expose] public section

open Matrix Set Filter MeasureTheory
open scoped Topology ENNReal Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open CauchyMoments MatrixBougerol.AffineExpectationDerivatives

namespace MatrixBougerol.HermitianAffineExpectation

noncomputable local instance hermitianNormedGroup (N : ℕ) : NormedAddCommGroup (HermitianMatrix N) :=
  inferInstance
noncomputable local instance hermitianNormedSpace (N : ℕ) : NormedSpace ℝ (HermitianMatrix N) :=
  inferInstance
noncomputable local instance dualNormedGroup (N : ℕ) : NormedAddCommGroup (HermitianMatrix N →L[ℝ] ℝ) :=
  inferInstance
noncomputable local instance dualNormedSpace (N : ℕ) : NormedSpace ℝ (HermitianMatrix N →L[ℝ] ℝ) :=
  inferInstance
noncomputable local instance hessianNormedGroup (N : ℕ) :
    NormedAddCommGroup (HermitianMatrix N →L[ℝ] HermitianMatrix N →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Literal expectation under the matrix affine transformation used in the
source fixed-time Bougerol law. -/
noncomputable def affineExpectation (N : ℕ)
    (L F : Ω → Matrix (Fin N) (Fin N) ℂ) (f : HermitianMatrix N → ℝ)
    (H : HermitianMatrix N) : ℝ :=
  ∫ ω, f (affineValue N (L ω) (F ω) H) ∂P

/-- Actual C² regularity, bounded values, and squared decay of both actual
spatial derivatives. All source-specific requirements here are literal
moments of the supplied matrices, not conclusions about a semigroup. -/
theorem affine_expectation_regular (N : ℕ)
    (L J F : Ω → Matrix (Fin N) (Fin N) ℂ)
    (hLm : StronglyMeasurable L) (hJm : StronglyMeasurable J) (hFm : StronglyMeasurable F)
    (hL : Integrable (fun ω => ‖L ω‖^16) P)
    (hJ : Integrable (fun ω => ‖J ω‖^16) P)
    (hF : Integrable (fun ω => ‖F ω‖^8) P)
    (hJL : ∀ᵐ ω ∂P, J ω * L ω = 1)
    (f : HermitianMatrix N → ℝ) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    ContDiff ℝ 2 (affineExpectation (P := P) N L F f) ∧
    ∃ C₀ C₁ C₂ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ H, ‖affineExpectation (P := P) N L F f H‖ ≤ C₀ ∧
        (1+‖H‖)^2 * ‖fderiv ℝ (affineExpectation (P := P) N L F f) H‖ ≤ C₁ ∧
        (1+‖H‖)^2 * ‖fderiv ℝ (fderiv ℝ (affineExpectation (P := P) N L F f)) H‖ ≤ C₂ := by
  let A := fun ω => conjugation N (L ω)
  let C := fun ω => conjugation N (J ω)
  let G := fun ω => translation N (F ω)
  have hA : MemLp A 8 P := conjugation_memLp_eight N L hLm hL
  have hC : MemLp C 8 P := conjugation_memLp_eight N J hJm hJ
  have hG : MemLp G 8 P := translation_memLp_eight N F hFm hF
  have hAm : StronglyMeasurable A := (continuous_conjugation N).comp_stronglyMeasurable hLm
  have hGm : StronglyMeasurable G := (continuous_translation N).comp_stronglyMeasurable hFm
  have hA₁ : Integrable (fun ω => ‖A ω‖) P := hA.norm.integrable (by norm_num)
  have hA2 : MemLp A 2 P := hA.mono_exponent (by norm_num)
  have hA₂ : Integrable (fun ω => ‖A ω‖^2) P := hA2.integrable_norm_pow (by norm_num)
  have hCA : ∀ᵐ ω ∂P, ∀ H, C ω (A ω H) = H :=
    hJL.mono fun ω h H => conjugation_leftInverse N (L ω) (J ω) h H
  have he : affineExpectation (P := P) N L F f =
      fun H => ∫ ω, f (A ω H + G ω) ∂P := by
    funext H
    exact integral_congr_ae (Eventually.of_forall fun ω => congrArg f (affineValue_eq N (L ω) (F ω) H))
  rw [he]
  refine ⟨expectation_contDiff_two A G hAm hGm hA₁ hA₂ f hf hc,?_⟩
  obtain ⟨R,hR₀,hR⟩ := compact_support_radius f hc
  obtain ⟨B₀,B₁,B₂,hB₀,hB₁,hB₂,hb₀,hb₁,hb₂⟩ := compact_bounds f hf hc
  obtain ⟨hZ₁,hZ₂⟩ := mixed_moments_integrable A C G hA hC hG R
  let Z₁ := fun ω => ‖A ω‖ * (1 + ‖C ω‖ * (R + ‖G ω‖))^2
  let Z₂ := fun ω => ‖A ω‖^2 * (1 + ‖C ω‖ * (R + ‖G ω‖))^2
  refine ⟨B₀,B₁*(∫ ω, Z₁ ω ∂P),B₂*(∫ ω, Z₂ ω ∂P),hB₀,?_,?_,?_⟩
  · exact mul_nonneg hB₁ (integral_nonneg fun ω => mul_nonneg (norm_nonneg _) (sq_nonneg _))
  · exact mul_nonneg hB₂ (integral_nonneg fun ω => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  · intro H
    refine ⟨?_,expectation_weighted_first_bound A C G hAm hGm hA₁ hCA f hf hc
      R B₁ hR₀ hB₁ hR hb₁ hZ₁ H,
      expectation_weighted_second_bound A C G hAm hGm hA₁ hA₂ hCA f hf hc
      R B₂ hR₀ hB₂ hR hb₂ hZ₂ H⟩
    simpa using norm_integral_le_of_norm_le_const (μ := P)
      (Eventually.of_forall fun ω => hb₀ (A ω H + G ω))

end MatrixBougerol.HermitianAffineExpectation
