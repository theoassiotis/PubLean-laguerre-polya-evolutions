module

public import MatrixBougerol.AffineExpectationDerivatives

/-! Compact-support pullback bounds for the actual first and second affine
expectation derivatives. Both derivatives have squared spatial decay when the
explicit inverse-map mixed moments are finite. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology

namespace MatrixBougerol.AffineExpectationDerivatives

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : Measure Ω} [IsProbabilityMeasure P]

omit [NormedSpace ℝ E] in
/-- An actual compact support has a finite nonnegative output radius. -/
lemma compact_support_radius (f : E → ℝ) (hc : HasCompactSupport f) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ y ∈ tsupport f, ‖y‖ ≤ R := by
  obtain ⟨R,hR⟩ := hc.exists_bound_of_continuousOn (continuous_id.continuousOn)
  exact ⟨max R 0,le_max_right _ _,fun y hy => (hR y hy).trans (le_max_left _ _)⟩

/-- Inverting the actual affine map bounds its input on a compact output set. -/
lemma norm_le_of_affine_output
    (A C : E →L[ℝ] E) (F x : E) (hCA : ∀ y, C (A y) = y)
    (R : ℝ) (hR : ‖A x + F‖ ≤ R) :
    ‖x‖ ≤ ‖C‖ * (R + ‖F‖) := by
  calc
    ‖x‖ = ‖C (A x)‖ := by rw [hCA]
    _ ≤ ‖C‖ * ‖A x‖ := C.le_opNorm _
    _ ≤ ‖C‖ * (‖A x + F‖ + ‖F‖) := by
      have hn : ‖A x‖ ≤ ‖A x + F‖ + ‖F‖ := by
        simpa only [add_sub_cancel_right] using norm_sub_le (A x + F) F
      exact mul_le_mul_of_nonneg_left hn (norm_nonneg C)
    _ ≤ _ := by gcongr

lemma weighted_norm_first_le
    (f : E → ℝ) (A C : E →L[ℝ] E) (F x : E)
    (hCA : ∀ y, C (A y) = y) (R B : ℝ) (hR₀ : 0 ≤ R) (hB : 0 ≤ B)
    (hR : ∀ y ∈ tsupport f, ‖y‖ ≤ R) (hb : ∀ y, ‖fderiv ℝ f y‖ ≤ B) :
    (1 + ‖x‖)^2 * ‖first f A F x‖ ≤
      B * (‖A‖ * (1 + ‖C‖ * (R + ‖F‖))^2) := by
  by_cases hz : fderiv ℝ f (A x + F) = 0
  · simp only [first,hz,ContinuousLinearMap.zero_comp,norm_zero,mul_zero]
    positivity
  have hy : A x + F ∈ tsupport f := support_fderiv_subset ℝ hz
  have hx := norm_le_of_affine_output A C F x hCA R (hR _ hy)
  have hb' := (norm_first_le f A F x).trans
    (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg A))
  calc
    _ ≤ (1 + ‖x‖)^2 * (B * ‖A‖) := mul_le_mul_of_nonneg_left hb' (sq_nonneg _)
    _ ≤ (1 + ‖C‖ * (R + ‖F‖))^2 * (B * ‖A‖) := by gcongr
    _ = _ := by ring

lemma weighted_norm_second_le
    (f : E → ℝ) (A C : E →L[ℝ] E) (F x : E)
    (hCA : ∀ y, C (A y) = y) (R B : ℝ) (hR₀ : 0 ≤ R) (hB : 0 ≤ B)
    (hR : ∀ y ∈ tsupport f, ‖y‖ ≤ R)
    (hb : ∀ y, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ B) :
    (1 + ‖x‖)^2 * ‖second f A F x‖ ≤
      B * (‖A‖^2 * (1 + ‖C‖ * (R + ‖F‖))^2) := by
  let : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  by_cases hz : fderiv ℝ (fderiv ℝ f) (A x + F) = 0
  · have hs : second f A F x = 0 := by
      ext h k
      change fderiv ℝ (fderiv ℝ f) (A x + F) (A h) (A k) = 0
      rw [hz]
      rfl
    rw [hs,norm_zero,mul_zero]
    positivity
  have hy : A x + F ∈ tsupport f :=
    tsupport_fderiv_subset ℝ (support_fderiv_subset ℝ hz)
  have hx := norm_le_of_affine_output A C F x hCA R (hR _ hy)
  have hb' := (norm_second_le f A F x).trans
    (mul_le_mul_of_nonneg_right (hb _) (sq_nonneg _))
  calc
    _ ≤ (1 + ‖x‖)^2 * (B * ‖A‖^2) := mul_le_mul_of_nonneg_left hb' (sq_nonneg _)
    _ ≤ (1 + ‖C‖ * (R + ‖F‖))^2 * (B * ‖A‖^2) := by gcongr
    _ = _ := by ring

omit [IsProbabilityMeasure P] in
/-- A general weighted norm bound on an actual Bochner integral. -/
lemma weighted_norm_integral_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : Ω → G) (w B : ℝ) (hw : 0 ≤ w) (_hB : 0 ≤ B)
    (Z : Ω → ℝ) (hZ : Integrable Z P)
    (hg : Integrable g P) (hbound : ∀ᵐ ω ∂P, w * ‖g ω‖ ≤ B * Z ω) :
    w * ‖∫ ω, g ω ∂P‖ ≤ B * ∫ ω, Z ω ∂P := by
  calc
    _ ≤ w * ∫ ω, ‖g ω‖ ∂P := mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hw
    _ = ∫ ω, w * ‖g ω‖ ∂P := (integral_const_mul _ _).symm
    _ ≤ ∫ ω, B * Z ω ∂P := integral_mono_ae (hg.norm.const_mul w) (hZ.const_mul B) hbound
    _ = _ := integral_const_mul _ _

/-- Squared spatial decay of the actual expected first derivative. The mixed
moment involves the actual inverse linear map and affine translation. -/
theorem expectation_weighted_first_bound
    (A C : Ω → E →L[ℝ] E) (F : Ω → E)
    (hAm : StronglyMeasurable A) (hFm : StronglyMeasurable F)
    (hA₁ : Integrable (fun ω => ‖A ω‖) P)
    (hCA : ∀ᵐ ω ∂P, ∀ y, C ω (A ω y) = y)
    (f : E → ℝ) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (R B : ℝ) (hR₀ : 0 ≤ R) (hB : 0 ≤ B)
    (hR : ∀ y ∈ tsupport f, ‖y‖ ≤ R) (hb : ∀ y, ‖fderiv ℝ f y‖ ≤ B)
    (hZ : Integrable (fun ω => ‖A ω‖ * (1 + ‖C ω‖ * (R + ‖F ω‖))^2) P) (x : E) :
    (1 + ‖x‖)^2 * ‖fderiv ℝ (fun y => ∫ ω, f (A ω y + F ω) ∂P) x‖ ≤
      B * ∫ ω, ‖A ω‖ * (1 + ‖C ω‖ * (R + ‖F ω‖))^2 ∂P := by
  rw [(hasFDerivAt_expectation A F hAm hFm hA₁ f hf hc x).fderiv]
  have hi : Integrable (fun ω => first f (A ω) (F ω) x) P :=
    (hA₁.const_mul B).mono' (stronglyMeasurable_first A F hAm hFm f hf x).aestronglyMeasurable
      (Eventually.of_forall fun ω => (norm_first_le f _ _ _).trans
        (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)))
  exact weighted_norm_integral_le _ _ B (sq_nonneg _) hB _ hZ hi
    (hCA.mono fun ω h => weighted_norm_first_le f (A ω) (C ω) (F ω) x h R B hR₀ hB hR hb)

/-- Squared spatial decay of the actual expected Hessian. -/
theorem expectation_weighted_second_bound
    (A C : Ω → E →L[ℝ] E) (F : Ω → E)
    (hAm : StronglyMeasurable A) (hFm : StronglyMeasurable F)
    (hA₁ : Integrable (fun ω => ‖A ω‖) P)
    (hA₂ : Integrable (fun ω => ‖A ω‖^2) P)
    (hCA : ∀ᵐ ω ∂P, ∀ y, C ω (A ω y) = y)
    (f : E → ℝ) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (R B : ℝ) (hR₀ : 0 ≤ R) (hB : 0 ≤ B)
    (hR : ∀ y ∈ tsupport f, ‖y‖ ≤ R)
    (hb : ∀ y, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ B)
    (hZ : Integrable (fun ω => ‖A ω‖^2 * (1 + ‖C ω‖ * (R + ‖F ω‖))^2) P) (x : E) :
    (1 + ‖x‖)^2 * ‖fderiv ℝ (fderiv ℝ (fun y => ∫ ω, f (A ω y + F ω) ∂P)) x‖ ≤
      B * ∫ ω, ‖A ω‖^2 * (1 + ‖C ω‖ * (R + ‖F ω‖))^2 ∂P := by
  let : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  have he : fderiv ℝ (fun y => ∫ ω, f (A ω y + F ω) ∂P) =
      fun y => ∫ ω, first f (A ω) (F ω) y ∂P :=
    funext fun y => (hasFDerivAt_expectation A F hAm hFm hA₁ f hf hc y).fderiv
  rw [he,(hasFDerivAt_expectation_first A F hAm hFm hA₁ hA₂ f hf hc x).fderiv]
  have hi : Integrable (fun ω => second f (A ω) (F ω) x) P :=
    (hA₂.const_mul B).mono' (stronglyMeasurable_second A F hAm hFm f hf x).aestronglyMeasurable
      (Eventually.of_forall fun ω => (norm_second_le f _ _ _).trans
        (mul_le_mul_of_nonneg_right (hb _) (sq_nonneg _)))
  exact weighted_norm_integral_le _ _ B (sq_nonneg _) hB _ hZ hi
    (hCA.mono fun ω h => weighted_norm_second_le f (A ω) (C ω) (F ω) x h R B hR₀ hB hR hb)

end MatrixBougerol.AffineExpectationDerivatives
