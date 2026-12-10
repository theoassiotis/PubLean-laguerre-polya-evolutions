module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Normed.Group.Bounded

/-! Genuine spatial derivatives of expectations of random affine maps. These
are real-analysis helpers, with explicit integrability hypotheses on the actual
random linear map. No transition equation or invariant law is presumed. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology

namespace MatrixBougerol.AffineExpectationDerivatives

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  {P : Measure Ω} [IsProbabilityMeasure P]

noncomputable def first (f : E → ℝ) (A : E →L[ℝ] E) (F x : E) : E →L[ℝ] ℝ :=
  (fderiv ℝ f (A x + F)).comp A

noncomputable def second (f : E → ℝ) (A : E →L[ℝ] E) (F x : E) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  (((ContinuousLinearMap.compL ℝ E E ℝ).flip A).comp
    (fderiv ℝ (fderiv ℝ f) (A x + F))).comp A

lemma second_apply (f : E → ℝ) (A : E →L[ℝ] E) (F x h k : E) :
    second f A F x h k = fderiv ℝ (fderiv ℝ f) (A x + F) (A h) (A k) := rfl

lemma hasFDerivAt_affine (A : E →L[ℝ] E) (F x : E) :
    HasFDerivAt (fun y => A y + F) A x := by
  simpa using A.hasFDerivAt.add_const F

lemma hasFDerivAt_first (f : E → ℝ) (hf : ContDiff ℝ 2 f)
    (A : E →L[ℝ] E) (F x : E) :
    HasFDerivAt (first f A F) (second f A F x) x := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  exact ((ContinuousLinearMap.compL ℝ E E ℝ).flip A).hasFDerivAt.comp x
    ((h1.differentiable_one _).hasFDerivAt.comp x (hasFDerivAt_affine A F x))

lemma norm_first_le (f : E → ℝ) (A : E →L[ℝ] E) (F x : E) :
    ‖first f A F x‖ ≤ ‖fderiv ℝ f (A x + F)‖ * ‖A‖ :=
  ContinuousLinearMap.opNorm_comp_le _ _

lemma norm_second_le (f : E → ℝ) (A : E →L[ℝ] E) (F x : E) :
    ‖second f A F x‖ ≤ ‖fderiv ℝ (fderiv ℝ f) (A x + F)‖ * ‖A‖ ^ 2 := by
  have hc : ‖(ContinuousLinearMap.compL ℝ E E ℝ).flip A‖ ≤ ‖A‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A)
    intro C
    exact (ContinuousLinearMap.opNorm_comp_le C A).trans_eq (mul_comm _ _)
  have h := ContinuousLinearMap.opNorm_comp_le
    (((ContinuousLinearMap.compL ℝ E E ℝ).flip A).comp
      (fderiv ℝ (fderiv ℝ f) (A x + F))) A
  have h' := ContinuousLinearMap.opNorm_comp_le
    ((ContinuousLinearMap.compL ℝ E E ℝ).flip A)
      (fderiv ℝ (fderiv ℝ f) (A x + F))
  calc
    _ ≤ (‖(ContinuousLinearMap.compL ℝ E E ℝ).flip A‖ *
        ‖fderiv ℝ (fderiv ℝ f) (A x + F)‖) * ‖A‖ :=
      h.trans (mul_le_mul_of_nonneg_right h' (norm_nonneg A))
    _ ≤ (‖A‖ * ‖fderiv ℝ (fderiv ℝ f) (A x + F)‖) * ‖A‖ := by gcongr
    _ = _ := by ring

lemma continuous_first_parameters (f : E → ℝ) (hf : ContDiff ℝ 2 f) (x : E) :
    Continuous (fun p : (E →L[ℝ] E) × E => first f p.1 p.2 x) :=
  ((hf.continuous_fderiv (by norm_num)).comp
    ((continuous_fst.clm_apply continuous_const).add continuous_snd)).clm_comp continuous_fst

lemma continuous_second_parameters (f : E → ℝ) (hf : ContDiff ℝ 2 f) (x : E) :
    Continuous (fun p : (E →L[ℝ] E) × E => second f p.1 p.2 x) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  exact ((((ContinuousLinearMap.compL ℝ E E ℝ).flip.continuous.comp continuous_fst).clm_comp
    ((h1.continuous_fderiv (by norm_num)).comp
      ((continuous_fst.clm_apply continuous_const).add continuous_snd))).clm_comp continuous_fst)

/-- C² compact tests have actual uniform bounds on their first two derivatives. -/
lemma compact_bounds (f : E → ℝ) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    ∃ C₀ C₁ C₂ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      (∀ x, ‖f x‖ ≤ C₀) ∧ (∀ x, ‖fderiv ℝ f x‖ ≤ C₁) ∧
      ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C₂ := by
  obtain ⟨C₀,h₀⟩ := hf.continuous.bounded_above_of_compact_support hc
  obtain ⟨C₁,h₁⟩ := (hf.continuous_fderiv (by norm_num)).bounded_above_of_compact_support (hc.fderiv ℝ)
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  obtain ⟨C₂,h₂⟩ := (h1.continuous_fderiv (by norm_num)).bounded_above_of_compact_support
    ((hc.fderiv ℝ).fderiv ℝ)
  exact ⟨max C₀ 0,max C₁ 0,max C₂ 0,le_max_right _ _,le_max_right _ _,le_max_right _ _,
    fun x => (h₀ x).trans (le_max_left _ _),fun x => (h₁ x).trans (le_max_left _ _),
    fun x => (h₂ x).trans (le_max_left _ _)⟩

lemma stronglyMeasurable_affine
    (A : Ω → E →L[ℝ] E) (F : Ω → E)
    (hAm : StronglyMeasurable A) (hFm : StronglyMeasurable F) (x : E) :
    StronglyMeasurable (fun ω => A ω x + F ω) :=
  ((continuous_id.clm_apply continuous_const).comp_stronglyMeasurable hAm).add hFm

lemma stronglyMeasurable_first
    (A : Ω → E →L[ℝ] E) (F : Ω → E)
    (hAm : StronglyMeasurable A) (hFm : StronglyMeasurable F)
    (f : E → ℝ) (hf : ContDiff ℝ 2 f) (x : E) :
    StronglyMeasurable (fun ω => first f (A ω) (F ω) x) :=
  (continuous_first_parameters f hf x).comp_stronglyMeasurable (hAm.prodMk hFm)

lemma stronglyMeasurable_second
    (A : Ω → E →L[ℝ] E) (F : Ω → E)
    (hAm : StronglyMeasurable A) (hFm : StronglyMeasurable F)
    (f : E → ℝ) (hf : ContDiff ℝ 2 f) (x : E) :
    StronglyMeasurable (fun ω => second f (A ω) (F ω) x) := by
  let g : ((E →L[ℝ] E) × E) → (E →L[ℝ] E →L[ℝ] ℝ) :=
    fun p => second f p.1 p.2 x
  have hg : Continuous g := continuous_second_parameters f hf x
  have hp : StronglyMeasurable (fun ω => (A ω,F ω)) := hAm.prodMk hFm
  change StronglyMeasurable (g ∘ fun ω => (A ω,F ω))
  exact Continuous.comp_stronglyMeasurable (g := g) (f := fun ω => (A ω,F ω)) hg hp

/-- Actual first derivative under the random affine expectation. -/
theorem hasFDerivAt_expectation
    (A : Ω → E →L[ℝ] E) (F : Ω → E)
    (hAm : StronglyMeasurable A) (hFm : StronglyMeasurable F)
    (hA₁ : Integrable (fun ω => ‖A ω‖) P)
    (f : E → ℝ) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (x : E) :
    HasFDerivAt (fun y => ∫ ω, f (A ω y + F ω) ∂P)
      (∫ ω, first f (A ω) (F ω) x ∂P) x := by
  obtain ⟨C₀,C₁,C₂,_,_,_,h₀,h₁,_⟩ := compact_bounds f hf hc
  have hfm y := hf.continuous.comp_stronglyMeasurable (stronglyMeasurable_affine A F hAm hFm y)
  have hi0 : Integrable (fun ω => f (A ω x + F ω)) P :=
    (integrable_const C₀).mono' (hfm x).aestronglyMeasurable (Eventually.of_forall fun ω => h₀ _)
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun y ω => first f (A ω) (F ω) y) (s := univ)
    (bound := fun ω => C₁ * ‖A ω‖) (Filter.univ_mem)
    (Eventually.of_forall fun y => (hfm y).aestronglyMeasurable) hi0
    (stronglyMeasurable_first A F hAm hFm f hf x).aestronglyMeasurable
    (Eventually.of_forall fun ω y _ =>
      (norm_first_le f _ _ _).trans (mul_le_mul_of_nonneg_right (h₁ _) (norm_nonneg _)))
    (hA₁.const_mul C₁)
  exact Eventually.of_forall fun ω y _ =>
    (hf.differentiable (by norm_num) _).hasFDerivAt.comp y (hasFDerivAt_affine _ _ y)

omit [IsProbabilityMeasure P] in
/-- Actual derivative of the expected first derivative, with its explicit
bilinear second derivative integrand. -/
theorem hasFDerivAt_expectation_first
    (A : Ω → E →L[ℝ] E) (F : Ω → E)
    (hAm : StronglyMeasurable A) (hFm : StronglyMeasurable F)
    (hA₁ : Integrable (fun ω => ‖A ω‖) P)
    (hA₂ : Integrable (fun ω => ‖A ω‖ ^ 2) P)
    (f : E → ℝ) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (x : E) :
    HasFDerivAt (fun y => ∫ ω, first f (A ω) (F ω) y ∂P)
      (∫ ω, second f (A ω) (F ω) x ∂P) x := by
  obtain ⟨C₀,C₁,C₂,_,_,_,_,h₁,h₂⟩ := compact_bounds f hf hc
  have hm y := stronglyMeasurable_first A F hAm hFm f hf y
  have hi1 : Integrable (fun ω => first f (A ω) (F ω) x) P :=
    (hA₁.const_mul C₁).mono' (hm x).aestronglyMeasurable (Eventually.of_forall fun ω =>
      (norm_first_le f _ _ _).trans (mul_le_mul_of_nonneg_right (h₁ _) (norm_nonneg _)))
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun y ω => second f (A ω) (F ω) y) (s := univ)
    (bound := fun ω => C₂ * ‖A ω‖ ^ 2) (Filter.univ_mem)
    (Eventually.of_forall fun y => (hm y).aestronglyMeasurable) hi1
    (stronglyMeasurable_second A F hAm hFm f hf x).aestronglyMeasurable
    (Eventually.of_forall fun ω y _ =>
      (norm_second_le f _ _ _).trans (mul_le_mul_of_nonneg_right (h₂ _) (sq_nonneg _)))
    (hA₂.const_mul C₂)
  exact Eventually.of_forall fun ω y _ => hasFDerivAt_first f hf _ _ y

omit [IsProbabilityMeasure P] in
lemma continuous_expectation_second
    (A : Ω → E →L[ℝ] E) (F : Ω → E)
    (hAm : StronglyMeasurable A) (hFm : StronglyMeasurable F)
    (hA₂ : Integrable (fun ω => ‖A ω‖ ^ 2) P)
    (f : E → ℝ) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    Continuous (fun x => ∫ ω, second f (A ω) (F ω) x ∂P) := by
  obtain ⟨C₀,C₁,C₂,_,_,_,_,_,h₂⟩ := compact_bounds f hf hc
  apply continuous_of_dominated (bound := fun ω => C₂ * ‖A ω‖ ^ 2)
    (fun x => (stronglyMeasurable_second A F hAm hFm f hf x).aestronglyMeasurable)
    (fun x => Eventually.of_forall fun ω =>
      (norm_second_le f _ _ _).trans (mul_le_mul_of_nonneg_right (h₂ _) (sq_nonneg _)))
    (hA₂.const_mul C₂)
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  exact Eventually.of_forall fun ω =>
    (((continuous_const.clm_comp ((h1.continuous_fderiv (by norm_num)).comp
      ((A ω).continuous.add continuous_const))).clm_comp continuous_const))

/-- C² regularity of the actual random affine expectation. -/
theorem expectation_contDiff_two
    (A : Ω → E →L[ℝ] E) (F : Ω → E)
    (hAm : StronglyMeasurable A) (hFm : StronglyMeasurable F)
    (hA₁ : Integrable (fun ω => ‖A ω‖) P)
    (hA₂ : Integrable (fun ω => ‖A ω‖ ^ 2) P)
    (f : E → ℝ) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    ContDiff ℝ 2 (fun x => ∫ ω, f (A ω x + F ω) ∂P) := by
  apply (contDiff_succ_iff_hasFDerivAt (n := 1)).mpr
  refine ⟨_,contDiff_one_iff_hasFDerivAt.mpr ⟨_,
    continuous_expectation_second A F hAm hFm hA₂ f hf hc,
    hasFDerivAt_expectation_first A F hAm hFm hA₁ hA₂ f hf hc⟩,
    hasFDerivAt_expectation A F hAm hFm hA₁ f hf hc⟩

end MatrixBougerol.AffineExpectationDerivatives
