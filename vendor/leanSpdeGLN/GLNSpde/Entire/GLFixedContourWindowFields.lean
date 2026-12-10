import GLNSpde.Entire.GLPositiveFixedContourMartingale
import GLNSpde.Entire.HuaPickrellFixedContourWindow

/-! Bounded jointly measurable versions of the GL logarithmic fields on
a selected time window. The denominator bounds are used from the
selected start through the upper stop. -/

noncomputable section

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped NNReal Topology

namespace GLNSpde
open Draft

private abbrev GLContourPath := Path LPPlus

private instance : MetrizableSpace LPPlus :=
  ((Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding (Subtype.val : Entire → C(ℂ, ℂ))).comp
    (Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding (Subtype.val : LPPlus → Entire))).metrizableSpace

private instance : SecondCountableTopology LPPlus :=
  ((Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding (Subtype.val : Entire → C(ℂ, ℂ))).comp
    (Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding (Subtype.val : LPPlus → Entire))).secondCountableTopology

private def glContourJetParameter (θ : ℝ) : ℂ := ⟨-θ / 2, 0⟩

/-- The GL logarithmic drift derivative as a Borel function of the
entire-function jets. -/
def glContourLogDriftJet (θ : ℝ) (f : Entire) (z : ℂ) : ℂ :=
  (hpLogDriftDerivativeJet (glContourJetParameter θ) f z + 2 * z) / 2

/-- The scale-one GL mixed logarithmic covariance as a Borel function
of the spectral covariance jets. -/
def glContourLogBracketJet (f : Entire) (z w : ℂ) : ℂ :=
  hpLogNoiseBracketJet f z w / 2

theorem glContourLogDriftJet_eq (θ : ℝ) (f : Entire) (z : ℂ) (hz : f.val z ≠ 0) :
    glContourLogDriftJet θ f z = deriv (glLogarithmicDrift θ f) z := by
  have hs : -2 * (glContourJetParameter θ).re = θ := by
    change -2 * (-θ / 2) = θ
    ring
  have he : hpLogarithmicDrift (glContourJetParameter θ) f =
      fun u : ℂ => -(u ^ 2) + 2 * glLogarithmicDrift θ f u := by
    funext u
    have hIm : (glContourJetParameter θ).im = 0 := rfl
    simp [hpLogarithmicDrift, hs, hIm]
  have hd := (((hasDerivAt_id z).pow 2).neg.fun_add
      ((differentiableAt_glLogarithmicDrift θ f z hz).hasDerivAt.const_mul 2)).deriv
  unfold glContourLogDriftJet
  rw [hpLogDriftDerivativeJet_eq _ _ _ hz, he]
  norm_num [id] at hd
  rw [hd]
  ring

theorem glContourLogBracketJet_eq (f : Entire) (z w : ℂ)
    (hz : f.val z ≠ 0) (hw : f.val w ≠ 0) :
    glContourLogBracketJet f z w = glLogCovariationDensity f z w := by
  unfold glContourLogBracketJet hpLogNoiseBracketJet glLogCovariationDensity
  rw [show (fun a => deriv (logarithmicCovariationKernel f a) w) =
      (fun a => deriv (fun b => (1 : ℂ) * logarithmicCovariationKernel f a b) w) by
        simp only [one_mul]]
  rw [logarithmicCovariationMixedDeriv_eq_jets 1 f z w hz hw]
  ring

theorem measurable_glContourLogDriftJet (θ : ℝ) :
    Measurable (fun q : Entire × ℂ => glContourLogDriftJet θ q.1 q.2) :=
  ((measurable_hpLogDriftDerivativeJet (glContourJetParameter θ)).add
    (measurable_const.mul measurable_snd)).div_const _

theorem measurable_glContourLogBracketJet :
    Measurable (fun q : Entire × (ℂ × ℂ) => glContourLogBracketJet q.1 q.2.1 q.2.2) :=
  measurable_hpLogNoiseBracketJet.div_const _

private def glContourLogDriftJetBound (θ δ R Z : ℝ) : ℝ :=
  (hpLogDriftJetBound (glContourJetParameter θ) δ R Z + 2 * Z) / 2

private theorem norm_glContourLogDriftJet_le (θ : ℝ) (f : Entire) (z : ℂ) {δ R Z : ℝ}
    (hδ : 0 < δ) (hz : δ ≤ ‖f.val z‖) (hF : ‖f.val z‖ ≤ R)
    (hD : ‖deriv f.val z‖ ≤ R) (hD₂ : ‖deriv (deriv f.val) z‖ ≤ R) (hZ : ‖z‖ ≤ Z) :
    ‖glContourLogDriftJet θ f z‖ ≤ glContourLogDriftJetBound θ δ R Z := by
  unfold glContourLogDriftJet glContourLogDriftJetBound
  rw [norm_div, norm_ofNat]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (norm_add_le _ _).trans (add_le_add
    (norm_hpLogDriftDerivativeJet_le _ _ _ hδ hz hF hD hD₂ hZ) ?_)
  rw [norm_mul, norm_ofNat]
  exact mul_le_mul_of_nonneg_left hZ (by positivity)

private theorem norm_glContourLogBracketJet_le (f : Entire) (z w : ℂ) {δ R : ℝ}
    (hδ : 0 < δ) (hz : δ ≤ ‖f.val z‖) (hw : δ ≤ ‖f.val w‖)
    (hFz : ‖f.val z‖ ≤ R) (hFw : ‖f.val w‖ ≤ R)
    (hDz : ‖deriv f.val z‖ ≤ R) (hDw : ‖deriv f.val w‖ ≤ R)
    (hC : ‖covariationDensity f.val z w‖ ≤ R)
    (hCz : ‖deriv (fun a => covariationDensity f.val a w) z‖ ≤ R)
    (hCw : ‖deriv (covariationDensity f.val z) w‖ ≤ R)
    (hCzw : ‖deriv (fun a => deriv (covariationDensity f.val a) w) z‖ ≤ R) :
    ‖glContourLogBracketJet f z w‖ ≤ (8 * R^3 / δ^4) / 2 := by
  rw [glContourLogBracketJet, norm_div, norm_ofNat]
  exact div_le_div_of_nonneg_right
    (norm_hpLogNoiseBracketJet_le f z w hδ hz hw hFz hFw hDz hDw hC hCz hCw hCzw) (by positivity)

/-- The measurable version of the selected GL logarithmic increment.
The mask is read only after observing the lower clock. -/
def glFixedContourLogWindowResidualJet (θ : ℝ) (a β : GLContourPath → Time)
    (E : Set GLContourPath) (t : Time) (p : GLContourPath) (z : ℂ) : ℂ :=
  (E ∩ {p | a p ≤ t}).indicator (fun p =>
    logDeriv (p (min t (β p))).val.val z - logDeriv (p (min t (a p))).val.val z -
    ∫ q in ((min t (a p) : Time) : ℝ)..((min t (β p) : Time) : ℝ),
      glContourLogDriftJet θ (p q.toNNReal).val z) p

/-- The measurable version of the selected GL bilinear compensator. -/
def glFixedContourLogWindowCompensatorJet (a β : GLContourPath → Time)
    (E : Set GLContourPath) (t : Time) (p : GLContourPath) (z w : ℂ) : ℂ :=
  (E ∩ {p | a p ≤ t}).indicator (fun p =>
    ∫ q in ((min t (a p) : Time) : ℝ)..((min t (β p) : Time) : ℝ),
      glContourLogBracketJet (p q.toNNReal).val z w) p

private theorem measurable_glWindowLogDeriv (t : Time) (τ : GLContourPath → Time)
    (hτ : IsStoppingTime pathFiltration (fun p => (τ p : WithTop Time))) :
    @Measurable (GLContourPath × ℂ) ℂ ((pathFiltration (S := LPPlus) t).prod inferInstance) _
      (fun q => logDeriv (q.1 (min t (τ q.1))).val.val q.2) := by
  have hL : Measurable (fun q : LPPlus × ℂ => logDeriv q.1.val.val q.2) := by
    have h : Continuous (fun q : LPPlus × ℂ => (q.1.val, q.2)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    simp only [logDeriv_apply]
    exact ((continuous_entire_eval.comp
      ((continuous_entireDeriv.comp h.fst).prodMk h.snd)).measurable).div
      (continuous_entire_eval.comp h).measurable
  let : MeasurableSpace GLContourPath := pathFiltration t
  have hT : Measurable (fun q : GLContourPath × ℂ => min t (τ q.1)) :=
    (measurable_stoppedTime_pathFiltration hτ t).comp measurable_fst
  have hX := measurable_pastPathEval t hT
  have he (p : GLContourPath) : min (min t (τ p)) t = min t (τ p) := min_eq_left (min_le_left _ _)
  simp_rw [he] at hX
  exact hL.comp (hX.prodMk measurable_snd)

theorem measurable_glFixedContourLogWindowResidualJet (θ : ℝ) (a β : GLContourPath → Time)
    (ha : IsStoppingTime pathFiltration (fun p => (a p : WithTop Time)))
    (hβ : IsStoppingTime pathFiltration (fun p => (β p : WithTop Time)))
    (haβ : ∀ p, a p ≤ β p) (E : Set GLContourPath) (t : Time)
    (hE : MeasurableSet[pathFiltration t] (E ∩ {p | a p ≤ t})) :
    @Measurable (GLContourPath × ℂ) ℂ ((pathFiltration (S := LPPlus) t).prod inferInstance) _
      (fun q => glFixedContourLogWindowResidualJet θ a β E t q.1 q.2) := by
  let J (q : LPPlus × ℂ) : Entire × ℂ := (q.1.val,q.2)
  let A := (fun q : Entire × ℂ => glContourLogDriftJet θ q.1 q.2) ∘ J
  have hJ : Measurable J := (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  have hA : Measurable A := (measurable_glContourLogDriftJet θ).comp hJ
  have hI := measurable_pastIntervalIntegral_prod (S := LPPlus) (Z := ℂ) (G := ℂ)
    t _ _ (measurable_stoppedTime_pathFiltration ha t) (measurable_stoppedTime_pathFiltration hβ t)
    (fun p => min_le_min_left _ (haβ p)) (fun _ => min_le_left _ _) hA
  let : MeasurableSpace GLContourPath := pathFiltration t
  have hE' := hE.preimage (measurable_fst : Measurable (Prod.fst : GLContourPath × ℂ → GLContourPath))
  have hm := (((measurable_glWindowLogDeriv t β hβ).sub
    (measurable_glWindowLogDeriv t a ha)).sub hI).indicator hE'
  convert hm using 1
  funext q
  by_cases hq : q.1 ∈ E ∩ {p | a p ≤ t}
  · simp only [glFixedContourLogWindowResidualJet, A, J, Function.comp_apply, Pi.sub_apply,
      indicator_of_mem hq, indicator_of_mem (show q ∈ Prod.fst ⁻¹' (E ∩ {p | a p ≤ t}) from hq)]
  · simp only [glFixedContourLogWindowResidualJet, indicator_of_notMem hq,
      indicator_of_notMem (show q ∉ Prod.fst ⁻¹' (E ∩ {p | a p ≤ t}) from hq)]

theorem measurable_glFixedContourLogWindowCompensatorJet (a β : GLContourPath → Time)
    (ha : IsStoppingTime pathFiltration (fun p => (a p : WithTop Time)))
    (hβ : IsStoppingTime pathFiltration (fun p => (β p : WithTop Time)))
    (haβ : ∀ p, a p ≤ β p) (E : Set GLContourPath) (t : Time)
    (hE : MeasurableSet[pathFiltration t] (E ∩ {p | a p ≤ t})) :
    @Measurable (GLContourPath × (ℂ × ℂ)) ℂ
      ((pathFiltration (S := LPPlus) t).prod inferInstance) _
      (fun q => glFixedContourLogWindowCompensatorJet a β E t q.1 q.2.1 q.2.2) := by
  let J (q : LPPlus × (ℂ × ℂ)) : Entire × (ℂ × ℂ) := (q.1.val,q.2)
  let A := (fun q : Entire × (ℂ × ℂ) => glContourLogBracketJet q.1 q.2.1 q.2.2) ∘ J
  have hJ : Measurable J := (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  have hA : Measurable A := measurable_glContourLogBracketJet.comp hJ
  have hI := measurable_pastIntervalIntegral_prod (S := LPPlus) (Z := ℂ × ℂ) (G := ℂ)
    t _ _ (measurable_stoppedTime_pathFiltration ha t) (measurable_stoppedTime_pathFiltration hβ t)
    (fun p => min_le_min_left _ (haβ p)) (fun _ => min_le_left _ _) hA
  let : MeasurableSpace GLContourPath := pathFiltration t
  have hE' := hE.preimage (measurable_fst :
    Measurable (Prod.fst : GLContourPath × (ℂ × ℂ) → GLContourPath))
  convert hI.indicator hE' using 1
  funext q
  by_cases hq : q.1 ∈ E ∩ {p | a p ≤ t}
  · simp only [glFixedContourLogWindowCompensatorJet, A, J, Function.comp_apply,
      indicator_of_mem hq, indicator_of_mem (show q ∈ Prod.fst ⁻¹' (E ∩ {p | a p ≤ t}) from hq)]
  · simp only [glFixedContourLogWindowCompensatorJet, indicator_of_notMem hq,
      indicator_of_notMem (show q ∉ Prod.fst ⁻¹' (E ∩ {p | a p ≤ t}) from hq)]

/-- On the chosen interval, the Borel version is literally the exact
logarithmic residual. Before the start both sides vanish. -/
theorem glFixedContourLogWindowResidualJet_eq (θ : ℝ) (σ β : GLContourPath → Time)
    (E : Set GLContourPath) (t : Time) (p : GLContourPath) (z : ℂ) (hσβ : σ p ≤ β p)
    (h : p ∈ E → ∀ u ∈ Icc (σ p) (β p), (p u).val.val z ≠ 0) :
    glFixedContourLogWindowResidualJet θ σ β E t p z =
      glFixedContourLogResidual θ id σ (fun t p => max (σ p) (min t (β p))) E t p z := by
  by_cases hp : p ∈ E
  · by_cases ht : σ p ≤ t
    · have he : p ∈ E ∩ {p | σ p ≤ t} := ⟨hp,ht⟩
      have hb : σ p ≤ min t (β p) := le_min ht hσβ
      have hb' : (σ p : ℝ) ≤ ((min t (β p) : Time) : ℝ) := by exact_mod_cast hb
      simp only [glFixedContourLogWindowResidualJet, glFixedContourLogResidual, indicator_of_mem hp,
        indicator_of_mem he, min_eq_right ht, max_eq_right hb, id_eq]
      congr 1
      apply intervalIntegral.integral_congr
      intro q hq
      rw [uIcc_of_le hb'] at hq
      have hqt := hpFixedContour_time_mem hq
      exact glContourLogDriftJet_eq θ (p q.toNNReal).val z
        (h hp q.toNNReal ⟨hqt.1, hqt.2.trans (min_le_right _ _)⟩)
    · have he : p ∉ E ∩ {p | σ p ≤ t} := fun h => ht h.2
      have hb : min t (β p) ≤ σ p := (min_le_left _ _).trans (le_of_not_ge ht)
      simp only [glFixedContourLogWindowResidualJet, glFixedContourLogResidual, indicator_of_mem hp,
        indicator_of_notMem he, max_eq_left hb, id_eq, sub_self, intervalIntegral.integral_same]
  · have he : p ∉ E ∩ {p | σ p ≤ t} := fun h => hp h.1
    simp only [glFixedContourLogWindowResidualJet, glFixedContourLogResidual,
      indicator_of_notMem hp, indicator_of_notMem he]

/-- The fixed window bracket version agrees with the actual mixed
derivative of the logarithmic covariance on the entire window. -/
theorem glFixedContourLogWindowCompensatorJet_eq (σ β : GLContourPath → Time)
    (E : Set GLContourPath) (t : Time) (p : GLContourPath) (z w : ℂ) (hσβ : σ p ≤ β p)
    (h₁ : p ∈ E → ∀ u ∈ Icc (σ p) (β p), (p u).val.val z ≠ 0)
    (h₂ : p ∈ E → ∀ u ∈ Icc (σ p) (β p), (p u).val.val w ≠ 0) :
    glFixedContourLogWindowCompensatorJet σ β E t p z w =
      glFixedContourLogCompensator id σ (fun t p => max (σ p) (min t (β p))) E t p z w := by
  by_cases hp : p ∈ E
  · by_cases ht : σ p ≤ t
    · have he : p ∈ E ∩ {p | σ p ≤ t} := ⟨hp,ht⟩
      have hb : σ p ≤ min t (β p) := le_min ht hσβ
      have hb' : (σ p : ℝ) ≤ ((min t (β p) : Time) : ℝ) := by exact_mod_cast hb
      simp only [glFixedContourLogWindowCompensatorJet, glFixedContourLogCompensator,
        indicator_of_mem hp, indicator_of_mem he, min_eq_right ht, max_eq_right hb, id_eq]
      apply intervalIntegral.integral_congr
      intro q hq
      rw [uIcc_of_le hb'] at hq
      have hqt := hpFixedContour_time_mem hq
      let hU : q.toNNReal ∈ Icc (σ p) (β p) := ⟨hqt.1, hqt.2.trans (min_le_right _ _)⟩
      exact glContourLogBracketJet_eq (p q.toNNReal).val z w (h₁ hp _ hU) (h₂ hp _ hU)
    · have he : p ∉ E ∩ {p | σ p ≤ t} := fun h => ht h.2
      have hb : min t (β p) ≤ σ p := (min_le_left _ _).trans (le_of_not_ge ht)
      simp only [glFixedContourLogWindowCompensatorJet, glFixedContourLogCompensator,
        indicator_of_mem hp, indicator_of_notMem he, max_eq_left hb, intervalIntegral.integral_same]
  · have he : p ∉ E ∩ {p | σ p ≤ t} := fun h => hp h.1
    simp only [glFixedContourLogWindowCompensatorJet, glFixedContourLogCompensator,
      indicator_of_notMem hp, indicator_of_notMem he]

private theorem norm_glWindow_integral_le {F : ℝ → ℂ} {a b t : Time} {C : ℝ}
    (hab : a ≤ b) (hbt : b ≤ t) (hC : 0 ≤ C)
    (hF : ∀ r ∈ Ioc (a : ℝ) (b : ℝ), ‖F r‖ ≤ C) :
    ‖∫ r in (a : ℝ)..(b : ℝ), F r‖ ≤ C * (t : ℝ) := by
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hbt' : (b : ℝ) ≤ t := by exact_mod_cast hbt
  have hBound := intervalIntegral.norm_integral_le_of_norm_le_const (a := (a : ℝ)) (b := (b : ℝ))
    (by rwa [uIoc_of_le hab'])
  refine hBound.trans (mul_le_mul_of_nonneg_left ?_ hC)
  rw [abs_of_nonneg (sub_nonneg.mpr hab')]
  exact (sub_le_self _ a.coe_nonneg).trans hbt'

set_option maxHeartbeats 1200000 in
/-- One pair of jointly raw-past measurable versions on the two collars.
Both versions are bounded uniformly in time by deterministic constants
and agree with the exact GL fields on one all-time full-measure event. -/
theorem exists_glFixedContour_boundedWindowVersions
    (θ : ℝ) (μ : Measure GLContourPath)
    (a β : GLContourPath → Time)
    (ha : IsStoppingTime pathFiltration (fun p => (a p : WithTop Time)))
    (hβ : IsStoppingTime pathFiltration (fun p => (β p : WithTop Time)))
    (haβ : ∀ p, a p ≤ β p) (T : Time) (hβT : ∀ p, β p ≤ T)
    (E : Set GLContourPath) (hE : ∀ t, MeasurableSet[pathFiltration t] (E ∩ {p | a p ≤ t}))
    (U V : Set ℂ) (δ : ℝ) (R Z : ℝ≥0) (hδ : 0 < δ)
    (hZ : ∀ z ∈ U ∪ V, ‖z‖ ≤ (Z : ℝ))
    (hChart : ∀ᵐ p ∂μ, p ∈ E → ∀ u ∈ Icc (a p) (β p),
      ∀ z ∈ U ∪ V,
      δ ≤ ‖(p u).val.val z‖ ∧ ‖(p u).val.val z‖ ≤ (R : ℝ) ∧
        ‖deriv (p u).val.val z‖ ≤ (R : ℝ) ∧ ‖deriv (deriv (p u).val.val) z‖ ≤ (R : ℝ))
    (hCov : ∀ᵐ p ∂μ, p ∈ E → ∀ u ∈ Ioc (a p) (β p),
      ∀ z ∈ U, ∀ w ∈ V,
      ‖covariationDensity (p u).val.val z w‖ ≤ (R : ℝ) ∧
      ‖deriv (fun x => covariationDensity (p u).val.val x w) z‖ ≤ (R : ℝ) ∧
      ‖deriv (covariationDensity (p u).val.val z) w‖ ≤ (R : ℝ) ∧
      ‖deriv (fun x => deriv (covariationDensity (p u).val.val x) w) z‖ ≤ (R : ℝ)) :
    ∃ (H : Time → GLContourPath → ℂ → ℂ)
      (B : Time → GLContourPath → ℂ → ℂ → ℂ) (C₁ C₂ : ℝ),
      (∀ t, @Measurable (GLContourPath × ℂ) ℂ ((pathFiltration (S := LPPlus) t).prod inferInstance)
        _ (fun q => H t q.1 q.2)) ∧
      (∀ t, @Measurable (GLContourPath × (ℂ × ℂ)) ℂ
        ((pathFiltration (S := LPPlus) t).prod inferInstance) _ (fun q => B t q.1 q.2.1 q.2.2)) ∧
      0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      (∀ t p z, ‖H t p z‖ ≤ C₁) ∧ (∀ t p z w, ‖B t p z w‖ ≤ C₂) ∧
      ∀ᵐ p ∂μ, ∀ t,
        EqOn (H t p) (glFixedContourLogResidual θ id a (fun t p => max (a p) (min t (β p))) E t p)
          (U ∪ V) ∧
        ∀ z ∈ U, ∀ w ∈ V,
          B t p z w =
            glFixedContourLogCompensator id a (fun t p => max (a p) (min t (β p))) E t p z w := by
  let P := (R : ℝ) / δ
  let D := glContourLogDriftJetBound θ δ R Z
  let C := (8 * (R : ℝ)^3 / δ^4) / 2
  have hP : 0 ≤ P := by unfold P; positivity
  have hD : 0 ≤ D := by unfold D glContourLogDriftJetBound hpLogDriftJetBound; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  let DH : ℝ := P + P + D * (T : ℝ)
  let DB : ℝ := C * (T : ℝ)
  let H (t : Time) (p : GLContourPath) (z : ℂ) :=
    hpTruncateContourField DH (glFixedContourLogWindowResidualJet θ a β E t p z)
  let B (t : Time) (p : GLContourPath) (z w : ℂ) :=
    hpTruncateContourField DB (glFixedContourLogWindowCompensatorJet a β E t p z w)
  have hH : 0 ≤ DH := by unfold DH; positivity
  have hB : 0 ≤ DB := by unfold DB; positivity
  refine ⟨H,B,DH,DB,?_,?_,hH,hB,fun t p z => norm_hpTruncateContourField_le hH _,
    fun t p z w => norm_hpTruncateContourField_le hB _,?_⟩
  · intro t
    exact (measurable_hpTruncateContourField DH).comp
      (measurable_glFixedContourLogWindowResidualJet θ a β ha hβ haβ E t (hE t))
  · intro t
    exact (measurable_hpTruncateContourField DB).comp
      (measurable_glFixedContourLogWindowCompensatorJet a β ha hβ haβ E t (hE t))
  · filter_upwards [hChart, hCov] with p hp hc t
    let v := min t (β p)
    have hv : v ≤ β p := min_le_right _ _
    have ht : v ≤ T := hv.trans (hβT p)
    have hne {z : ℂ} (hz : z ∈ U ∪ V)
        (he : p ∈ E) (u : Time) (hu : u ∈ Icc (a p) (β p)) : (p u).val.val z ≠ 0 :=
      norm_pos_iff.mp (hδ.trans_le (hp he u hu z hz).1)
    have hChartRange (q : ℝ) (hq : q ∈ Ioc (a p : ℝ) (v : ℝ)) :
        q.toNNReal ∈ Ioc (a p) (β p) := by
      have hq₀ : 0 ≤ q := (a p).coe_nonneg.trans (le_of_lt hq.1)
      have hq₁ : a p < q.toNNReal := by
        exact_mod_cast hq.1.trans_eq (Real.coe_toNNReal _ hq₀).symm
      exact ⟨hq₁, (Real.toNNReal_le_iff_le_coe.mpr hq.2).trans hv⟩
    have hRBound (z : ℂ) (hz : z ∈ U ∪ V) :
        ‖glFixedContourLogWindowResidualJet θ a β E t p z‖ ≤ DH := by
      by_cases he : p ∈ E ∩ {p | a p ≤ t}
      · have hab : a p ≤ v := le_min he.2 (haβ p)
        have ha' : a p ∈ Icc (a p) (β p) := ⟨le_rfl,haβ p⟩
        have hb' : v ∈ Icc (a p) (β p) := ⟨hab,hv⟩
        have hn₀ := hp he.1 _ ha' z hz
        have hn₁ := hp he.1 _ hb' z hz
        have hI := norm_glWindow_integral_le (F := fun q => glContourLogDriftJet θ (p q.toNNReal).val z)
          hab ht hD (fun q hq => by
            have hq' := hChartRange q hq
            obtain ⟨hF,hF₀,hF₁,hF₂⟩ := hp he.1 _ ⟨hq'.1.le,hq'.2⟩ z hz
            exact norm_glContourLogDriftJet_le θ (p q.toNNReal).val z hδ hF hF₀ hF₁ hF₂ (hZ z hz))
        simp only [glFixedContourLogWindowResidualJet, indicator_of_mem he, min_eq_right (show a p ≤ t from he.2)]
        exact (norm_sub_le _ _).trans (add_le_add
          ((norm_sub_le _ _).trans (add_le_add
            (norm_hpLogDeriv_le (p v).val z hδ hn₁.1 hn₁.2.2.1)
            (norm_hpLogDeriv_le (p (a p)).val z hδ hn₀.1 hn₀.2.2.1))) hI)
      · simpa only [glFixedContourLogWindowResidualJet, indicator_of_notMem he, norm_zero] using hH
    have hCBound (z : ℂ) (hz : z ∈ U) (w : ℂ) (hw : w ∈ V) :
        ‖glFixedContourLogWindowCompensatorJet a β E t p z w‖ ≤ DB := by
      by_cases he : p ∈ E ∩ {p | a p ≤ t}
      · have hab : a p ≤ v := le_min he.2 (haβ p)
        simp only [glFixedContourLogWindowCompensatorJet, indicator_of_mem he, min_eq_right (show a p ≤ t from he.2)]
        apply norm_glWindow_integral_le hab ht hC
        intro q hq
        have hq' := hChartRange q hq
        obtain ⟨hf₁, hF₁, hD₁, _⟩ := hp he.1 _ ⟨hq'.1.le,hq'.2⟩ z (Or.inl hz)
        obtain ⟨hf₂, hF₂, hD₂, _⟩ := hp he.1 _ ⟨hq'.1.le,hq'.2⟩ w (Or.inr hw)
        obtain ⟨h₀,h₁,h₂,h₁₂⟩ := hc he.1 _ hq' z hz w hw
        exact norm_glContourLogBracketJet_le (p q.toNNReal).val z w hδ
          hf₁ hf₂ hF₁ hF₂ hD₁ hD₂ h₀ h₁ h₂ h₁₂
      · simpa only [glFixedContourLogWindowCompensatorJet, indicator_of_notMem he, norm_zero] using hB
    constructor
    · intro z hz
      change hpTruncateContourField DH _ = _
      rw [hpTruncateContourField_eq (hRBound z hz)]
      exact glFixedContourLogWindowResidualJet_eq θ a β E t p z (haβ p) (hne hz)
    · intro z hz w hw
      change hpTruncateContourField DB _ = _
      rw [hpTruncateContourField_eq (hCBound z hz w hw)]
      exact glFixedContourLogWindowCompensatorJet_eq a β E t p z w (haβ p)
        (hne (Or.inl hz)) (hne (Or.inr hw))

end GLNSpde
