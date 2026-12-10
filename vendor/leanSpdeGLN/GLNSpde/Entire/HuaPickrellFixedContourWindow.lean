import GLNSpde.Entire.HuaPickrellFixedContourFields

/-! Jointly Borel fixed-circle fields on an interval with two stopped
endpoints. No zero-free spectral chart is needed before the lower endpoint. -/

noncomputable section

open Complex Filter MeasureTheory Metric Set TopologicalSpace
open scoped NNReal Topology

namespace GLNSpde
open Draft

section Interval

variable {S : Type} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
  [MetrizableSpace S] [SecondCountableTopology S]

/-- Joint chronological measurability for a Borel field integrated
between two bounded observation times. The integral is taken directly
over the window so the field need not be integrable before it. -/
theorem measurable_pastIntervalIntegral_prod {Z G : Type} [mZ : MeasurableSpace Z]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (t : Time) (a b : Path S → Time)
    (ha : Measurable[pathFiltration t] a) (hb : Measurable[pathFiltration t] b)
    (hab : ∀ p, a p ≤ b p) (hbt : ∀ p, b p ≤ t)
    {A : S × Z → G} (hA : Measurable A) :
    @Measurable (Path S × Z) G ((pathFiltration (S := S) t).prod mZ) _
      (fun q => ∫ r in (a q.1 : ℝ)..(b q.1 : ℝ), A (q.1 r.toNNReal, q.2)) := by
  let : MeasurableSpace (Path S) := pathFiltration t
  let R (x : Path S × (Z × ℝ)) := x.2.2.toNNReal
  have hR : Measurable R :=
    continuous_real_toNNReal.measurable.comp (measurable_snd.comp measurable_snd)
  have hEval := measurable_pastPathEval t hR
  let J (x : (Path S × Z) × ℝ) : Path S × (Z × ℝ) := (x.1.1, x.1.2, x.2)
  have hJ : Measurable J := (measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  let F (x : (Path S × Z) × ℝ) : G := A (x.1.1 (min x.2.toNNReal t), x.1.2)
  have hF : Measurable F := hA.comp ((hEval.comp hJ).prodMk (measurable_snd.comp measurable_fst))
  let W : Set ((Path S × Z) × ℝ) := {x | x.2 ∈ Ioc (a x.1.1 : ℝ) (b x.1.1 : ℝ)}
  have hW : MeasurableSet W :=
    (measurableSet_lt (NNReal.continuous_coe.measurable.comp
      (ha.comp (measurable_fst.comp measurable_fst))) measurable_snd).inter
      (measurableSet_le measurable_snd (NNReal.continuous_coe.measurable.comp
        (hb.comp (measurable_fst.comp measurable_fst))))
  have hI := ((hF.indicator hW).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  convert hI using 1
  funext q
  have hab' : (a q.1 : ℝ) ≤ b q.1 := by exact_mod_cast hab q.1
  have he (r : ℝ) : W.indicator F (q, r) =
      (Ioc (a q.1 : ℝ) (b q.1 : ℝ)).indicator (fun u => A (q.1 u.toNNReal,q.2)) r := by
    by_cases hr : r ∈ Ioc (a q.1 : ℝ) (b q.1 : ℝ)
    · have ht := (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans (hbt q.1)
      rw [indicator_of_mem (show (q, r) ∈ W from hr), indicator_of_mem hr]
      simp only [F, min_eq_left ht]
    · rw [indicator_of_notMem (show (q, r) ∉ W from hr), indicator_of_notMem hr]
  simp only [he, intervalIntegral.integral_of_le hab', integral_indicator measurableSet_Ioc]

end Interval

private abbrev HPContourPath := Path (LP (1/2))

private instance : MetrizableSpace (LP (1/2)) :=
  ((Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding (Subtype.val : Entire → C(ℂ, ℂ))).comp
    (Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding (Subtype.val : LP (1/2) → Entire))).metrizableSpace

private instance : SecondCountableTopology (LP (1/2)) :=
  ((Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding (Subtype.val : Entire → C(ℂ, ℂ))).comp
    (Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding (Subtype.val : LP (1/2) → Entire))).secondCountableTopology

/-- The arbitrary-start logarithmic field. The relative window is active
only when its selected start has been reached. -/
def hpFixedContourLogWindowResidualJet (s : ℂ) (σ β : HPContourPath → Time)
    (E : Set HPContourPath) (t : Time) (p : HPContourPath) (z : ℂ) : ℂ :=
  (E ∩ {p | σ p ≤ t}).indicator (fun p =>
    logDeriv (p (min t (β p))).val.val z - logDeriv (p (min t (σ p))).val.val z -
    ∫ q in ((min t (σ p) : Time) : ℝ)..((min t (β p) : Time) : ℝ),
      hpLogDriftDerivativeJet s (p q.toNNReal).val z) p

/-- The bilinear compensated field on the same arbitrary-start window. -/
def hpFixedContourLogWindowCompensatorJet (σ β : HPContourPath → Time)
    (E : Set HPContourPath) (t : Time) (p : HPContourPath) (z w : ℂ) : ℂ :=
  (E ∩ {p | σ p ≤ t}).indicator (fun p =>
    ∫ q in ((min t (σ p) : Time) : ℝ)..((min t (β p) : Time) : ℝ),
      hpLogNoiseBracketJet (p q.toNNReal).val z w) p

private theorem measurable_hpWindowLogDeriv (t : Time) (τ : HPContourPath → Time)
    (hτ : IsStoppingTime pathFiltration (fun p => (τ p : WithTop Time))) :
    @Measurable (HPContourPath × ℂ) ℂ ((pathFiltration (S := LP (1/2)) t).prod inferInstance) _
      (fun q => logDeriv (q.1 (min t (τ q.1))).val.val q.2) := by
  let : MeasurableSpace HPContourPath := pathFiltration t
  have hT : Measurable (fun q : HPContourPath × ℂ => min t (τ q.1)) :=
    (measurable_stoppedTime_pathFiltration hτ t).comp measurable_fst
  have hX := measurable_pastPathEval t hT
  have he (p : HPContourPath) : min (min t (τ p)) t = min t (τ p) := min_eq_left (min_le_left _ _)
  simp_rw [he] at hX
  exact measurable_hpLogDeriv_state.comp (hX.prodMk measurable_snd)

/-- The arbitrary-start logarithmic residual is jointly raw-past
measurable with the spectral variable. -/
theorem measurable_hpFixedContourLogWindowResidualJet (s : ℂ) (σ β : HPContourPath → Time)
    (hσ : IsStoppingTime pathFiltration (fun p => (σ p : WithTop Time)))
    (hβ : IsStoppingTime pathFiltration (fun p => (β p : WithTop Time)))
    (hσβ : ∀ p, σ p ≤ β p) (E : Set HPContourPath) (t : Time)
    (hE : MeasurableSet[pathFiltration t] (E ∩ {p | σ p ≤ t})) :
    @Measurable (HPContourPath × ℂ) ℂ ((pathFiltration (S := LP (1/2)) t).prod inferInstance) _
      (fun q => hpFixedContourLogWindowResidualJet s σ β E t q.1 q.2) := by
  let J (q : LP (1/2) × ℂ) : Entire × ℂ := (q.1.val,q.2)
  let A := (fun q : Entire × ℂ => hpLogDriftDerivativeJet s q.1 q.2) ∘ J
  have hJ : Measurable J := (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  have hA : Measurable A := (measurable_hpLogDriftDerivativeJet s).comp hJ
  have hI := measurable_pastIntervalIntegral_prod (S := LP (1/2)) (Z := ℂ) (G := ℂ)
    t _ _ (measurable_stoppedTime_pathFiltration hσ t) (measurable_stoppedTime_pathFiltration hβ t)
    (fun p => min_le_min_left _ (hσβ p)) (fun _ => min_le_left _ _) hA
  let : MeasurableSpace HPContourPath := pathFiltration t
  have hE' := hE.preimage (measurable_fst : Measurable (Prod.fst : HPContourPath × ℂ → HPContourPath))
  have hm := (((measurable_hpWindowLogDeriv t β hβ).sub
    (measurable_hpWindowLogDeriv t σ hσ)).sub hI).indicator hE'
  convert hm using 1
  funext q
  by_cases hq : q.1 ∈ E ∩ {p | σ p ≤ t}
  · simp only [hpFixedContourLogWindowResidualJet, A, J, Function.comp_apply, Pi.sub_apply,
      indicator_of_mem hq, indicator_of_mem (show q ∈ Prod.fst ⁻¹' (E ∩ {p | σ p ≤ t}) from hq)]
  · simp only [hpFixedContourLogWindowResidualJet, indicator_of_notMem hq,
      indicator_of_notMem (show q ∉ Prod.fst ⁻¹' (E ∩ {p | σ p ≤ t}) from hq)]

/-- The arbitrary-start compensated field is jointly raw-past measurable
for the two spectral variables. -/
theorem measurable_hpFixedContourLogWindowCompensatorJet (σ β : HPContourPath → Time)
    (hσ : IsStoppingTime pathFiltration (fun p => (σ p : WithTop Time)))
    (hβ : IsStoppingTime pathFiltration (fun p => (β p : WithTop Time)))
    (hσβ : ∀ p, σ p ≤ β p) (E : Set HPContourPath) (t : Time)
    (hE : MeasurableSet[pathFiltration t] (E ∩ {p | σ p ≤ t})) :
    @Measurable (HPContourPath × (ℂ × ℂ)) ℂ
      ((pathFiltration (S := LP (1/2)) t).prod inferInstance) _
      (fun q => hpFixedContourLogWindowCompensatorJet σ β E t q.1 q.2.1 q.2.2) := by
  let J (q : LP (1/2) × (ℂ × ℂ)) : Entire × (ℂ × ℂ) := (q.1.val,q.2)
  let A := (fun q : Entire × (ℂ × ℂ) => hpLogNoiseBracketJet q.1 q.2.1 q.2.2) ∘ J
  have hJ : Measurable J := (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  have hA : Measurable A := measurable_hpLogNoiseBracketJet.comp hJ
  have hI := measurable_pastIntervalIntegral_prod (S := LP (1/2)) (Z := ℂ × ℂ) (G := ℂ)
    t _ _ (measurable_stoppedTime_pathFiltration hσ t) (measurable_stoppedTime_pathFiltration hβ t)
    (fun p => min_le_min_left _ (hσβ p)) (fun _ => min_le_left _ _) hA
  let : MeasurableSpace HPContourPath := pathFiltration t
  have hE' := hE.preimage (measurable_fst :
    Measurable (Prod.fst : HPContourPath × (ℂ × ℂ) → HPContourPath))
  convert hI.indicator hE' using 1
  funext q
  by_cases hq : q.1 ∈ E ∩ {p | σ p ≤ t}
  · simp only [hpFixedContourLogWindowCompensatorJet, A, J, Function.comp_apply,
      indicator_of_mem hq, indicator_of_mem (show q ∈ Prod.fst ⁻¹' (E ∩ {p | σ p ≤ t}) from hq)]
  · simp only [hpFixedContourLogWindowCompensatorJet, indicator_of_notMem hq,
      indicator_of_notMem (show q ∉ Prod.fst ⁻¹' (E ∩ {p | σ p ≤ t}) from hq)]

/-- On the chosen interval, the Borel version is literally the exact
logarithmic residual. Before the start both sides vanish. -/
theorem hpFixedContourLogWindowResidualJet_eq (s : ℂ) (σ β : HPContourPath → Time)
    (E : Set HPContourPath) (t : Time) (p : HPContourPath) (z : ℂ) (hσβ : σ p ≤ β p)
    (h : p ∈ E → ∀ u ∈ Icc (σ p) (β p), (p u).val.val z ≠ 0) :
    hpFixedContourLogWindowResidualJet s σ β E t p z =
      hpFixedContourLogResidual s id σ (fun t p => max (σ p) (min t (β p))) E t p z := by
  by_cases hp : p ∈ E
  · by_cases ht : σ p ≤ t
    · have he : p ∈ E ∩ {p | σ p ≤ t} := ⟨hp,ht⟩
      have hb : σ p ≤ min t (β p) := le_min ht hσβ
      have hb' : (σ p : ℝ) ≤ ((min t (β p) : Time) : ℝ) := by exact_mod_cast hb
      simp only [hpFixedContourLogWindowResidualJet, hpFixedContourLogResidual, indicator_of_mem hp,
        indicator_of_mem he, min_eq_right ht, max_eq_right hb, id_eq]
      congr 1
      apply intervalIntegral.integral_congr
      intro q hq
      rw [uIcc_of_le hb'] at hq
      have hqt := hpFixedContour_time_mem hq
      exact hpLogDriftDerivativeJet_eq s (p q.toNNReal).val z
        (h hp q.toNNReal ⟨hqt.1, hqt.2.trans (min_le_right _ _)⟩)
    · have he : p ∉ E ∩ {p | σ p ≤ t} := fun h => ht h.2
      have hb : min t (β p) ≤ σ p := (min_le_left _ _).trans (le_of_not_ge ht)
      simp only [hpFixedContourLogWindowResidualJet, hpFixedContourLogResidual, indicator_of_mem hp,
        indicator_of_notMem he, max_eq_left hb, id_eq, sub_self, intervalIntegral.integral_same]
  · have he : p ∉ E ∩ {p | σ p ≤ t} := fun h => hp h.1
    simp only [hpFixedContourLogWindowResidualJet, hpFixedContourLogResidual,
      indicator_of_notMem hp, indicator_of_notMem he]

/-- The fixed window bracket version agrees with the actual mixed
derivative of the logarithmic covariance on the entire window. -/
theorem hpFixedContourLogWindowCompensatorJet_eq (σ β : HPContourPath → Time)
    (E : Set HPContourPath) (t : Time) (p : HPContourPath) (z w : ℂ) (hσβ : σ p ≤ β p)
    (h₁ : p ∈ E → ∀ u ∈ Icc (σ p) (β p), (p u).val.val z ≠ 0)
    (h₂ : p ∈ E → ∀ u ∈ Icc (σ p) (β p), (p u).val.val w ≠ 0) :
    hpFixedContourLogWindowCompensatorJet σ β E t p z w =
      hpFixedContourLogCompensator id σ (fun t p => max (σ p) (min t (β p))) E t p z w := by
  by_cases hp : p ∈ E
  · by_cases ht : σ p ≤ t
    · have he : p ∈ E ∩ {p | σ p ≤ t} := ⟨hp,ht⟩
      have hb : σ p ≤ min t (β p) := le_min ht hσβ
      have hb' : (σ p : ℝ) ≤ ((min t (β p) : Time) : ℝ) := by exact_mod_cast hb
      simp only [hpFixedContourLogWindowCompensatorJet, hpFixedContourLogCompensator,
        indicator_of_mem hp, indicator_of_mem he, min_eq_right ht, max_eq_right hb, id_eq]
      apply intervalIntegral.integral_congr
      intro q hq
      rw [uIcc_of_le hb'] at hq
      have hqt := hpFixedContour_time_mem hq
      let hU : q.toNNReal ∈ Icc (σ p) (β p) := ⟨hqt.1, hqt.2.trans (min_le_right _ _)⟩
      exact hpLogNoiseBracketJet_eq (p q.toNNReal) z w (h₁ hp _ hU) (h₂ hp _ hU)
    · have he : p ∉ E ∩ {p | σ p ≤ t} := fun h => ht h.2
      have hb : min t (β p) ≤ σ p := (min_le_left _ _).trans (le_of_not_ge ht)
      simp only [hpFixedContourLogWindowCompensatorJet, hpFixedContourLogCompensator,
        indicator_of_mem hp, indicator_of_notMem he, max_eq_left hb, intervalIntegral.integral_same]
  · have he : p ∉ E ∩ {p | σ p ≤ t} := fun h => hp h.1
    simp only [hpFixedContourLogWindowCompensatorJet, hpFixedContourLogCompensator,
      indicator_of_notMem hp, indicator_of_notMem he]

private theorem norm_hpWindow_integral_le {F : ℝ → ℂ} {a b t : Time} {C : ℝ}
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
/-- Simultaneously bounded, jointly measurable versions of the two
arbitrary-start fixed-circle fields. Bounds and exact agreement only use
the selected closed time window. Covariance rates are needed at the
strictly positive integration times after the start. -/
theorem exists_hpFixedContour_boundedWindowVersions (s : ℂ) (μ : PathLaw (LP (1/2)))
    (σ β : HPContourPath → Time)
    (hσ : IsStoppingTime pathFiltration (fun p => (σ p : WithTop Time)))
    (hβ : IsStoppingTime pathFiltration (fun p => (β p : WithTop Time)))
    (hσβ : ∀ p, σ p ≤ β p) (E : Set HPContourPath)
    (hE : ∀ t, MeasurableSet[pathFiltration t] (E ∩ {p | σ p ≤ t}))
    (c₁ c₂ : ℂ) (r₁ r₂ δ : ℝ) (R : ℝ≥0) (hδ : 0 < δ)
    (hChart : ∀ᵐ p ∂μ.toMeasure, p ∈ E → ∀ u ∈ Icc (σ p) (β p),
      ∀ z ∈ sphere c₁ |r₁| ∪ sphere c₂ |r₂|,
      δ ≤ ‖(p u).val.val z‖ ∧ ‖(p u).val.val z‖ ≤ R ∧
      ‖deriv (p u).val.val z‖ ≤ R ∧ ‖deriv (deriv (p u).val.val) z‖ ≤ R)
    (hCov : ∀ᵐ p ∂μ.toMeasure, p ∈ E → ∀ u ∈ Ioc (σ p) (β p),
      ∀ z ∈ sphere c₁ |r₁|, ∀ w ∈ sphere c₂ |r₂|,
      ‖covariationDensity (p u).val.val z w‖ ≤ R ∧
      ‖deriv (fun a => covariationDensity (p u).val.val a w) z‖ ≤ R ∧
      ‖deriv (covariationDensity (p u).val.val z) w‖ ≤ R ∧
      ‖deriv (fun a => deriv (covariationDensity (p u).val.val a) w) z‖ ≤ R) :
    ∃ (H : Time → HPContourPath → ℂ → ℂ) (B : Time → HPContourPath → ℂ → ℂ → ℂ),
      (∀ t, @Measurable (HPContourPath × ℂ) ℂ ((pathFiltration (S := LP (1/2)) t).prod inferInstance)
        _ (fun q => H t q.1 q.2)) ∧
      (∀ t, @Measurable (HPContourPath × (ℂ × ℂ)) ℂ
        ((pathFiltration (S := LP (1/2)) t).prod inferInstance) _ (fun q => B t q.1 q.2.1 q.2.2)) ∧
      (∀ t, ∃ D : ℝ, ∀ p z, ‖H t p z‖ ≤ D) ∧
      (∀ t, ∃ D : ℝ, ∀ p z w, ‖B t p z w‖ ≤ D) ∧
      ∀ᵐ p ∂μ.toMeasure, ∀ t,
        EqOn (H t p)
          (hpFixedContourLogResidual s id σ (fun t p => max (σ p) (min t (β p))) E t p)
          (sphere c₁ |r₁| ∪ sphere c₂ |r₂|) ∧
        ∀ z ∈ sphere c₁ |r₁|, ∀ w ∈ sphere c₂ |r₂|,
          B t p z w =
            hpFixedContourLogCompensator id σ (fun t p => max (σ p) (min t (β p))) E t p z w := by
  let Z := (‖c₁‖ + |r₁|) + (‖c₂‖ + |r₂|)
  let P := (R : ℝ) / δ
  let D := hpLogDriftJetBound s δ R Z
  let C := 8 * (R : ℝ)^3 / δ^4
  have hP : 0 ≤ P := by unfold P; positivity
  have hD : 0 ≤ D := by unfold D hpLogDriftJetBound Z; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  let DH (t : Time) := P + P + D * (t : ℝ)
  let DB (t : Time) := C * (t : ℝ)
  let H (t : Time) (p : HPContourPath) (z : ℂ) :=
    hpTruncateContourField (DH t) (hpFixedContourLogWindowResidualJet s σ β E t p z)
  let B (t : Time) (p : HPContourPath) (z w : ℂ) :=
    hpTruncateContourField (DB t) (hpFixedContourLogWindowCompensatorJet σ β E t p z w)
  have hH (t : Time) : 0 ≤ DH t := by unfold DH; positivity
  have hB (t : Time) : 0 ≤ DB t := by unfold DB; positivity
  refine ⟨H,B,?_,?_,fun t => ⟨DH t,fun p z => norm_hpTruncateContourField_le (hH t) _⟩,
    fun t => ⟨DB t,fun p z w => norm_hpTruncateContourField_le (hB t) _⟩,?_⟩
  · intro t
    exact (measurable_hpTruncateContourField (DH t)).comp
      (measurable_hpFixedContourLogWindowResidualJet s σ β hσ hβ hσβ E t (hE t))
  · intro t
    exact (measurable_hpTruncateContourField (DB t)).comp
      (measurable_hpFixedContourLogWindowCompensatorJet σ β hσ hβ hσβ E t (hE t))
  · filter_upwards [hChart, hCov] with p hp hc t
    let v := min t (β p)
    have hv : v ≤ β p := min_le_right _ _
    have ht : v ≤ t := min_le_left _ _
    have hZ {z : ℂ} (hz : z ∈ sphere c₁ |r₁| ∪ sphere c₂ |r₂|) : ‖z‖ ≤ Z := by
      rcases hz with hz | hz
      · exact (norm_le_center_add_radius hz).trans (le_add_of_nonneg_right (by positivity))
      · exact (norm_le_center_add_radius hz).trans (le_add_of_nonneg_left (by positivity))
    have hne {z : ℂ} (hz : z ∈ sphere c₁ |r₁| ∪ sphere c₂ |r₂|)
        (he : p ∈ E) (u : Time) (hu : u ∈ Icc (σ p) (β p)) : (p u).val.val z ≠ 0 :=
      norm_pos_iff.mp (hδ.trans_le (hp he u hu z hz).1)
    have hChartRange (q : ℝ) (hq : q ∈ Ioc (σ p : ℝ) (v : ℝ)) :
        q.toNNReal ∈ Ioc (σ p) (β p) := by
      have hq₀ : 0 ≤ q := (σ p).coe_nonneg.trans (le_of_lt hq.1)
      have hq₁ : σ p < q.toNNReal := by
        exact_mod_cast hq.1.trans_eq (Real.coe_toNNReal _ hq₀).symm
      exact ⟨hq₁, (Real.toNNReal_le_iff_le_coe.mpr hq.2).trans hv⟩
    have hRBound (z : ℂ) (hz : z ∈ sphere c₁ |r₁| ∪ sphere c₂ |r₂|) :
        ‖hpFixedContourLogWindowResidualJet s σ β E t p z‖ ≤ DH t := by
      by_cases he : p ∈ E ∩ {p | σ p ≤ t}
      · have hab : σ p ≤ v := le_min he.2 (hσβ p)
        have ha : σ p ∈ Icc (σ p) (β p) := ⟨le_rfl,hσβ p⟩
        have hb : v ∈ Icc (σ p) (β p) := ⟨hab,hv⟩
        have hn₀ := hp he.1 _ ha z hz
        have hn₁ := hp he.1 _ hb z hz
        have hI := norm_hpWindow_integral_le (F := fun q => hpLogDriftDerivativeJet s (p q.toNNReal).val z)
          hab ht hD (fun q hq => by
            have hq' := hChartRange q hq
            obtain ⟨hF,hF₀,hF₁,hF₂⟩ := hp he.1 _ ⟨hq'.1.le,hq'.2⟩ z hz
            exact norm_hpLogDriftDerivativeJet_le s (p q.toNNReal).val z hδ hF hF₀ hF₁ hF₂ (hZ hz))
        simp only [hpFixedContourLogWindowResidualJet, indicator_of_mem he, min_eq_right (show σ p ≤ t from he.2)]
        exact (norm_sub_le _ _).trans (add_le_add
          ((norm_sub_le _ _).trans (add_le_add
            (norm_hpLogDeriv_le (p v).val z hδ hn₁.1 hn₁.2.2.1)
            (norm_hpLogDeriv_le (p (σ p)).val z hδ hn₀.1 hn₀.2.2.1))) hI)
      · simpa only [hpFixedContourLogWindowResidualJet, indicator_of_notMem he, norm_zero] using hH t
    have hCBound (z : ℂ) (hz : z ∈ sphere c₁ |r₁|) (w : ℂ) (hw : w ∈ sphere c₂ |r₂|) :
        ‖hpFixedContourLogWindowCompensatorJet σ β E t p z w‖ ≤ DB t := by
      by_cases he : p ∈ E ∩ {p | σ p ≤ t}
      · have hab : σ p ≤ v := le_min he.2 (hσβ p)
        simp only [hpFixedContourLogWindowCompensatorJet, indicator_of_mem he, min_eq_right (show σ p ≤ t from he.2)]
        apply norm_hpWindow_integral_le hab ht hC
        intro q hq
        have hq' := hChartRange q hq
        obtain ⟨hf₁, hF₁, hD₁, _⟩ := hp he.1 _ ⟨hq'.1.le,hq'.2⟩ z (Or.inl hz)
        obtain ⟨hf₂, hF₂, hD₂, _⟩ := hp he.1 _ ⟨hq'.1.le,hq'.2⟩ w (Or.inr hw)
        obtain ⟨h₀,h₁,h₂,h₁₂⟩ := hc he.1 _ hq' z hz w hw
        exact norm_hpLogNoiseBracketJet_le (p q.toNNReal).val z w hδ
          hf₁ hf₂ hF₁ hF₂ hD₁ hD₂ h₀ h₁ h₂ h₁₂
      · simpa only [hpFixedContourLogWindowCompensatorJet, indicator_of_notMem he, norm_zero] using hB t
    constructor
    · intro z hz
      change hpTruncateContourField (DH t) _ = _
      rw [hpTruncateContourField_eq (hRBound z hz)]
      exact hpFixedContourLogWindowResidualJet_eq s σ β E t p z (hσβ p) (hne hz)
    · intro z hz w hw
      change hpTruncateContourField (DB t) _ = _
      rw [hpTruncateContourField_eq (hCBound z hz w hw)]
      exact hpFixedContourLogWindowCompensatorJet_eq σ β E t p z w (hσβ p)
        (hne (Or.inl hz)) (hne (Or.inr hw))

end GLNSpde
