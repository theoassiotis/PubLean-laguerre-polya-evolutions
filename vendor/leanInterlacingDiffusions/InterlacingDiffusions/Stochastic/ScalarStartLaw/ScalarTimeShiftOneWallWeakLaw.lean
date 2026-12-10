module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftOneWallLifetimeKernel
public import MatrixBougerol.PicardLawTransportBrownian

/-! The actual killed one-wall law does not depend on the choice of
Brownian basis or the artificial exhaustion. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis
open InterlacingDiffusions.Stochastic.ScalarWeakLaw

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private theorem compactKilled_apply_eq_raw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (hX : ∀ s, Measurable (X s))
    (hC : ∀ ω, Continuous (fun s => X s ω))
    (l u : ℝ) (T t : ℝ≥0) {S : Set ℝ} (hS : MeasurableSet S) :
    Measure.map (X t) (P.restrict {ω | t < scalarInteriorExit X l u T ω}) S =
      Measure.map (fun ω s => X s ω) P {w : RealPath | w t ∈ S ∧ t < pathExit l u T w} := by
  let W : Set RealPath := {w | w t ∈ S ∧ t < pathExit l u T w}
  have hW : MeasurableSet W := ((measurable_pi_apply t) hS).inter
    (measurableSet_lt (α := ℝ≥0) measurable_const (pathExit_measurable l u T))
  rw [Measure.map_apply (hX t) hS,Measure.restrict_apply (hX t hS),
    Measure.map_apply (Measurable.of_eval hX) hW]
  congr 1
  ext ω
  change (X t ω ∈ S ∧ t < scalarInteriorExit X l u T ω) ↔
    (X t ω ∈ S ∧ t < pathExit l u T (fun s => X s ω))
  rw [pathExit_eq l u T _ (hC ω)]
  rfl

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {ℱ : Filtration ℝ≥0 mΩ} {𝒢 : Filtration ℝ≥0 mΩ'}
  {B : ℝ≥0 → Ω → ℝ} {B' : ℝ≥0 → Ω' → ℝ}
  {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hB' : IsBrownianReal B' Q} {hB'a : StronglyAdapted 𝒢 B'}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {hind' : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B' t ω-B' s ω) inferInstance) (𝒢 s) Q}

variable (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hNull' : ∀ N : Set Ω', Q N=0 → MeasurableSet[𝒢 0] N)

include hNull hNull' in
/-- The actual one-wall killed marginal on a compact chart is intrinsic
to its start and coefficients. The proof transports the canonical
fixed-wall Picard path law through the literal clock. -/
theorem compactScalarOneWallKernel_eq_of_brownian_bases
    {σ b : ℝ → ℝ} {isLower : Bool} {l u : ℝ}
    (hlu : l < u) (Lσ Lb : ℝ≥0)
    (hσ : LipschitzOnWith Lσ σ (Icc l u)) (hb : LipschitzOnWith Lb b (Icc l u))
    (F : ∀ x : Icc l u, CompactScalarOneWallSolution P B hB ℱ hBa hind σ b isLower l u (fun _ => x.1))
    (G : ∀ x : Icc l u, CompactScalarOneWallSolution Q B' hB' 𝒢 hB'a hind' σ b isLower l u (fun _ => x.1))
    (x : Icc l u) (t : ℝ≥0) :
    compactScalarOneWallKernel F x t = compactScalarOneWallKernel G x t := by
  let : P.IsComplete := ⟨fun N hN => ℱ.le 0 N (hNull N hN)⟩
  let : Q.IsComplete := ⟨fun N hN => 𝒢.le 0 N (hNull' N hN)⟩
  let T := t+1
  have ht : t < T := lt_add_of_pos_right t zero_lt_one
  let σe := retractCoefficient σ l u hlu.le
  let be := retractCoefficient b l u hlu.le
  obtain ⟨Cσ,hσe,hσeq,hσb⟩ := bounded_lipschitz_drift_extension_Icc σ l u hlu.le Lσ hσ
  obtain ⟨Cb,hbe,hbeq,hbb⟩ := bounded_lipschitz_drift_extension_Icc b l u hlu.le Lb hb
  let X (y : Icc l u) : FixedWallPicardPrefix P B hB ℱ hBa hind σe be hσe.continuous l u T
      (fun _ => y.1) :=
    (exists_fixedWallPicardPrefix (hB := hB) (hBa := hBa) (hind := hind)
      (fun N _ hN => hNull N hN) σe be Lσ Lb Cσ Cb hσe hbe hσb hbb l u hlu T
      (fun _ => y.1) stronglyMeasurable_const (fun _ => y.property)).some
  let Y (y : Icc l u) : FixedWallPicardPrefix Q B' hB' 𝒢 hB'a hind' σe be hσe.continuous l u T
      (fun _ => y.1) :=
    (exists_fixedWallPicardPrefix (hB := hB') (hBa := hB'a) (hind := hind')
      (fun N _ hN => hNull' N hN) σe be Lσ Lb Cσ Cb hσe hbe hσb hbb l u hlu T
      (fun _ => y.1) stronglyMeasurable_const (fun _ => y.property)).some
  have hDriver := MatrixBougerol.PicardLawTransportBrownian.brownian_path_identDistrib
    hB.toIsPreBrownianReal hB'.toIsPreBrownianReal
    (fun s => ((hBa s).mono (ℱ.le s)).measurable) (fun s => ((hB'a s).mono (𝒢.le s)).measurable)
  let lift (w : RealPath) := (w,x.1)
  have hlift : Measurable lift := measurable_id.prodMk measurable_const
  have h := (fixedWallPicardPrefix_joint_identDistrib hbe.continuous hlu (X x) (Y x)
    (hDriver.comp hlift)).comp measurable_snd
  let Xc (s : ℝ≥0) := (X x).solution.path (min s T)
  let Yc (s : ℝ≥0) := (Y x).solution.path (min s T)
  have hX (s : ℝ≥0) : Measurable (Xc s) :=
    (((X x).solution.adapted (min s T)).mono (ℱ.le (min s T))).measurable
  have hY (s : ℝ≥0) : Measurable (Yc s) :=
    (((Y x).solution.adapted (min s T)).mono (𝒢.le (min s T))).measurable
  have hXc (ω : Ω) : Continuous (fun s => Xc s ω) :=
    ((X x).continuous_path ω).comp (continuous_id.min continuous_const)
  have hYc (ω : Ω') : Continuous (fun s => Yc s ω) :=
    ((Y x).continuous_path ω).comp (continuous_id.min continuous_const)
  let gl := oneWallGuardLower isLower l
  let gu := oneWallGuardUpper isLower u
  rw [compactScalarOneWallKernel_eq_guarded_capped F X hlu.le Lσ Lb hσ hb hσeq hbeq x t ht,
    compactScalarOneWallKernel_eq_guarded_capped G Y hlu.le Lσ Lb hσ hb hσeq hbeq x t ht]
  apply Measure.ext
  intro S hS
  change Measure.map (Xc t) (P.restrict {ω | t < scalarInteriorExit Xc gl gu T ω}) S =
    Measure.map (Yc t) (Q.restrict {ω | t < scalarInteriorExit Yc gl gu T ω}) S
  rw [compactKilled_apply_eq_raw P Xc hX hXc gl gu T t hS,
    compactKilled_apply_eq_raw Q Yc hY hYc gl gu T t hS]
  exact congrArg (fun μ : Measure RealPath => μ _) h.map_eq

variable {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall : ℝ}
  {E G : ScalarOneWallExhaustion I isLower wall}
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I)
  {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
  (hnoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)

include hNull hNull' R D hb hρ hnoise in
private theorem oneWallLifetimeChartLaw_eq_of_brownian_bases
    (F : OneWallLifetimeCharts a b E hB ℱ hBa hind)
    (F' : OneWallLifetimeCharts a b E hB' 𝒢 hB'a hind')
    (n : ℕ) (p : ℝ × ℝ≥0) :
    oneWallLifetimeChartLaw F n p = oneWallLifetimeChartLaw F' n p := by
  by_cases hx : p.1 ∈ Icc (E.lower n) (E.upper n)
  · by_cases ht : p.2 < scalarInteriorHorizon n
    · rw [oneWallLifetimeChartLaw_eq_of_mem F n p hx ht,oneWallLifetimeChartLaw_eq_of_mem F' n p hx ht]
      have hn : ScalarRegularEndpointLimits a b I (if isLower then E.lower n else E.upper n) :=
        (E.physical_wall n).symm ▸ D
      have hd : Icc (E.lower n) (E.upper n) \ {if isLower then E.lower n else E.upper n} ⊆ I :=
        (E.physical_wall n).symm ▸ E.chart_subset n
      obtain ⟨Lσ,hσ⟩ := hn.exists_lipschitzOn_sqrt_two_compact R isLower (E.lower_lt_upper n) hd
      have hb' := (hn.compact_coefficients R isLower (E.lower_lt_upper n) hd L hb hρ hnoise).1
      exact compactScalarOneWallKernel_eq_of_brownian_bases hNull hNull' (E.lower_lt_upper n)
        Lσ L hσ hb' (F n) (F' n) ⟨p.1,hx⟩ p.2
    · have h (X : ℕ → Ω → ℝ≥0) (hX : ∀ ω, X n ω ≤ scalarInteriorHorizon n) :
          {ω | p.2 < X n ω} = ∅ := by
        ext ω
        exact iff_false_intro (fun hω => ht (hω.trans_le (hX ω)))
      have h' : {ω | p.2 < oneWallLifetimeChartClock F' n p.1 ω} = ∅ := by
        ext ω
        exact iff_false_intro (fun hω => ht
          (hω.trans_le (oneWallLifetimeChartClock_le_horizon F' n p.1 ω)))
      rw [oneWallLifetimeChartLaw,oneWallLifetimeChartLaw,
        h (fun n => oneWallLifetimeChartClock F n p.1) (oneWallLifetimeChartClock_le_horizon F n p.1), h']
      simp only [Measure.restrict_empty,Measure.map_zero]
  · have h : {ω | p.2 < oneWallLifetimeChartClock F n p.1 ω} = ∅ := by
      ext ω
      simp only [oneWallLifetimeChartClock,dite_eq_right hx,mem_ofPred_eq,not_lt_zero,mem_empty_iff_false]
    have h' : {ω | p.2 < oneWallLifetimeChartClock F' n p.1 ω} = ∅ := by
      ext ω
      simp only [oneWallLifetimeChartClock,dite_eq_right hx,mem_ofPred_eq,not_lt_zero,mem_empty_iff_false]
    rw [oneWallLifetimeChartLaw,oneWallLifetimeChartLaw,h,h']
    simp only [Measure.restrict_empty,Measure.map_zero]

namespace OneWallLifetimeKernelFamily

include hNull hNull' R D hb hρ hnoise in
/-- The actual maximal killed one-wall law is the same on any two
complete Brownian bases and for any artificial exhaustions, under
the original regular-endpoint hypotheses. -/
theorem law_eq_of_brownian_bases
    (F : OneWallLifetimeKernelFamily a b E hB ℱ hBa hind)
    (F' : OneWallLifetimeKernelFamily a b G hB' 𝒢 hB'a hind')
    (x : ↑(insert wall I : Set ℝ)) (t : ℝ≥0) :
    F.law x t = F'.law x t := by
  obtain ⟨C⟩ := exists_oneWallLifetimeCharts_of_bcPlus (E := E)
    (hB := hB') (hBa := hB'a) (hind := hind') hNull' R D L hb hρ hnoise
  let H : OneWallLifetimeKernelFamily a b E hB' 𝒢 hB'a hind' :=
    ⟨C,F'.startingExhaustion,F'.actual⟩
  change F.law x t = H.law x t
  apply Measure.ext
  intro S hS
  rw [F.law_apply_eq_iSup_chart R D L hb hρ hnoise x t hS,
    H.law_apply_eq_iSup_chart R D L hb hρ hnoise x t hS]
  apply iSup_congr
  intro n
  rw [oneWallLifetimeChartLaw_eq_of_brownian_bases hNull hNull' R D L hb hρ hnoise F.charts H.charts n]

end OneWallLifetimeKernelFamily

end InterlacingDiffusions.Stochastic.ScalarStartLaw
