module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelUniqueness
public import MatrixBougerol.ItoFiltrationIndependence
public import MatrixBougerol.RelativeNullAugmentation

/-! A deterministic-start scalar solution depends measurably on the driver's
whole path up to ambient-measurable null events. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open LaguerreGeneral.Internal
open MatrixBougerol.RelativeNullAugmentation
open MatrixBougerol.ItoFiltrationIndependence
open InterlacingDiffusions.Stochastic.ScalarWeakLaw

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {σ : ℝ → ℝ} {L C : ℝ≥0} (hσ : LipschitzWith L σ)
  (hσb : ∀ z, ‖σ z‖ ≤ (C : ℝ)) {x : ℝ}

include hσb

/-- The full trajectory of an actual deterministic-start solution is measurable
in the relative completion of the raw whole-Brownian-path sigma algebra. The
supplied solution's filtration need not contain the ambient null events. -/
theorem global_scalar_path_measurable_brownian_completion
    (X : GlobalScalarSolution P B hB ℱ hBa hind σ hσ.continuous x) :
    Measurable[relativeCompletion P
      (MeasurableSpace.comap (fun ω t => B t ω) inferInstance)] (fun ω t => X.path t ω) := by
  let hBm : ∀ t, StronglyMeasurable (B t) := fun t => (hBa t).mono (ℱ.le t)
  let 𝒩 := Filtration.natural B hBm
  have h𝒩ℱ (t : ℝ≥0) : 𝒩 t ≤ ℱ t :=
    iSup₂_le fun s hst => (hBa s).measurable.comap_le.trans (ℱ.mono hst)
  let 𝒢 := relativeFiltration P 𝒩
  have hBa𝒢 : StronglyAdapted 𝒢 B :=
    stronglyAdapted_mono P 𝒩 B (Filtration.stronglyAdapted_natural hBm)
  have hind𝒢 (s t : ℝ≥0) (hst : s ≤ t) :
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (𝒢 s) P :=
    indep_relativeFiltration P 𝒩 _ _ (indep_of_indep_of_le_right (hind s t hst) (h𝒩ℱ s))
  have hnull𝒢 (N : Set Ω) (hN : MeasurableSet N) (hPN : P N = 0) : MeasurableSet[𝒢 0] N :=
    measurableSet_null P (𝒩 0) hN hPN
  obtain ⟨Z⟩ := exists_global_scalar_bounded hB 𝒢 hBa𝒢 hind𝒢 hnull𝒢 σ L C hσ hσb x
  let ℱ' := relativeFiltration P ℱ
  have hBa' : StronglyAdapted ℱ' B := stronglyAdapted_mono P ℱ B hBa
  have hind' (s t : ℝ≥0) (hst : s ≤ t) :
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ' s) P :=
    indep_relativeFiltration P ℱ _ _ (hind s t hst)
  have hXa' : StronglyAdapted ℱ' X.path := stronglyAdapted_mono P ℱ X.path X.adapted
  have hZa' : StronglyAdapted ℱ' Z.path :=
    fun t => (Z.adapted t).mono (relativeCompletion_mono P (h𝒩ℱ t))
  have hXito := continuousLocalIto_filtration_independent hB ℱ ℱ' hBa hBa' hind hind'
    (fun s ω => σ (X.path s ω))
    (fun s => hσ.continuous.comp_stronglyMeasurable (X.adapted s))
    (fun s => hσ.continuous.comp_stronglyMeasurable (hXa' s))
    (Eventually.of_forall fun ω => hσ.continuous.comp (X.continuous_path ω))
  have hZito := continuousLocalIto_filtration_independent hB 𝒢 ℱ' hBa𝒢 hBa' hind𝒢 hind'
    (fun s ω => σ (Z.path s ω))
    (fun s => hσ.continuous.comp_stronglyMeasurable (Z.adapted s))
    (fun s => hσ.continuous.comp_stronglyMeasurable (hZa' s))
    (Eventually.of_forall fun ω => hσ.continuous.comp (Z.continuous_path ω))
  have hXZ := canonical_scalar_pathwise_unique hB ℱ' hBa' hind' hσ (fun _ => x) X.path Z.path
    hXa' hZa' (Eventually.of_forall X.continuous_path) (Eventually.of_forall Z.continuous_path)
    (fun t => by
      filter_upwards [X.equation, hXito] with ω hω hito
      exact (hω t).trans (congrArg (x + ·) (hito t)))
    (fun t => by
      filter_upwards [Z.equation, hZito] with ω hω hito
      exact (hω t).trans (congrArg (x + ·) (hito t)))
  let mB := MeasurableSpace.comap (fun ω t => B t ω) inferInstance
  have h𝒩B (t : ℝ≥0) : 𝒩 t ≤ mB :=
    iSup₂_le fun s _ => MeasurableSpace.comap_le_comap_pi (g := B) s
  have hZm : Measurable[relativeCompletion P mB] (fun ω t => Z.path t ω) := by
    let : MeasurableSpace Ω := relativeCompletion P mB
    exact Measurable.of_eval fun t =>
      (Z.adapted t).measurable.mono (relativeCompletion_mono P (h𝒩B t)) le_rfl
  have hXm : Measurable[mΩ] (fun ω t => X.path t ω) := by
    let : MeasurableSpace Ω := mΩ
    exact Measurable.of_eval fun t => ((X.adapted t).mono (ℱ.le t)).measurable
  have hXZpath : (fun ω t => X.path t ω) =ᵐ[P] (fun ω t => Z.path t ω) :=
    hXZ.mono fun ω hω => funext hω
  intro A hA
  obtain ⟨_, E, hE, hZE⟩ := hZm hA
  exact ⟨hXm hA, E, hE, (hXZpath.preimage A).trans hZE⟩

/-- The joint full path of the solution and its Brownian driver is independent
of every sigma algebra independent of the whole Brownian driver. -/
theorem global_scalar_joint_path_indep
    (X : GlobalScalarSolution P B hB ℱ hBa hind σ hσ.continuous x) {m : MeasurableSpace Ω}
    (hI : Indep (MeasurableSpace.comap (fun ω t => B t ω) inferInstance) m P) :
    Indep (MeasurableSpace.comap (fun ω => ((fun t => X.path t ω), (fun t => B t ω)))
      inferInstance) m P := by
  have hX := global_scalar_path_measurable_brownian_completion hσ hσb X
  let mB := MeasurableSpace.comap (fun ω t => B t ω) inferInstance
  have hBm : Measurable[mΩ] (fun ω t => B t ω) := by
    let : MeasurableSpace Ω := mΩ
    exact Measurable.of_eval fun t => ((hBa t).mono (ℱ.le t)).measurable
  have hB' : Measurable[relativeCompletion P mB] (fun ω t => B t ω) :=
    Measurable.of_comap_le (le_relativeCompletion P mB hBm.comap_le)
  exact indep_of_indep_of_le_left (indep_relativeCompletion_left P hI) (hX.prodMk hB').comap_le

/-- In particular, an actual deterministic-start scalar solution path is
independent of any supplied past independent of the driving path. -/
theorem global_scalar_path_indep
    (X : GlobalScalarSolution P B hB ℱ hBa hind σ hσ.continuous x) {m : MeasurableSpace Ω}
    (hI : Indep (MeasurableSpace.comap (fun ω t => B t ω) inferInstance) m P) :
    Indep (MeasurableSpace.comap (fun ω t => X.path t ω) inferInstance) m P :=
  indep_of_indep_of_le_left (indep_relativeCompletion_left P hI)
    (global_scalar_path_measurable_brownian_completion hσ hσb X).comap_le

end InterlacingDiffusions.Stochastic.ScalarStartLaw
