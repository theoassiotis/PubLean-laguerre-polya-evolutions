module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftFixedWallMixture
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftReflectedPrefix
public import InterlacingDiffusions.Stochastic.YamadaWatanabePrefixRestriction

/-! Actual conditional restart on a fixed compact reflecting interval. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Reflection

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {l u : ℝ} {T U : ℝ≥0}

/-- The literal stopped future of a genuine fixed-wall prefix has its
deterministic-start mixture on each event in the stopped sigma algebra,
through any deterministic elapsed horizon covered by the source prefix. -/
theorem fixedWallPrefix_stoppedFuture_pathLaw_eq_bind
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (Lσ Lb Cσ Cb : ℝ≥0) (hσ : LipschitzWith Lσ σ) (hb : LipschitzWith Lb b)
    (hσb : ∀ z, ‖σ z‖ ≤ (Cσ : ℝ)) (hbb : ∀ z, ‖b z‖ ≤ (Cb : ℝ))
    (hlu : l < u)
    (X : FixedWallPrefixEquation P B hB ℱ hBa hind σ b l u U)
    (Z : ∀ x : Icc l u, FixedWallPicardPrefix P B hB ℱ hBa hind σ b hσ.continuous l u T
      (fun _ => x.1))
    {r : Ω → ℝ≥0} (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)))
    (hHorizon : ∀ᵐ ω ∂P, r ω+T ≤ U)
    {A : Set Ω} (hA : MeasurableSet[hr.measurableSpace] A) :
    Measure.map (fun ω t => X.path (r ω+min t T) ω) (P.restrict A) =
      (Measure.map (fun ω => projIcc l u hlu.le (X.path (r ω) ω)) (P.restrict A)).bind
        (fun x => Measure.map (fun ω t => (Z x).solution.path (min t T) ω) P) := by
  let : P.IsComplete := ⟨fun N hN => ℱ.le 0 N (hNull N hN)⟩
  let ℱr := stoppedShiftFiltration ℱ r hr
  let Br := fun t ω => brownianFuture B r ω t
  let hBr := brownianFuture_isBrownianReal_of_stoppingTime hB hBa hind hr
  let hBra := brownianFuture_stronglyAdapted_stoppedShiftFiltration hBa hB.cont hNull hr
  have hindr : ∀ s t : ℝ≥0, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => Br t ω-Br s ω) inferInstance) (ℱr s) P :=
    fun _ _ hst => brownianFuture_increment_indep_stoppedShiftFiltration hB hBa hind hr hst
  have hnullr (N : Set Ω) (_ : MeasurableSet N) (hN : P N=0) : MeasurableSet[ℱr 0] N :=
    le_stoppedShiftFiltration hr 0 N (hNull N hN)
  let Zr (x : Icc l u) : FixedWallPicardPrefix P Br hBr ℱr hBra hindr σ b hσ.continuous l u T
      (fun _ => x.1) :=
    (exists_fixedWallPicardPrefix (hB := hBr) (hBa := hBra) (hind := hindr)
      hnullr σ b Lσ Lb Cσ Cb hσ hb hσb hbb l u hlu T (fun _ => x.1)
      stronglyMeasurable_const (fun _ => x.property)).some
  have hInd : Indep (MeasurableSpace.comap (fun ω t => Br t ω) inferInstance) (ℱr 0) P := by
    rw [show ℱr 0 = hr.measurableSpace from stoppedShiftFiltration_zero hr]
    exact brownianFuture_indep_of_stoppingTime hB hBa hind hr
  have hAr : MeasurableSet[ℱr 0] A := (stoppedShiftFiltration_zero hr).symm ▸ hA
  have hCut : ∀ᵐ ω ∂P, r ω ≤ U := hHorizon.mono fun ω h => le_self_add.trans h
  let Xr := X.stoppingShift hNull hr hCut
  have hCap : ∀ᵐ ω ∂P, T ≤ U-r ω := hHorizon.mono fun ω h =>
    (le_tsub_iff_left (le_self_add.trans h)).mpr (by simpa only [add_comm] using h)
  let Y : FixedWallPrefixEquation P Br hBr ℱr hBra hindr σ b l u T :=
    Xr.restrictPrefix (fun _ => T) hCap (fun _ => ContinuousMap.const _ l)
      (fun _ => ContinuousMap.const _ u) (Eventually.of_forall fun _ _ _ => rfl)
      (Eventually.of_forall fun _ _ _ => rfl)
  have hLaw := fixedWallPrefix_pathLaw_eq_bind hlu.le hσ.lipschitzOnWith hb.lipschitzOnWith
    (fun z _ => hσb z) Zr hlu hb.continuous Y hInd hAr
  have hAnchor (x : Icc l u) : Measure.map (fun ω t => (Zr x).solution.path (min t T) ω) P =
      Measure.map (fun ω t => (Z x).solution.path (min t T) ω) P := by
    have hDriver := brownianFuture_identDistrib_of_stoppingTime hB hBa hind hr
    let f := fun w : ℝ≥0 → ℝ => (w,x.1)
    have hf : Measurable f := measurable_id.prodMk measurable_const
    exact ((fixedWallPicardPrefix_joint_identDistrib hb.continuous hlu
      (Zr x) (Z x) (hDriver.comp hf)).comp measurable_snd).map_eq
  have hStart : Y.path 0 = fun ω => X.path (r ω) ω := by
    funext ω
    change X.path (r ω+0) ω = X.path (r ω) ω
    rw [add_zero]
  rw [hStart] at hLaw
  simp only [hAnchor] at hLaw
  exact hLaw

end InterlacingDiffusions.Stochastic.ScalarStartLaw
