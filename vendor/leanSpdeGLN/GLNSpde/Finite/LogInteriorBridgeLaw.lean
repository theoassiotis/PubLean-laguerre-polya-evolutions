module

public import GLNSpde.Finite.LogInteriorBridgeErasure

/-! Product bridge laws and Bayes conditioning with the full exterior for
arbitrary deterministic windows. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace GLNSpde
open Draft

/-- The actual recentered Brownian future as a continuous path. -/
def interiorBrownianShiftPath {Ω : Type} (a : Time) (B : Ω → Path ℝ) (ω : Ω) : Path ℝ :=
  ⟨fun u => B ω (a + u) - B ω a,
    ((B ω).continuous.comp (continuous_const.add continuous_id)).sub continuous_const⟩

theorem measurable_interiorBrownianShiftPath {Ω : Type} [MeasurableSpace Ω]
    (a : Time) {B : Ω → Path ℝ} (hB : Measurable B) :
    Measurable (interiorBrownianShiftPath a B) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  exact ((ContinuousMap.measurable_eval (a + u)).comp hB).sub
    ((ContinuousMap.measurable_eval a).comp hB)

/-- The arbitrary-window residual is exactly the ordinary duration bridge
of the recentered Brownian motion. -/
theorem interiorBridgeResidual_eq_shift {Ω : Type} {a b : Time} (hab : a ≤ b)
    (B : Ω → Path ℝ) (u : Time) (ω : Ω) :
    interiorBridgeResidual a b B u ω =
      brownianBridgeResidual (b - a) (interiorBrownianShiftPath a B) u ω := by
  have ht : interiorBridgeTime a b u = a + min u (b - a) := by
    rw [interiorBridgeTime, add_min, add_tsub_cancel_of_le hab]
  have hf : interiorBridgeFraction a b u = ((min u (b - a) : Time) : ℝ) / (b - a : Time) := by
    rw [interiorBridgeFraction, ht, NNReal.coe_add, NNReal.coe_sub hab]
    congr 1
    ring
  rw [interiorBridgeResidual, ht, hf]
  change _ = (B ω (a + min u (b - a)) - B ω a) -
    ((min u (b - a) : Time) : ℝ) / (b - a : Time) * (B ω (a + (b - a)) - B ω a)
  rw [add_tsub_cancel_of_le hab]

theorem continuousPath_measure_eq_of_raw {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') {U : Ω → Path ℝ} {V : Ω' → Path ℝ}
    (hU : Measurable U) (hV : Measurable V)
    (hraw : P.map (fun ω t => U ω t) = Q.map (fun ω t => V ω t)) :
    P.map U = Q.map V := by
  have hspace : (inferInstance : MeasurableSpace (Path ℝ)) =
      MeasurableSpace.comap (fun p : Path ℝ => fun t => p t) MeasurableSpace.pi := by
    calc
      _ = ⨆ t : Time, (borel ℝ).comap (fun p : Path ℝ => p t) :=
        ContinuousMap.measurableSpace_eq_iSup_comap_eval
      _ = _ := by
        change _ = MeasurableSpace.comap (fun p : Path ℝ => fun t => p t)
          (⨆ t : Time, (borel ℝ).comap (fun f : Time → ℝ => f t))
        simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, Function.comp_def]
  apply Measure.ext
  intro A hA
  have hA' : @MeasurableSet (Path ℝ)
      (MeasurableSpace.comap (fun p : Path ℝ => fun t => p t) MeasurableSpace.pi) A :=
    hspace ▸ hA
  obtain ⟨C, hC, rfl⟩ := hA'
  rw [Measure.map_apply hU ((Measurable.of_eval (fun t => ContinuousMap.measurable_eval t)) hC),
    Measure.map_apply hV ((Measurable.of_eval (fun t => ContinuousMap.measurable_eval t)) hC)]
  change P ((fun ω t => U ω t) ⁻¹' C) = Q ((fun ω t => V ω t) ⁻¹' C)
  have hUm : Measurable (fun ω t => U ω t) :=
    Measurable.of_eval (fun t => (ContinuousMap.measurable_eval t).comp hU)
  have hVm : Measurable (fun ω t => V ω t) :=
    Measurable.of_eval (fun t => (ContinuousMap.measurable_eval t).comp hV)
  rw [← Measure.map_apply hUm hC, hraw, Measure.map_apply hVm hC]

/-- Recentered Brownian paths have the same compact-open law as the
original Brownian path. -/
theorem interiorBrownianShiftPath_map {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Ω → Path ℝ}
    (hB : IsBrownianReal (fun t ω => B ω t) P) (hBm : Measurable B) (a : Time) :
    P.map (interiorBrownianShiftPath a B) = P.map B := by
  apply continuousPath_measure_eq_of_raw P P (measurable_interiorBrownianShiftPath a hBm) hBm
  exact (InterlacingDiffusions.Stochastic.brownianFuture_identDistrib_const hB
    (fun t => (ContinuousMap.measurable_eval t).comp hBm) a).map_eq

/-- The arbitrary-window residual has exactly the centered Brownian bridge
law for duration b-a, on the original Brownian reference basis. -/
theorem interiorBridgeResidualPath_map {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Ω → Path ℝ}
    (hB : IsBrownianReal (fun t ω => B ω t) P) (hBm : Measurable B)
    {a b : Time} (hab : a ≤ b) :
    P.map (interiorBridgeResidualPath a b B) =
      P.map (brownianBridgeResidualPath (b - a) B) := by
  let R := brownianBridgeResidualPath (b - a) (id : Path ℝ → Path ℝ)
  have hR : Measurable R := measurable_brownianBridgeResidualPath (b - a) measurable_id
  have hmap : interiorBridgeResidualPath a b B = R ∘ interiorBrownianShiftPath a B := by
    funext ω
    ext u
    exact interiorBridgeResidual_eq_shift hab B u ω
  rw [hmap, ← Measure.map_map hR (measurable_interiorBrownianShiftPath a hBm),
    interiorBrownianShiftPath_map hB hBm, Measure.map_map hR hBm]
  rfl

theorem interiorBridgeResidual_covariance {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Ω → Path ℝ}
    (hB : IsBrownianReal (fun t ω => B ω t) P) {a b : Time} (hab : a < b)
    (u v : Time) (hu : u ≤ b - a) (hv : v ≤ b - a) :
    cov[interiorBridgeResidual a b B u, interiorBridgeResidual a b B v; P] =
      (min u v : Time) - (u : ℝ) * (v : ℝ) / (b - a : Time) := by
  have hbu : interiorBridgeResidual a b B u =
      brownianBridgeResidual (b - a) (interiorBrownianShiftPath a B) u :=
    funext (interiorBridgeResidual_eq_shift hab.le B u)
  have hbv : interiorBridgeResidual a b B v =
      brownianBridgeResidual (b - a) (interiorBrownianShiftPath a B) v :=
    funext (interiorBridgeResidual_eq_shift hab.le B v)
  rw [hbu, hbv]
  exact brownianBridgeResidual_covariance (hB.shift a) (tsub_pos_iff_lt.mpr hab).ne' u v hu hv

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] {B : ι → Ω → Path ℝ}

omit [DecidableEq ι] [IsProbabilityMeasure P] in
/-- The reference selected bridge family is a product of its scalar
duration-bridge laws. -/
theorem interiorBridgeResidualPath_product (hpaths : iIndepFun B P)
    (hBm : ∀ i, Measurable (B i)) (S : Set ι) (a b : Time) :
    letI : Fintype S := Fintype.ofFinite S
    P.map (fun ω (i : S) => interiorBridgeResidualPath a b (B i.val) ω) =
      Measure.pi (fun i : S => P.map (interiorBridgeResidualPath a b (B i.val))) := by
  classical
  let : Fintype S := Fintype.ofFinite S
  have hsel := hpaths.precomp (g := (Subtype.val : S → ι)) Subtype.val_injective
  have hcomp := hsel.comp
    (fun _ => interiorBridgeResidualPath a b (id : Path ℝ → Path ℝ))
    (fun _ => measurable_interiorBridgeResidualPath a b measurable_id)
  exact hcomp.map_fun_eq_pi_map (fun (i : S) =>
    (measurable_interiorBridgeResidualPath a b (hBm i.val)).aemeasurable)

/-- The centered block is independent of the continuous erased row, which
encodes exactly the full exterior sigma algebra. -/
theorem interiorBridgeResidualPath_indep_erased
    (hB : ∀ i, IsBrownianReal (fun t ω => B i ω t) P)
    (hpaths : iIndepFun B P) (S : Set ι) {a b : Time} (hab : a < b) :
    IndepFun (fun ω (i : S) => interiorBridgeResidualPath a b (B i.val) ω)
      (fun ω => interiorBridgeErasedRow S a b (fun i => B i ω)) P := by
  change Indep _ _ P
  rw [interiorBridgeErasedRow_comap_eq_exterior S hab]
  exact interiorBridgeResidualPath_indep_exterior hB hpaths S hab

/-- Bayes conditioning for an arbitrary exterior-dependent avoidance event.
Only the actual independent Brownian input is assumed, so the bridge law
after reweighting has the required normalized restricted product form. -/
theorem interiorBridge_survival_condDistrib
    (hB : ∀ i, IsBrownianReal (fun t ω => B i ω t) P)
    (hpaths : iIndepFun B P) (hBm : ∀ i, Measurable (B i))
    (S : Set ι) {a b : Time} (hab : a < b)
    (A : Set ((ι → Path ℝ) × (S → Path ℝ))) (hA : MeasurableSet A)
    (w : (ι → Path ℝ) → ℝ≥0∞) (hw : Measurable w)
    [IsFiniteMeasure (endpointWeightedSurvivalMeasure P
      (fun ω => interiorBridgeErasedRow S a b (fun i => B i ω))
      (fun ω (i : S) => interiorBridgeResidualPath a b (B i.val) ω) A w)] :
    let X := fun ω => interiorBridgeErasedRow S a b (fun i => B i ω)
    let Y := fun ω (i : S) => interiorBridgeResidualPath a b (B i.val) ω
    let Q := endpointWeightedSurvivalMeasure P X Y A w
    let μ := P.map Y
    condDistrib Y X Q =ᵐ[Q.map X]
      (fun x => (μ {r | (x, r) ∈ A})⁻¹ • μ.restrict {r | (x, r) ∈ A}) := by
  have hX : Measurable (fun ω => interiorBridgeErasedRow S a b (fun i => B i ω)) := by
    simpa only [Function.comp_def] using
      (measurable_interiorBridgeErasedRow S a b).comp (Measurable.of_eval hBm)
  have hY : Measurable (fun ω (i : S) => interiorBridgeResidualPath a b (B i.val) ω) :=
    Measurable.of_eval fun i => measurable_interiorBridgeResidualPath a b (hBm i.val)
  exact endpointWeightedSurvival_condDistrib hX hY
    (interiorBridgeResidualPath_indep_erased hB hpaths S hab).symm A hA w hw

end GLNSpde
