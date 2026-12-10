module

public import GLNSpde.Finite.ClosedLogStrong
public import GLNSpde.Finite.Proposition217
public import GLNSpde.Finite.ZeroTailExtensionBrownian

/-! The literal finite GL particle and polynomial equations from positive
initial rows, also at initial ties. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open InterlacingDiffusions.Stochastic
open scoped NNReal

namespace GLNSpde
open Draft
variable {n : ℕ}

theorem isBrownianFamily_trace {Ω : Type} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration Time m}
    {B : Fin n → Ω → Path ℝ} (hB : isBrownianFamily P F B)
    (G : Set Ω) (hG : MeasurableSet G) (hfull : ∀ᵐ ω ∂P, ω ∈ G) :
    isBrownianFamily (P.comap (Subtype.val : G → Ω)) (traceFiltration F G)
      (fun i ω => B i ω.val) := by
  have hMP := fullMeasureTrace_inclusion P G hG hfull
  haveI := fullMeasureTrace_probability G hG hfull
  refine ⟨fun i => (hB.1 i).comp measurable_subtype_coe,
    iIndepFun_pullback Subtype.val hMP B hB.1 hB.2.1, ?_, ?_, ?_⟩
  · intro i
    exact ⟨traceProcess_isPreBrownian (hB.2.2.1 i).toIsPreBrownianReal G hG hfull,
      ae_of_all _ fun ω => (B i ω.val).continuous⟩
  · intro i t
    exact (hB.2.2.2.1 i t).comp (comap_measurable Subtype.val)
  · intro s
    have hle : (⨆ (i : Fin n) (u : Time), MeasurableSpace.comap
        (fun ω => B i ω (s + u) - B i ω s) (borel ℝ)) ≤ m := by
      exact iSup_le fun i => iSup_le fun u =>
        (((ContinuousMap.measurable_eval (s + u)).comp (hB.1 i)).sub
          ((ContinuousMap.measurable_eval s).comp (hB.1 i))).comap_le
    have hp := independence_pullback Subtype.val hMP _ _ hle (F.le s) (hB.2.2.2.2 s)
    simpa only [traceFiltration_apply, MeasurableSpace.comap_iSup,
      MeasurableSpace.comap_comp, Function.comp_def] using hp

section BrownianRealization

variable {Ω : Type} {m : MeasurableSpace Ω} {P : Measure Ω}
  {F : Filtration Time m} {B : Fin n → Ω → Path ℝ}

/-- The actual positive-row path readout on the supplied log-ordered
Brownian basis. Its point evaluations are attained by the causal process
on the full noise set. -/
def positiveFiniteBrownianPath (θ : ℝ) (x : PositiveFiniteRow n)
    (B : Fin n → Ω → Path ℝ) (ω : Ω) : Path (WPlus n) :=
  forgetPositiveFinitePath (closedPositiveStatePath (closedLogStateSolution θ
    ((closedPositiveLogHomeomorph n).symm x) (jointBrownianLogPath B ω)))

theorem measurable_positiveFiniteBrownianPath (hB : ∀ i, Measurable (B i)) (θ : ℝ)
    (x : PositiveFiniteRow n) : Measurable (positiveFiniteBrownianPath θ x B) :=
  (ContinuousMap.continuous_postcomp _).measurable.comp
    ((ContinuousMap.continuous_postcomp _).measurable.comp
      ((closedLogStateSolution_measurable θ _).comp (measurable_jointBrownianLogPath hB)))

@[simp] theorem positiveFiniteBrownianPath_initial (θ : ℝ) (x : PositiveFiniteRow n)
    (B : Fin n → Ω → Path ℝ) (ω : Ω) : positiveFiniteBrownianPath θ x B ω 0 = x.val := by
  change ((closedPositiveLogHomeomorph n) (closedLogStateSolution θ
    ((closedPositiveLogHomeomorph n).symm x) (jointBrownianLogPath B ω) 0)).val = _
  rw [closedLogStateSolution_initial, Homeomorph.apply_symm_apply]

variable [IsProbabilityMeasure P]

theorem positiveFiniteBrownianPath_law (hB : isBrownianFamily P F B) (θ : ℝ)
    (x : PositiveFiniteRow n) :
    P.map (positiveFiniteBrownianPath θ x B) = (positiveFiniteEntryPathLaw θ x : Measure (Path (WPlus n))) := by
  let a := (closedPositiveLogHomeomorph n).symm x
  have hP : Measurable (closedPositiveStatePath (n := n)) := (ContinuousMap.continuous_postcomp _).measurable
  have hForget : Measurable (forgetPositiveFinitePath (n := n)) := (ContinuousMap.continuous_postcomp _).measurable
  have hZ := closedLogStateSolution_measurable θ a
  have hW := measurable_jointBrownianLogPath hB.1
  change P.map (forgetPositiveFinitePath ∘ closedPositiveStatePath ∘ closedLogStateSolution θ a ∘
    jointBrownianLogPath B) = _
  rw [← Measure.map_map hForget (hP.comp (hZ.comp hW)), ← Measure.map_map hP (hZ.comp hW),
    ← Measure.map_map hZ hW, jointBrownianLogPath_map hB]
  exact positiveFiniteStatePathLaw_forget θ x

/-- On the trace of noises realizing all strict approximants, the positive
entry law solves the exact physical equation on the prescribed basis.
The physical noises are the reversal of the log order. -/
theorem positiveFiniteBrownianPath_equation (hB : isBrownianFamily P F B) (θ : ℝ)
    (x : PositiveFiniteRow n)
    (hgood : let a := (closedPositiveLogHomeomorph n).symm x
      ∀ ω, jointBrownianLogPath B ω ∈ closedLogNoiseSet θ a.val a.property) :
    (∀ t, Measurable[F t] (fun ω => positiveFiniteBrownianPath θ x B ω t)) ∧
    (∀ᵐ ω ∂P, ∀ (i : Fin n) (t : ℝ),
      IntervalIntegrable (fun r : ℝ => glFiniteDrift θ (positiveFiniteBrownianPath θ x B ω r.toNNReal).val i)
        volume 0 t) ∧
    ∀ i t, TendstoInMeasure P
      (fun k => itoSum (fun u ω => (positiveFiniteBrownianPath θ x B ω u).val i) (fun u ω => B i.rev ω u) t k)
      atTop (fun ω => (positiveFiniteBrownianPath θ x B ω t).val i -
        (positiveFiniteBrownianPath θ x B ω 0).val i -
        timeIntegral (fun u => glFiniteDrift θ (positiveFiniteBrownianPath θ x B ω u).val i) t) := by
  let a := (closedPositiveLogHomeomorph n).symm x
  let Z (ω : Ω) := closedLogStateSolution θ a (jointBrownianLogPath B ω)
  let U (ω : Ω) := forgetClosedLogPath (Z ω)
  let Y := positiveFiniteBrownianPath θ x B
  have he (ω : Ω) (t : Time) : closedLogStrongEval θ a B t ω = Z ω t :=
    closedLogStrongEval_eq_of_noise θ a ω (hgood ω) t
  have hZa (t : Time) : Measurable[F t] (fun ω => Z ω t) := by
    rw [show (fun ω => Z ω t) = closedLogStrongEval θ a B t from funext fun ω => (he ω t).symm]
    exact (closedLogStrongEval_adapted hB θ a t).measurable
  have hYa (t : Time) : Measurable[F t] (fun ω => Y ω t) :=
    (continuous_subtype_val.comp (closedPositiveLogHomeomorph n).continuous).measurable.comp (hZa t)
  have hUa (t : Time) : Measurable[F t] (fun ω => U ω t) :=
    measurable_subtype_coe.comp (hZa t)
  have hIU : ∀ᵐ ω ∂P, ∀ (i : Fin n) (t : Time),
      IntervalIntegrable (fun r : ℝ => glLogParticleDrift θ (U ω r.toNNReal) i)
        volume 0 (t : ℝ) ∧
      U ω t i - U ω 0 i -
        timeIntegral (fun r => glLogParticleDrift θ (U ω r) i) t = B i ω t - B i ω 0 := by
    filter_upwards [closedLogStrongEval_equation hB θ a] with ω hw
    intro i t
    have h := hw.2.2 i t
    simp_rw [he ω] at h
    change IntervalIntegrable (fun r : ℝ => glLogParticleDrift θ (U ω r.toNNReal) i)
        volume 0 (t : ℝ) ∧ U ω t i - a.val i -
          timeIntegral (fun r => glLogParticleDrift θ (U ω r) i) t = B i ω t - B i ω 0 at h
    have h0 : U ω 0 = a.val := congrArg Subtype.val (closedLogStateSolution_initial θ a _)
    rwa [h0]
  exact ⟨hYa, finiteGLEquation_of_integrableLogRealization P.toProbabilityMeasure F θ U Y B
    (fun _ _ _ => rfl) hUa hB (hIU.mono fun _ h i t => (h i t).1)
    (fun i t => hIU.mono fun _ h => (h i t).2)⟩

end BrownianRealization

/-- The existing positive-entry path law solves (7) even when the starting
row has ties. The logarithmic drift is integrable through the initial time. -/
theorem positiveFiniteEntryPathLaw_solvesSDE (θ : ℝ) (x : PositiveFiniteRow n) :
    solvesSDE (positiveFiniteEntryPathLaw θ x)
      (fun y i => y.val i) (fun y i => y.val i) (fun y i => glFiniteDrift θ y.val i) := by
  let a := (closedPositiveLogHomeomorph n).symm x
  let Ω := ConstructedLogBrownianSpace n
  let P : Measure Ω := constructedLogBrownianMeasure n
  let F := constructedLogBrownianFiltration n
  let B := LogBrownianDrivers n
  have hB : isBrownianFamily P F B := logBrownianFamily n
  haveI : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (constructedLogBrownianMeasure n))
  let G : Set Ω := jointBrownianLogPath B ⁻¹' closedLogNoiseSet θ a.val a.property
  have hG : MeasurableSet G := (closedLogNoiseSet_measurable θ a.val a.property).preimage
    (measurable_jointBrownianLogPath hB.1)
  have hfull : ∀ᵐ ω ∂P, ω ∈ G := jointBrownianLogPath_closedLogNoiseSet_ae hB θ a
  let Q : Measure G := P.comap Subtype.val
  haveI : IsProbabilityMeasure Q := fullMeasureTrace_probability G hG hfull
  let F' := traceFiltration F G
  let B' (i : Fin n) (ω : G) := B i ω.val
  have hB' : isBrownianFamily Q F' B' := isBrownianFamily_trace hB G hG hfull
  let Y := positiveFiniteBrownianPath θ x B'
  obtain ⟨hYa, hI, hDyad⟩ := positiveFiniteBrownianPath_equation hB' θ x
    (fun ω => ω.property)
  refine ⟨G, inferInstance, Q.toProbabilityMeasure, F', Y, fun i => B' i.rev,
    measurable_positiveFiniteBrownianPath hB'.1 θ x, positiveFiniteBrownianPath_law hB' θ x, ?_, ?_,
    isBrownianFamily_reverse hB', hI, hDyad⟩
  · intro t
    rw [← BorelSpace.measurable_eq (α := WPlus n)]
    exact hYa t
  · intro i t
    exact (measurable_pi_apply i).comp (measurable_subtype_coe.comp (hYa t))

/-- Proposition 2.17 instantiated on the tied or untied positive-entry law. -/
theorem positiveFiniteEntryPolynomialLaw_solvesSPDE (θ : ℝ) (x : PositiveFiniteRow n) :
    solvesSPDE Subtype.val (finiteGLPolynomialLaw (positiveFiniteEntryPathLaw θ x)) (glDrift θ) 1 :=
  finiteGLPolynomialLaw_solvesSPDE θ _ (positiveFiniteEntryPathLaw_solvesSDE θ x)

end GLNSpde
