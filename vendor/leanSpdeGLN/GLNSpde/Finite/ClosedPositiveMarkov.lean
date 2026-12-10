module

public import GLNSpde.Finite.ClosedLogMarkov

/-! Transfer of closed-log deterministic-time Markov tests to the actual
positive physical carrier, with ties allowed. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped BigOperators NNReal ENNReal Topology Classical BoundedContinuousFunction
namespace GLNSpde
open Draft
variable {n : ℕ}

/-- The physical positive chamber (with ties) is homeomorphic to the closed
finite real logarithmic chamber. -/
def closedPositiveLogHomeomorph (n : ℕ) : ClosedLogRow n ≃ₜ PositiveFiniteRow n where
  toFun a := ⟨closedExpReverseRow a, fun _ => Real.exp_pos _⟩
  invFun := positiveFiniteRowLog
  left_inv a := by
    apply Subtype.ext
    funext i
    change Real.log (Real.exp (a.val i.rev.rev)) = a.val i
    rw [Fin.rev_rev, Real.log_exp]
  right_inv x := by
    apply Subtype.ext
    exact closedExpReverseRow_positiveFiniteRowLog x
  continuous_toFun := closedExpReverseRow_continuous.subtype_mk _
  continuous_invFun := positiveFiniteRowLog_continuous

def closedPositiveStatePath (p : Path (ClosedLogRow n)) : Path (PositiveFiniteRow n) :=
  (⟨closedPositiveLogHomeomorph n, (closedPositiveLogHomeomorph n).continuous⟩ :
    C(ClosedLogRow n, PositiveFiniteRow n)).comp p

def positiveFiniteStatePathLaw (θ : ℝ) (x : PositiveFiniteRow n) : PathLaw (PositiveFiniteRow n) :=
  (closedLogStatePathLaw θ ((closedPositiveLogHomeomorph n).symm x)).map closedPositiveStatePath

def positiveFiniteAction (θ : ℝ) (u : Time) (f : PositiveFiniteRow n →ᵇ ℝ) (x : PositiveFiniteRow n) : ℝ :=
  ∫ p, f (p u) ∂(positiveFiniteStatePathLaw θ x : Measure (Path (PositiveFiniteRow n)))

theorem positiveFiniteAction_log (θ : ℝ) (u : Time) (f : PositiveFiniteRow n →ᵇ ℝ) (a : ClosedLogRow n) :
    positiveFiniteAction θ u f (closedPositiveLogHomeomorph n a) =
      closedLogAction θ u (f.compContinuous ⟨closedPositiveLogHomeomorph n, (closedPositiveLogHomeomorph n).continuous⟩) a := by
  let e := closedPositiveLogHomeomorph n
  change (∫ p, f (p u) ∂(closedLogStatePathLaw θ (e.symm (e a)) : Measure (Path (ClosedLogRow n))).map closedPositiveStatePath) = _
  rw [Homeomorph.symm_apply_apply]
  have hm : Measurable (closedPositiveStatePath (n := n)) := (ContinuousMap.continuous_postcomp _).measurable
  have hf : Measurable (fun p : Path (PositiveFiniteRow n) => f (p u)) :=
    f.continuous.measurable.comp (ContinuousMap.measurable_eval u)
  rw [integral_map (f := fun p : Path (PositiveFiniteRow n) => f (p u)) hm.aemeasurable hf.aestronglyMeasurable]
  rfl

/-- The exact deterministic-time physical Markov identity on every bounded
continuous observable of the entire past prefix, including tied starts. -/
theorem positiveFiniteStatePathLaw_markov_test (θ : ℝ) (x : PositiveFiniteRow n) (s u : Time)
    (f : PositiveFiniteRow n →ᵇ ℝ) (g : C(Iic s, PositiveFiniteRow n) →ᵇ ℝ) :
    (∫ p, g (pathPrefix s p) * f (p (s+u)) ∂(positiveFiniteStatePathLaw θ x : Measure (Path (PositiveFiniteRow n)))) =
      ∫ p, g (pathPrefix s p) * positiveFiniteAction θ u f (p s)
        ∂(positiveFiniteStatePathLaw θ x : Measure (Path (PositiveFiniteRow n))) := by
  let e := closedPositiveLogHomeomorph n
  let f' := f.compContinuous (⟨e, e.continuous⟩ : C(ClosedLogRow n, PositiveFiniteRow n))
  let J (p : C(Iic s, ClosedLogRow n)) := (⟨e, e.continuous⟩ : C(ClosedLogRow n, PositiveFiniteRow n)).comp p
  let g' := g.compContinuous (⟨J, ContinuousMap.continuous_postcomp _⟩ : C(C(Iic s, ClosedLogRow n), C(Iic s, PositiveFiniteRow n)))
  have h := closedLogStatePathLaw_markov_test θ (e.symm x) s u f' g'
  have hm : Measurable (closedPositiveStatePath (n := n)) := (ContinuousMap.continuous_postcomp _).measurable
  have hL : Measurable (fun p : Path (PositiveFiniteRow n) => g (pathPrefix s p) * f (p (s+u))) :=
    (g.continuous.measurable.comp (continuous_pathPrefix s).measurable).mul
      (f.continuous.measurable.comp (ContinuousMap.measurable_eval _))
  have hAction : Continuous (positiveFiniteAction θ u f) := by
    have he (y : PositiveFiniteRow n) : positiveFiniteAction θ u f y = closedLogAction θ u f' (e.symm y) := by
      have h := positiveFiniteAction_log θ u f (e.symm y)
      simpa only [e, f', Homeomorph.apply_symm_apply] using h
    exact (continuous_closedLogAction θ u f').comp e.symm.continuous |>.congr (fun y => (he y).symm)
  have hR : Measurable (fun p : Path (PositiveFiniteRow n) => g (pathPrefix s p) * positiveFiniteAction θ u f (p s)) :=
    (g.continuous.measurable.comp (continuous_pathPrefix s).measurable).mul
      (hAction.measurable.comp (ContinuousMap.measurable_eval _))
  change (∫ p, g (pathPrefix s p) * f (p (s+u)) ∂(closedLogStatePathLaw θ (e.symm x) : Measure (Path (ClosedLogRow n))).map closedPositiveStatePath) =
    ∫ p, g (pathPrefix s p) * positiveFiniteAction θ u f (p s) ∂(closedLogStatePathLaw θ (e.symm x) : Measure (Path (ClosedLogRow n))).map closedPositiveStatePath
  rw [integral_map hm.aemeasurable hL.aestronglyMeasurable, integral_map hm.aemeasurable hR.aestronglyMeasurable]
  have hid (p : Path (ClosedLogRow n)) : positiveFiniteAction θ u f (closedPositiveStatePath p s) = closedLogAction θ u f' (p s) :=
    positiveFiniteAction_log θ u f (p s)
  simp_rw [hid]
  exact h

theorem continuous_positiveFiniteAction (θ : ℝ) (u : Time) (f : PositiveFiniteRow n →ᵇ ℝ) :
    Continuous (positiveFiniteAction θ u f) := by
  let e := closedPositiveLogHomeomorph n
  let f' := f.compContinuous (⟨e, e.continuous⟩ : C(ClosedLogRow n, PositiveFiniteRow n))
  have he (y : PositiveFiniteRow n) : positiveFiniteAction θ u f y = closedLogAction θ u f' (e.symm y) := by
    have h := positiveFiniteAction_log θ u f (e.symm y)
    simpa only [e, f', Homeomorph.apply_symm_apply] using h
  exact (continuous_closedLogAction θ u f').comp e.symm.continuous |>.congr (fun y => (he y).symm)

theorem positiveFiniteAction_bound (θ : ℝ) (u : Time) (f : PositiveFiniteRow n →ᵇ ℝ) (x : PositiveFiniteRow n) :
    ‖positiveFiniteAction θ u f x‖ ≤ ‖f‖ :=
  (norm_integral_le_of_norm_le_const
    (μ := (positiveFiniteStatePathLaw θ x : Measure (Path (PositiveFiniteRow n))))
    (ae_of_all _ fun p => f.norm_coe_le_norm (p u))).trans_eq (by simp)

local instance positiveCompactTimePrefix (s : Time) : CompactSpace (Iic s) := by
  apply isCompact_iff_compactSpace.mp
  rw [← Icc_bot]
  exact isCompact_Icc

/-- Conditional deterministic-time Markov identity for bounded continuous
physical observables and the entire canonical natural past. Tied positive
initial rows are included; no strong Markov claim is made. -/
theorem positiveFiniteStatePathLaw_markov_continuous (θ : ℝ) (x : PositiveFiniteRow n) (s u : Time)
    (f : PositiveFiniteRow n →ᵇ ℝ) :
    condExp (pathFiltration s) (positiveFiniteStatePathLaw θ x : Measure (Path (PositiveFiniteRow n)))
      (fun p => f (p (s+u))) =ᵐ[(positiveFiniteStatePathLaw θ x : Measure (Path (PositiveFiniteRow n)))]
        fun p => positiveFiniteAction θ u f (p s) := by
  let P : Measure (Path (PositiveFiniteRow n)) := positiveFiniteStatePathLaw θ x
  let Y (p : Path (PositiveFiniteRow n)) := positiveFiniteAction θ u f (p s)
  let Z (p : Path (PositiveFiniteRow n)) := f (p (s+u))
  have hYa : StronglyMeasurable[pathFiltration s] Y :=
    (continuous_positiveFiniteAction θ u f).measurable.stronglyMeasurable.comp_measurable
      (pathFiltration_measurable_eval s s le_rfl)
  have hYm : Measurable Y := (hYa.mono (pathFiltration.le s)).measurable
  have hZm : Measurable Z := f.continuous.measurable.comp (ContinuousMap.measurable_eval _)
  have hYi : Integrable Y P := (integrable_const ‖f‖).mono' hYm.aestronglyMeasurable
    (ae_of_all _ fun p => positiveFiniteAction_bound θ u f (p s))
  have hZi : Integrable Z P := (integrable_const ‖f‖).mono' hZm.aestronglyMeasurable
    (ae_of_all _ fun p => f.norm_coe_le_norm _)
  apply (ae_eq_condExp_of_forall_setIntegral_eq (pathFiltration.le s) hZi
    (fun _ _ _ => hYi.integrableOn) _ hYa.aestronglyMeasurable).symm
  intro A hA _
  rw [pathFiltration_eq_comap_pathPrefix] at hA
  obtain ⟨B, hB, rfl⟩ := hA
  exact setIntegral_eq_of_continuous_tests (continuous_pathPrefix s).measurable hYm hZm ‖f‖
    (fun p => ⟨positiveFiniteAction_bound θ u f (p s), f.norm_coe_le_norm _⟩)
    (fun g => (positiveFiniteStatePathLaw_markov_test θ x s u f g).symm) B hB

def forgetPositiveFinitePath (p : Path (PositiveFiniteRow n)) : Path (WPlus n) :=
  (⟨Subtype.val, continuous_subtype_val⟩ : C(PositiveFiniteRow n, WPlus n)).comp p

/-- The state-valued Markov law is exactly the already constructed positive
entry law after forgetting the proof of strict positivity. -/
theorem positiveFiniteStatePathLaw_forget (θ : ℝ) (x : PositiveFiniteRow n) :
    (positiveFiniteStatePathLaw θ x : Measure (Path (PositiveFiniteRow n))).map forgetPositiveFinitePath =
      (positiveFiniteEntryPathLaw θ x : Measure (Path (WPlus n))) := by
  let e := closedPositiveLogHomeomorph n
  let a := e.symm x
  have hJ : Measurable (closedPositiveStatePath (n := n)) := (ContinuousMap.continuous_postcomp _).measurable
  have hF : Measurable (forgetPositiveFinitePath (n := n)) := (ContinuousMap.continuous_postcomp _).measurable
  change (((logWienerPathMeasure n).map (closedLogStateSolution θ a)).map closedPositiveStatePath).map forgetPositiveFinitePath = _
  rw [Measure.map_map hF hJ, Measure.map_map (hF.comp hJ) (closedLogStateSolution_measurable θ a)]
  have he : forgetPositiveFinitePath ∘ closedPositiveStatePath ∘ closedLogStateSolution θ a = closedPositiveSolutionMap θ a := by
    funext w
    by_cases hw : w ∈ closedLogNoiseSet θ a.val a.property
    · rw [Function.comp_apply, Function.comp_apply, closedPositiveSolutionMap, dite_eq_left hw]
      apply ContinuousMap.ext
      intro t
      apply Subtype.ext
      funext i
      change Real.exp (closedLogSolutionMap θ a w t i.rev) = Real.exp (closedLogLimitPath θ a.val a.property ⟨w, hw⟩ t i.rev)
      rw [closedLogSolutionMap, dite_eq_left hw]
    · rw [Function.comp_apply, Function.comp_apply, closedPositiveSolutionMap, dite_eq_right hw]
      apply ContinuousMap.ext
      intro t
      apply Subtype.ext
      funext i
      change Real.exp (closedLogSolutionMap θ a w t i.rev) = Real.exp (a.val i.rev)
      rw [closedLogSolutionMap, dite_eq_right hw]
      rfl
  change (logWienerPathMeasure n).map
    (forgetPositiveFinitePath ∘ closedPositiveStatePath ∘ closedLogStateSolution θ a) = _
  rw [he, closedPositiveSolutionMap_law]
  rfl

end GLNSpde
