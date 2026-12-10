module

public import GLNSpde.Finite.ClosedPositiveMarkov
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! Actual probability kernels and full bounded-measurable deterministic
Markov laws on the tied positive finite carrier. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped BigOperators NNReal ENNReal Topology Classical BoundedContinuousFunction
namespace GLNSpde
open Draft
variable {n : ℕ}

/-- A weakly continuous probability family is measurable as a measure-valued
map. Closed-set continuous approximations supply the exact Borel bridge. -/
theorem measurable_measure_of_continuous_probability {A S : Type*}
    [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
    [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S] [HasOuterApproxClosed S]
    (μ : A → ProbabilityMeasure S) (hμ : Continuous μ) :
    Measurable (fun a => (μ a : Measure S)) := by
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (by rw [BorelSpace.measurable_eq (α := S), borel_eq_generateFrom_isClosed]) isPiSystem_isClosed
  intro F hF
  apply ENNReal.measurable_of_tendsto
    (fun k => ((ProbabilityMeasure.continuous_lintegral_boundedContinuousFunction (hF.apprSeq k)).comp hμ).measurable)
  apply tendsto_pi_nhds.mpr
  intro a
  exact HasOuterApproxClosed.tendsto_lintegral_apprSeq hF (μ a)

/-- The actual marginal kernel of the closed logarithmic entry path family. -/
def closedLogTransitionKernel (θ : ℝ) (u : Time) : Kernel (ClosedLogRow n) (ClosedLogRow n) where
  toFun a := (closedLogStatePathLaw θ a : Measure (Path (ClosedLogRow n))).map (fun p => p u)
  measurable' := measurable_measure_of_continuous_probability
    (fun a => (closedLogStatePathLaw θ a).map (fun p => p u))
    ((ProbabilityMeasure.continuous_map (continuous_eval_const u)).comp (continuous_closedLogStatePathLaw θ n))

instance closedLogTransitionKernel_markov (θ : ℝ) (u : Time) : IsMarkovKernel (closedLogTransitionKernel (n := n) θ u) :=
  ⟨fun _ => by change IsProbabilityMeasure (Measure.map _ _); infer_instance⟩

theorem closedLogTransitionKernel_integral (θ : ℝ) (u : Time) (f : ClosedLogRow n →ᵇ ℝ) (a : ClosedLogRow n) :
    (∫ y, f y ∂closedLogTransitionKernel θ u a) = closedLogAction θ u f a :=
  integral_map (ContinuousMap.measurable_eval u).aemeasurable f.continuous.measurable.aestronglyMeasurable

/-- Every earlier-event terminal measure is the exact mixture of the
closed transition probabilities, determined first on continuous tests. -/
theorem closedLogStatePathLaw_terminal_event (θ : ℝ) (a : ClosedLogRow n) (s u : Time)
    {A : Set (Path (ClosedLogRow n))} (hA : MeasurableSet[pathFiltration s] A) :
    (((closedLogStatePathLaw θ a : Measure (Path (ClosedLogRow n))).restrict A).map (fun p => p (s+u))) =
      ((closedLogTransitionKernel θ u).comap (fun p : Path (ClosedLogRow n) => p s) (ContinuousMap.measurable_eval s)) ∘ₘ
        (closedLogStatePathLaw θ a : Measure (Path (ClosedLogRow n))).restrict A := by
  let P : Measure (Path (ClosedLogRow n)) := closedLogStatePathLaw θ a
  let κ := (closedLogTransitionKernel θ u).comap (fun p : Path (ClosedLogRow n) => p s) (ContinuousMap.measurable_eval s)
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hi : Integrable f (κ ∘ₘ P.restrict A) :=
    (integrable_const ‖f‖).mono' f.continuous.measurable.aestronglyMeasurable (ae_of_all _ fun y => f.norm_coe_le_norm y)
  have he := closedLogStatePathLaw_markov_continuous θ a s u f
  have hAm : MeasurableSet A := pathFiltration.le s A hA
  have hfi : Integrable (fun p : Path (ClosedLogRow n) => f (p (s+u))) P :=
    (integrable_const ‖f‖).mono' (f.continuous.measurable.comp (ContinuousMap.measurable_eval _)).aestronglyMeasurable
      (ae_of_all _ fun p => f.norm_coe_le_norm _)
  have hs : (∫ p in A, closedLogAction θ u f (p s) ∂P) = ∫ p in A, f (p (s+u)) ∂P :=
    (setIntegral_congr_ae hAm (he.mono fun p hp _ => hp)).symm.trans
      (setIntegral_condExp (pathFiltration.le s) hfi hA)
  change (∫ y, f y ∂(P.restrict A).map (fun p => p (s+u))) = ∫ y, f y ∂(κ ∘ₘ P.restrict A)
  rw [integral_map (ContinuousMap.measurable_eval (s+u)).aemeasurable f.continuous.measurable.aestronglyMeasurable,
    Measure.comp_eq_comp_const_apply]
  rw [Measure.comp_eq_comp_const_apply] at hi
  rw [Kernel.integral_comp hi]
  change (∫ p in A, f (p (s+u)) ∂P) = ∫ p in A, (∫ y, f y ∂closedLogTransitionKernel θ u (p s)) ∂P
  simp_rw [closedLogTransitionKernel_integral]
  exact hs.symm

/-- Full deterministic-time Markov law for every bounded Borel terminal
observable on the closed logarithmic carrier, including tied starts. -/
theorem closedLogStatePathLaw_isMarkov (θ : ℝ) (a : ClosedLogRow n) :
    isMarkovLaw (closedLogTransitionKernel (n := n) θ) (closedLogStatePathLaw θ a) := by
  intro s u f hf hbound
  obtain ⟨C, hC⟩ := hbound
  let P : Measure (Path (ClosedLogRow n)) := closedLogStatePathLaw θ a
  let G (p : Path (ClosedLogRow n)) := ∫ y, f y ∂closedLogTransitionKernel θ u (p s)
  have hGa : StronglyMeasurable[pathFiltration s] G :=
    (hf.stronglyMeasurable.integral_kernel (κ := closedLogTransitionKernel θ u)).comp_measurable
      (pathFiltration_measurable_eval s s le_rfl)
  have hGi : Integrable G P := (integrable_const C).mono'
    (hGa.mono (pathFiltration.le s)).aestronglyMeasurable (ae_of_all _ fun p => by
      exact (norm_integral_le_of_norm_le_const (ae_of_all _ hC)).trans_eq (by simp))
  have hI : Integrable (fun p : Path (ClosedLogRow n) => f (p (s+u))) P :=
    (integrable_const C).mono' (hf.comp (ContinuousMap.measurable_eval _)).aestronglyMeasurable
      (ae_of_all _ fun p => hC (p (s+u)))
  apply (ae_eq_condExp_of_forall_setIntegral_eq (pathFiltration.le s) hI
    (fun _ _ _ => hGi.integrableOn) _ hGa.aestronglyMeasurable).symm
  intro A hA _
  let κ := (closedLogTransitionKernel θ u).comap (fun p : Path (ClosedLogRow n) => p s) (ContinuousMap.measurable_eval s)
  have hm := closedLogStatePathLaw_terminal_event θ a s u hA
  have hi : Integrable f (κ ∘ₘ P.restrict A) :=
    (integrable_const C).mono' hf.aestronglyMeasurable (ae_of_all _ hC)
  calc
    _ = ∫ y, f y ∂(κ ∘ₘ P.restrict A) := by
      rw [Measure.comp_eq_comp_const_apply] at hi ⊢
      exact (Kernel.integral_comp hi).symm
    _ = ∫ y, f y ∂(P.restrict A).map (fun p => p (s+u)) := by rw [hm]
    _ = _ := integral_map (ContinuousMap.measurable_eval (s+u)).aemeasurable hf.aestronglyMeasurable

/-- The transported actual positive marginal kernel; ties are allowed. -/
def positiveFiniteTransitionKernel (θ : ℝ) (u : Time) : Kernel (PositiveFiniteRow n) (PositiveFiniteRow n) :=
  transportKernel (closedPositiveLogHomeomorph n) (closedLogTransitionKernel θ u)

instance positiveFiniteTransitionKernel_markov (θ : ℝ) (u : Time) :
    IsMarkovKernel (positiveFiniteTransitionKernel (n := n) θ u) :=
  isMarkovKernel_transportKernel _ _

/-- Source-facing deterministic-time Markov law for all bounded measurable
physical observables, across tied strictly positive initial rows. -/
theorem positiveFiniteStatePathLaw_isMarkov (θ : ℝ) (x : PositiveFiniteRow n) :
    isMarkovLaw (positiveFiniteTransitionKernel (n := n) θ) (positiveFiniteStatePathLaw θ x) :=
  isMarkovLaw_map_homeomorph (closedPositiveLogHomeomorph n)
    (closedLogStatePathLaw_isMarkov θ ((closedPositiveLogHomeomorph n).symm x))

/-- At a strict logarithmic row the new marginal kernel is exactly the
checked analytic Doob kernel, with only its carrier inclusion changed. -/
theorem closedLogTransitionKernel_strict (θ : ℝ) (u : Time) (x : StrictY n) :
    closedLogTransitionKernel θ u (strictToClosedLogRow x) =
      (glLogDoobKernel θ n u x).map strictToClosedLogRow := by
  change (closedLogStatePathLaw θ (strictToClosedLogRow x) : Measure (Path (ClosedLogRow n))).map (fun p => p u) = _
  rw [closedLogStatePathLaw_eq_strict]
  change ((strictLogPathLaw θ x : Measure (Path (StrictY n))).map strictToClosedLogPath).map (fun p => p u) = _
  have hJ : Measurable (strictToClosedLogPath (n := n)) := (ContinuousMap.continuous_postcomp _).measurable
  have hj : Measurable (strictToClosedLogRow (n := n)) := (continuous_subtype_val.subtype_mk _).measurable
  rw [Measure.map_map (ContinuousMap.measurable_eval u) hJ]
  have he : (fun p : Path (ClosedLogRow n) => p u) ∘ strictToClosedLogPath =
      strictToClosedLogRow ∘ (fun p : Path (StrictY n) => p u) := rfl
  rw [he, ← Measure.map_map hj (ContinuousMap.measurable_eval u), strictLogPathLaw_terminal]

/-- The transported kernel is the actual terminal marginal of the positive
state-valued entry law. -/
theorem positiveFiniteTransitionKernel_marginal (θ : ℝ) (u : Time) (x : PositiveFiniteRow n) :
    positiveFiniteTransitionKernel θ u x =
      (positiveFiniteStatePathLaw θ x : Measure (Path (PositiveFiniteRow n))).map (fun p => p u) := by
  let e := closedPositiveLogHomeomorph n
  rw [positiveFiniteTransitionKernel, transportKernel, Kernel.map_apply _ e.continuous.measurable, Kernel.comap_apply]
  change ((closedLogStatePathLaw θ (e.symm x) : Measure (Path (ClosedLogRow n))).map (fun p => p u)).map e =
    ((closedLogStatePathLaw θ (e.symm x) : Measure (Path (ClosedLogRow n))).map closedPositiveStatePath).map (fun p => p u)
  have hJ : Measurable (closedPositiveStatePath (n := n)) := (ContinuousMap.continuous_postcomp _).measurable
  rw [Measure.map_map e.continuous.measurable (ContinuousMap.measurable_eval u),
    Measure.map_map (ContinuousMap.measurable_eval u) hJ]
  rfl

/-- On the strict physical carrier, the actual positive kernel has exactly
the pinned analytic GL transition law after the standard inclusion into
closed nonnegative rows. -/
theorem positiveFiniteTransitionKernel_strict_ambient (θ : ℝ) (u : Time) (x : StrictWPlus n) :
    (positiveFiniteTransitionKernel θ u (⟨x.val, x.property.2⟩ : PositiveFiniteRow n)).map Subtype.val =
      (glStrictDoobKernel θ n u x).map Subtype.val := by
  let z : PositiveFiniteRow n := ⟨x.val, x.property.2⟩
  rw [positiveFiniteTransitionKernel_marginal]
  have hF : Measurable (forgetPositiveFinitePath (n := n)) := (ContinuousMap.continuous_postcomp _).measurable
  have he : (Subtype.val : PositiveFiniteRow n → WPlus n) ∘ (fun p : Path (PositiveFiniteRow n) => p u) =
      (fun p : Path (WPlus n) => p u) ∘ forgetPositiveFinitePath := rfl
  rw [Measure.map_map measurable_subtype_coe (ContinuousMap.measurable_eval u), he,
    ← Measure.map_map (ContinuousMap.measurable_eval u) hF, positiveFiniteStatePathLaw_forget,
    positiveFiniteEntryPathLaw_eq_strict, strictGLFiniteLaw_terminal]

end GLNSpde
