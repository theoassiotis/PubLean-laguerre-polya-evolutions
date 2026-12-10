import GLNSpde.Entire.GLResidual
import ISDE.Characteristic.StoppingPastTests
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Process.Stopping

/-! Stopped observation and time integration in the raw canonical filtration.
The rate field can be Borel and unbounded. -/

noncomputable section

open Filter Set MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal

namespace GLNSpde

open Draft

variable {S : Type} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
  [MetrizableSpace S] [SecondCountableTopology S]

private theorem isdePathFiltration_eq (t : Time) :
    ISDE.pathFiltration (E := S) t = pathFiltration (S := S) t := by
  change (⨆ r, ⨆ _ : r ≤ t, MeasurableSpace.comap (fun p : Path S => p r) inferInstance) =
    ⨆ r : Iic t, MeasurableSpace.comap (fun p : Path S => p r.val) inferInstance
  apply le_antisymm
  · refine iSup₂_le fun r hr => ?_
    exact le_iSup (fun u : Iic t => MeasurableSpace.comap (fun p : Path S => p u.val) inferInstance) ⟨r, hr⟩
  · refine iSup_le fun r => ?_
    exact le_iSup_of_le r.val (le_iSup (fun _ : r.val ≤ t =>
      MeasurableSpace.comap (fun p : Path S => p r.val) inferInstance) r.property)

theorem measurable_stoppedTime_pathFiltration {τ : Path S → Time}
    (hτ : IsStoppingTime pathFiltration (fun p => (τ p : WithTop Time))) (t : Time) :
    Measurable[pathFiltration t] (fun p : Path S => min t (τ p)) := by
  have h : StronglyAdapted pathFiltration (fun r (_ : Path S) => r) := fun _ => stronglyMeasurable_const
  have hS := (h.stoppedProcess (fun _ => continuous_id) hτ t).measurable
  have he : stoppedProcess (fun r (_ : Path S) => r) (fun p => (τ p : WithTop Time)) t =
      fun p => min t (τ p) := by
    funext p
    simp only [stoppedProcess, ← WithTop.coe_min, WithTop.untopA_eq_untop WithTop.coe_ne_top,
      WithTop.untop_coe]
  rwa [he] at hS

/-- Evaluation of the canonical past at a jointly measurable time. The time
argument is truncated at the deterministic horizon `t`. -/
theorem measurable_pastPathEval (t : Time) {Z : Type} [mZ : MeasurableSpace Z]
    {r : Path S × Z → Time}
    (hr : @Measurable _ _ ((pathFiltration (S := S) t).prod mZ) _ r) :
    @Measurable (Path S × Z) S ((pathFiltration (S := S) t).prod mZ) _
      (fun q => q.1 (min (r q) t)) := by
  have hP : Measurable[pathFiltration t] (fun p : Path S => ISDE.stopPathAtTime p t) := by
    rw [← isdePathFiltration_eq]
    exact ISDE.measurable_stopPathAtTime_pathFiltration t
  have he : Measurable (fun q : Path S × Time => q.1 q.2) := continuous_eval.measurable
  let : MeasurableSpace (Path S) := pathFiltration t
  exact he.comp ((hP.comp measurable_fst).prodMk hr)

/-- Joint raw-past measurability of time integration up to a bounded observed
clock. The deterministic horizon bounds the clock for all paths. -/
theorem measurable_pastTimeIntegral_prod {Z E : Type} [mZ : MeasurableSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (t : Time) (b : Path S → Time)
    (hb : Measurable[pathFiltration t] b) (hbt : ∀ p, b p ≤ t)
    {A : S × Z → E} (hA : Measurable A) :
    @Measurable (Path S × Z) E ((pathFiltration (S := S) t).prod mZ) _
      (fun q => timeIntegral (fun r => A (q.1 r, q.2)) (b q.1)) := by
  let m : MeasurableSpace (Path S × Z) := (pathFiltration (S := S) t).prod mZ
  have hPrefix : @Measurable (Path S × Z) (Path S) m inferInstance
      (fun q => ISDE.stopPathAtTime q.1 t) := by
    have hP := ISDE.measurable_stopPathAtTime_pathFiltration (E := S) t
    rw [isdePathFiltration_eq] at hP
    let : MeasurableSpace (Path S) := pathFiltration t
    exact hP.comp measurable_fst
  have hZ : @Measurable (Path S × Z) Z m mZ Prod.snd := by
    let : MeasurableSpace (Path S) := pathFiltration t
    exact measurable_snd
  have hB : @Measurable (Path S × Z) Time m _ (fun q => b q.1) := by
    let : MeasurableSpace (Path S) := pathFiltration t
    exact hb.comp measurable_fst
  let : MeasurableSpace (Path S × Z) := m
  let F (x : (Path S × Z) × ℝ) : E := A ((ISDE.stopPathAtTime x.1.1 t) x.2.toNNReal, x.1.2)
  let D : Set ((Path S × Z) × ℝ) := {x | x.2 ∈ Ioc (0 : ℝ) (b x.1.1 : ℝ)}
  have hF : Measurable F := by
    apply hA.comp
    exact (continuous_eval.measurable.comp
      ((hPrefix.comp measurable_fst).prodMk (continuous_real_toNNReal.measurable.comp measurable_snd))).prodMk
      (hZ.comp measurable_fst)
  have hD : MeasurableSet D :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (NNReal.continuous_coe.measurable.comp (hB.comp measurable_fst)))
  have hI : Measurable (fun q : Path S × Z => ∫ r : ℝ, D.indicator F (q, r)) :=
    ((hF.indicator hD).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  convert hI using 1
  funext q
  symm
  have hi (r : ℝ) : D.indicator F (q, r) =
      (Ioc (0 : ℝ) (b q.1 : ℝ)).indicator (fun u => A (q.1 u.toNNReal, q.2)) r := by
    by_cases hr : r ∈ Ioc (0 : ℝ) (b q.1 : ℝ)
    · have hu : r.toNNReal ≤ t := (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans (hbt q.1)
      rw [indicator_of_mem (show (q, r) ∈ D from hr), indicator_of_mem hr]
      simp only [F, ISDE.stopPathAtTime_apply, min_eq_left hu]
    · rw [indicator_of_notMem (show (q, r) ∉ D from hr), indicator_of_notMem hr]
  simp only [hi, timeIntegral, intervalIntegral.integral_of_le (b q.1).coe_nonneg,
    integral_indicator measurableSet_Ioc]

/-- Joint spectral-parameter and past measurability at a finite stopping time. -/
theorem measurable_stoppedTimeIntegral_prod {Z E : Type} [mZ : MeasurableSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {τ : Path S → Time}
    (hτ : IsStoppingTime pathFiltration (fun p => (τ p : WithTop Time)))
    {A : S × Z → E} (hA : Measurable A) (t : Time) :
    @Measurable (Path S × Z) E ((pathFiltration (S := S) t).prod mZ) _
      (fun q => timeIntegral (fun r => A (q.1 r, q.2)) (min t (τ q.1))) :=
  measurable_pastTimeIntegral_prod t _ (measurable_stoppedTime_pathFiltration hτ t)
    (fun _ => min_le_left _ _) hA

/-- A Borel state functional, integrated up to the stopped clock, is strongly
adapted in the raw canonical filtration. -/
theorem stronglyAdapted_stoppedTimeIntegral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {τ : Path S → Time} (hτ : IsStoppingTime pathFiltration (fun p => (τ p : WithTop Time)))
    {A : S → E} (hA : Measurable A) :
    StronglyAdapted pathFiltration (fun t p => timeIntegral (fun r => A (p r)) (min t (τ p))) := by
  intro t
  have h := measurable_stoppedTimeIntegral_prod hτ (Z := Unit) (hA.comp measurable_fst) t
  apply Measurable.stronglyMeasurable
  let : MeasurableSpace (Path S) := pathFiltration t
  exact h.comp (measurable_id.prodMk (measurable_const (a := ())))

end GLNSpde
