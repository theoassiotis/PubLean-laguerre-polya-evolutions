module

public import InterlacingDiffusions.Stochastic.ScalarWeakLaw.StoppedLawAdapter
public import LaguerreEvolution.Internal.ClosedExitStoppingApproximation

/-! Measurable first exit and stopped path as countable-grid path functionals. -/

set_option maxHeartbeats 1200000
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic
namespace InterlacingDiffusions.Stochastic.ScalarWeakLaw

private def fullPathFiltration : Filtration ℝ≥0 (inferInstance : MeasurableSpace RealPath) :=
  Filtration.const ℝ≥0 inferInstance le_rfl

private theorem pathSensor_adapted (l u : ℝ) :
    StronglyAdapted fullPathFiltration (pathSensor l u) := by
  intro t
  exact (((measurable_pi_apply t).sub measurable_const).min
    (measurable_const.sub (measurable_pi_apply t))).stronglyMeasurable

private theorem gridClock_measurable (l u : ℝ) (T : ℝ≥0) (k : ℕ) :
    Measurable (prefixGridExitTime (pathSensor l u) T k) := by
  have h := (prefixGridExitTime_isStoppingTime fullPathFiltration (pathSensor l u)
    (pathSensor_adapted l u) T k).measurable_of_le
      (fun w => WithTop.coe_le_coe.mpr (prefixGridExitTime_le _ T k w))
  simpa only [WithTop.untopD_coe] using
    (h.untopD (0 : ℝ≥0)).mono (fullPathFiltration.le T) le_rfl

/-- Everywhere measurable version of the compact exit functional, agreeing
with the literal capped exit on each continuous path. -/
def pathExit (l u : ℝ) (T : ℝ≥0) (w : RealPath) : ℝ≥0 :=
  limsup (fun k => prefixGridExitTime (pathSensor l u) T k w) atTop

theorem pathExit_measurable (l u : ℝ) (T : ℝ≥0) : Measurable (pathExit l u T) :=
  Measurable.limsup (fun k => gridClock_measurable l u T k)

theorem pathExit_eq (l u : ℝ) (T : ℝ≥0) (w : RealPath) (hw : Continuous w) :
    pathExit l u T w = scalarInteriorExit (fun t w => w t) l u T w := by
  exact (prefixGridExitTime_tendsto (pathSensor l u) T w
    ((hw.sub continuous_const).min (continuous_const.sub hw))).limsup_eq

private theorem gridStop_measurable (l u : ℝ) (T t : ℝ≥0) (k : ℕ) :
    Measurable (fun w : RealPath => w (min t (prefixGridExitTime (pathSensor l u) T k w))) := by
  let τ := fun w : RealPath => (prefixGridExitTime (pathSensor l u) T k w : WithTop ℝ≥0)
  have hc : (range τ).Countable := prefixGridExitTime_countable _ T k
  letI : Countable (range τ) := hc.to_subtype
  have hτ : Measurable τ := by
    exact (prefixGridExitTime_isStoppingTime fullPathFiltration (pathSensor l u)
      (pathSensor_adapted l u) T k).measurable_of_le
        (fun w => WithTop.coe_le_coe.mpr (prefixGridExitTime_le _ T k w))
  have hpair : Measurable (fun w => ((⟨τ w, mem_range_self w⟩ : range τ), w)) :=
    hτ.subtype_mk.prodMk measurable_id
  have heval : Measurable (fun p : range τ × RealPath => p.2 (min t (p.1.1.untopD 0))) :=
    measurable_from_prod_countable_right (fun q => measurable_pi_apply (min t (q.1.untopD 0)))
  convert heval.comp hpair using 1
  funext w
  change w (min t _) = w (min t (WithTop.untopD 0 (prefixGridExitTime (pathSensor l u) T k w : WithTop ℝ≥0)))
  rw [WithTop.untopD_coe]

/-- A measurable whole stopped path, defined by countable grid evaluations
rather than evaluating an arbitrary product-measurable path at a random time. -/
def pathStop (l u : ℝ) (T : ℝ≥0) (w : RealPath) (t : ℝ≥0) : ℝ :=
  limsup (fun k => w (min t (prefixGridExitTime (pathSensor l u) T k w))) atTop

theorem pathStop_measurable (l u : ℝ) (T : ℝ≥0) : Measurable (pathStop l u T) :=
  Measurable.of_eval fun t => Measurable.limsup (fun k => gridStop_measurable l u T t k)

theorem pathStop_eq (l u : ℝ) (T t : ℝ≥0) (w : RealPath) (hw : Continuous w) :
    pathStop l u T w t = w (min t (scalarInteriorExit (fun t w => w t) l u T w)) := by
  apply Tendsto.limsup_eq
  exact hw.continuousAt.tendsto.comp
    (tendsto_const_nhds.min (prefixGridExitTime_tendsto (pathSensor l u) T w
      ((hw.sub continuous_const).min (continuous_const.sub hw))))


def stoppedJoint {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (l u : ℝ) (T : ℝ≥0)
    (ω : Ω) : ℝ≥0 × RealPath :=
  (scalarInteriorExit X l u T ω,fun t => X (min t (scalarInteriorExit X l u T ω)) ω)

theorem identDistrib_congr {Ω Ω' E : Type*}
    {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {mE : MeasurableSpace E}
    {P : Measure Ω} {Q : Measure Ω'} {f f' : Ω → E} {g g' : Ω' → E}
    (h : IdentDistrib f g P Q) (hf : f =ᵐ[P] f') (hg : g =ᵐ[Q] g') :
    IdentDistrib f' g' P Q := by
  exact ⟨h.aemeasurable_fst.congr hf,h.aemeasurable_snd.congr hg,
    (Measure.map_congr hf).symm.trans (h.map_eq.trans (Measure.map_congr hg))⟩

theorem stoppedJoint_identDistrib_of_pathLaw {Ω Ω' : Type*}
    {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {Q : Measure Ω'}
    (X : ℝ≥0 → Ω → ℝ) (Y : ℝ≥0 → Ω' → ℝ)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂Q, Continuous (fun t => Y t ω))
    (h : IdentDistrib (fun ω t => X t ω) (fun ω t => Y t ω) P Q)
    (l u : ℝ) (T : ℝ≥0) :
    IdentDistrib (stoppedJoint X l u T) (stoppedJoint Y l u T) P Q := by
  have hf : Measurable (fun w : RealPath => (pathExit l u T w,pathStop l u T w)) :=
    (pathExit_measurable l u T).prodMk (pathStop_measurable l u T)
  apply identDistrib_congr (h.comp hf)
  · filter_upwards [hXc] with ω hc
    apply Prod.ext
    · exact pathExit_eq l u T _ hc
    · funext t
      exact pathStop_eq l u T t _ hc
  · filter_upwards [hYc] with ω hc
    apply Prod.ext
    · exact pathExit_eq l u T _ hc
    · funext t
      exact pathStop_eq l u T t _ hc


theorem killedLaw_eq_of_stoppedJoint {Ω Ω' : Type*}
    {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {Q : Measure Ω'}
    (X : ℝ≥0 → Ω → ℝ) (Y : ℝ≥0 → Ω' → ℝ)
    (hXm : ∀ t, Measurable (X t)) (hYm : ∀ t, Measurable (Y t))
    (l u : ℝ) (T : ℝ≥0)
    (h : IdentDistrib (stoppedJoint X l u T) (stoppedJoint Y l u T) P Q) (t : ℝ≥0) :
    (P.restrict {ω | t < scalarInteriorExit X l u T ω}).map (X t) =
    (Q.restrict {ω | t < scalarInteriorExit Y l u T ω}).map (Y t) := by
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply (hXm t) hA,Measure.map_apply (hYm t) hA,
    Measure.restrict_apply (hXm t hA),Measure.restrict_apply (hYm t hA)]
  let E : Set (ℝ≥0 × RealPath) := {p | t < p.1 ∧ p.2 t ∈ A}
  have hE : MeasurableSet E := (measurableSet_lt measurable_const measurable_fst).inter
    (((measurable_pi_apply t).comp measurable_snd) hA)
  have heX : stoppedJoint X l u T ⁻¹' E =
      X t ⁻¹' A ∩ {ω | t < scalarInteriorExit X l u T ω} := by
    ext ω
    simp only [E,stoppedJoint,mem_preimage,mem_setOf_eq,mem_inter_iff]
    by_cases ht : t < scalarInteriorExit X l u T ω
    · simp only [ht,min_eq_left ht.le,true_and,and_true]
    · simp only [ht,false_and,and_false]
  have heY : stoppedJoint Y l u T ⁻¹' E =
      Y t ⁻¹' A ∩ {ω | t < scalarInteriorExit Y l u T ω} := by
    ext ω
    simp only [E,stoppedJoint,mem_preimage,mem_setOf_eq,mem_inter_iff]
    by_cases ht : t < scalarInteriorExit Y l u T ω
    · simp only [ht,min_eq_left ht.le,true_and,and_true]
    · simp only [ht,false_and,and_false]
  rw [←heX,←heY]
  exact h.measure_mem_eq hE

end InterlacingDiffusions.Stochastic.ScalarWeakLaw
