module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.Order.WithTop
import Mathlib.Tactic

/-! Time extension for the full-live-carrier identification in §5.2.
A right-continuous killed expectation handles even an atom of the killing
time. Vanishing occupation supplies almost-everywhere time information. -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction

namespace InterlacingDiffusions

/-- If two real functions are right-continuous at the given positive time
and agree for Lebesgue-almost every positive time, they agree there. -/
theorem eq_of_ae_eq_rightContinuous {f g : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hf : Tendsto f (𝓝[>] t) (𝓝 (f t))) (hg : Tendsto g (𝓝[>] t) (𝓝 (g t)))
    (heq : f =ᵐ[volume.restrict (Ioi (0 : ℝ))] g) : f t = g t := by
  by_contra hne
  have hp : 0 < |f t - g t| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hs := ((hf.sub hg).abs.eventually (lt_mem_nhds hp))
  obtain ⟨u, htu, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hs
  have hsub : Ioo t u ⊆ Ioi (0 : ℝ) := fun _ hv => ht.trans hv.1
  have hE := ae_mono (Measure.restrict_mono hsub le_rfl) heq
  obtain ⟨s, hsu, hfg⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae ((Measure.measure_Ioo_pos volume).mpr htu).ne' hE
  have hd := hu hsu
  change 0 < |f s - g s| at hd
  rw [hfg, sub_self, abs_zero] at hd
  exact lt_irrefl _ hd

/-- The signed terminal test of the killed trajectory, with strict survival. -/
def killedTerminalTest {Ω E : Type*} (τ : Ω → WithTop ℝ) (X : ℝ → Ω → E)
    (f : E → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  if (t : WithTop ℝ) < τ ω then f (X t ω) else 0

theorem killedTerminalTest_rightContinuous {Ω E : Type*} [TopologicalSpace E]
    (τ : Ω → WithTop ℝ) (X : ℝ → Ω → E) (f : E → ℝ) (hf : Continuous f)
    (ω : Ω) (t : ℝ) (hX : ContinuousOn (fun s => X s ω) {s | (s : WithTop ℝ) < τ ω}) :
    Tendsto (fun s => killedTerminalTest τ X f s ω) (𝓝[>] t)
      (𝓝 (killedTerminalTest τ X f t ω)) := by
  by_cases ht : (t : WithTop ℝ) < τ ω
  · have ho : IsOpen {s : ℝ | (s : WithTop ℝ) < τ ω} :=
      isOpen_lt WithTop.continuous_coe continuous_const
    have hv : {s : ℝ | (s : WithTop ℝ) < τ ω} ∈ 𝓝 t := ho.mem_nhds ht
    have hXt : ContinuousAt (fun s => X s ω) t := (hX t ht).continuousAt hv
    rw [killedTerminalTest, ite_eq_left ht]
    apply ((hf.continuousAt.comp hXt).tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds hv] with s hs using
      (ite_eq_left hs).symm
  · rw [killedTerminalTest, ite_eq_right ht]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (ite_eq_right (not_lt_of_ge ((not_lt.mp ht).trans (WithTop.coe_le_coe.mpr hs.le)))).symm

/-- Right continuity of the actual expectation follows from sample continuity
at live times and the bounded test. No continuity of the lifetime distribution
is used. -/
theorem killedTerminalExpectation_rightContinuous {Ω E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] {P : Measure Ω} [IsFiniteMeasure P]
    (τ : Ω → WithTop ℝ) (X : ℝ → Ω → E) (f : E →ᵇ ℝ)
    (hτ : ∀ t : ℝ, MeasurableSet {ω | (t : WithTop ℝ) < τ ω})
    (hXm : ∀ t : ℝ, AEStronglyMeasurable (X t) P)
    (hXc : ∀ᵐ ω ∂P, ContinuousOn (fun s => X s ω) {s | (s : WithTop ℝ) < τ ω})
    (t : ℝ) :
    Tendsto (fun s => ∫ ω, killedTerminalTest τ X f s ω ∂P) (𝓝[>] t)
      (𝓝 (∫ ω, killedTerminalTest τ X f t ω ∂P)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => ‖f‖)
  · exact Filter.Eventually.of_forall fun s => by
      have h := (f.continuous.comp_aestronglyMeasurable (hXm s)).indicator (hτ s)
      apply h.congr
      exact Filter.Eventually.of_forall fun ω => by
        by_cases hω : (s : WithTop ℝ) < τ ω <;> simp [killedTerminalTest, hω]
  · exact Filter.Eventually.of_forall fun s => Filter.Eventually.of_forall fun ω => by
      by_cases hs : (s : WithTop ℝ) < τ ω
      · simpa only [killedTerminalTest, ite_eq_left hs] using f.norm_coe_le_norm (X s ω)
      · simp only [killedTerminalTest, ite_eq_right hs, norm_zero, norm_nonneg]
  · exact integrable_const _
  · exact hXc.mono fun ω hω => killedTerminalTest_rightContinuous τ X f f.continuous ω t hω

/-- Fubini converts pathwise zero occupation into almost-everywhere time
avoidance. The conclusion quantifies almost every time before almost every
sample and retains the actual measurable bad-event relation. -/
theorem ae_time_avoidance_of_zero_occupation {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (bad : ℝ → Ω → Prop)
    (hbad : MeasurableSet {q : ℝ × Ω | bad q.1 q.2})
    (hocc : ∀ᵐ ω ∂P, (volume.restrict (Ioi (0 : ℝ))) {t | bad t ω} = 0) :
    ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ∀ᵐ ω ∂P, ¬ bad t ω := by
  apply (Measure.ae_ae_comm hbad.compl).2
  filter_upwards [hocc] with ω hω
  rw [ae_iff]
  simpa only [not_not] using hω

/-- The almost-everywhere time comparison of actual killed terminal tests
extends to every positive time. The analytic test integral supplies its own
positive-time right continuity. -/
theorem killedTerminalExpectation_eq_of_ae_time_eq {Ω E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] {P : Measure Ω} [IsFiniteMeasure P]
    (τ : Ω → WithTop ℝ) (X : ℝ → Ω → E) (f : E →ᵇ ℝ)
    (hτ : ∀ t : ℝ, MeasurableSet {ω | (t : WithTop ℝ) < τ ω})
    (hXm : ∀ t : ℝ, AEStronglyMeasurable (X t) P)
    (hXc : ∀ᵐ ω ∂P, ContinuousOn (fun s => X s ω) {s | (s : WithTop ℝ) < τ ω})
    (g : ℝ → ℝ) (hg : ∀ t > 0, Tendsto g (𝓝[>] t) (𝓝 (g t)))
    (heq : (fun t => ∫ ω, killedTerminalTest τ X f t ω ∂P)
      =ᵐ[volume.restrict (Ioi (0 : ℝ))] g) {t : ℝ} (ht : 0 < t) :
    (∫ ω, killedTerminalTest τ X f t ω ∂P) = g t :=
  eq_of_ae_eq_rightContinuous ht
    (killedTerminalExpectation_rightContinuous τ X f hτ hXm hXc t) (hg t ht) heq

end InterlacingDiffusions
