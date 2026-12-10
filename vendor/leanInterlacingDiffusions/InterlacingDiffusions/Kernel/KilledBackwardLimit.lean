module

public import InterlacingDiffusions.Kernel.KilledTimeContinuity
public import InterlacingDiffusions.Kernel.SignedCompactTestIdentification
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! The final epsilon limit for integrated backward tests. The positive-time
test identity is an input from the stopped-test and cutoff estimates. The
initial trace is used only at terminal states known to avoid the exceptional
set for almost every observation time. -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal BoundedContinuousFunction CompactlySupported

namespace InterlacingDiffusions

/-- The law at a deterministic time restricted by its strict survival event. -/
def killedTerminalMeasure {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (τ : Ω → WithTop ℝ) (X : ℝ → Ω → E) (t : ℝ) : Measure E :=
  Measure.map (X t) (P.restrict {ω | (t : WithTop ℝ) < τ ω})

instance killedTerminalMeasure_isFinite {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsFiniteMeasure P] (τ : Ω → WithTop ℝ)
    (X : ℝ → Ω → E) (t : ℝ) : IsFiniteMeasure (killedTerminalMeasure P τ X t) :=
  inferInstanceAs (IsFiniteMeasure (Measure.map (X t) (P.restrict {ω | (t : WithTop ℝ) < τ ω})))

theorem integral_killedTerminalMeasure {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (τ : Ω → WithTop ℝ) (X : ℝ → Ω → E) (t : ℝ)
    (hτ : MeasurableSet {ω | (t : WithTop ℝ) < τ ω}) (hX : AEMeasurable (X t) P)
    (f : E → ℝ) (hf : Measurable f) :
    (∫ y, f y ∂killedTerminalMeasure P τ X t) = ∫ ω, killedTerminalTest τ X f t ω ∂P := by
  rw [killedTerminalMeasure, integral_map
    (hX.mono_measure Measure.restrict_le_self) hf.aestronglyMeasurable, ← integral_indicator hτ]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ω => by
    by_cases h : (t : WithTop ℝ) < τ ω <;> simp [killedTerminalTest, h]

/-- A dominated epsilon limit identifies the terminal expectation at a good
time. The test integral on the kernel side is evaluated at strictly positive
times, so only its right continuity at that time is used. -/
theorem killedTerminalExpectation_eq_of_backward_at_good_time {Ω E : Type*}
    [MeasurableSpace Ω] {P : Measure Ω}
    (τ : Ω → WithTop ℝ) (X : ℝ → Ω → E) (f : E → ℝ) (Q : ℝ → E → ℝ)
    (z : E) (good : Set E) (t : ℝ)
    (hQright : Tendsto (fun s => Q s z) (𝓝[>] t) (𝓝 (Q t z)))
    (hBack : ∀ ε > 0, Q (t + ε) z =
      ∫ ω, killedTerminalTest τ X (Q ε) t ω ∂P)
    (hInit : ∀ x ∈ good, Tendsto (fun ε => Q ε x) (𝓝[>] (0 : ℝ)) (𝓝 (f x)))
    (hGood : ∀ᵐ ω ∂P, (t : WithTop ℝ) < τ ω → X t ω ∈ good)
    (hMeas : ∀ ε > 0, AEStronglyMeasurable (killedTerminalTest τ X (Q ε) t) P)
    (bound : Ω → ℝ) (hBoundInt : Integrable bound P)
    (hBound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ᵐ ω ∂P, ‖killedTerminalTest τ X (Q ε) t ω‖ ≤ bound ω) :
    (∫ ω, killedTerminalTest τ X f t ω ∂P) = Q t z := by
  have hLim : Tendsto (fun ε => ∫ ω, killedTerminalTest τ X (Q ε) t ω ∂P)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ ω, killedTerminalTest τ X f t ω ∂P)) := by
    apply tendsto_integral_filter_of_dominated_convergence bound
    · filter_upwards [self_mem_nhdsWithin] with ε hε using hMeas ε hε
    · exact hBound
    · exact hBoundInt
    · filter_upwards [hGood] with ω hω
      by_cases ht : (t : WithTop ℝ) < τ ω
      · simpa only [killedTerminalTest, ite_eq_left ht] using hInit (X t ω) (hω ht)
      · simpa only [killedTerminalTest, ite_eq_right ht] using
          (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0))
  have htadd : Tendsto (fun ε : ℝ => t + ε) (𝓝[>] (0 : ℝ)) (𝓝[>] t) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun ε : ℝ => t + ε) 0 :=
        (continuous_const.add continuous_id).continuousAt
      simpa only [add_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact lt_add_of_pos_right t hε
  have he : (fun ε => Q (t + ε) z) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε => ∫ ω, killedTerminalTest τ X (Q ε) t ω ∂P) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε using hBack ε hε
  have hR := (hQright.comp htadd).congr' he
  exact tendsto_nhds_unique hLim hR

/-- The good-time epsilon argument plus right continuity identifies the
expectation at every positive time. -/
theorem killedTerminalExpectation_eq_of_backward {Ω E : Type*}
    [MeasurableSpace Ω] [TopologicalSpace E] {P : Measure Ω} [IsFiniteMeasure P]
    (τ : Ω → WithTop ℝ) (X : ℝ → Ω → E) (f : E →ᵇ ℝ) (Q : ℝ → E → ℝ)
    (z : E) (good : Set E)
    (hτ : ∀ t : ℝ, MeasurableSet {ω | (t : WithTop ℝ) < τ ω})
    (hX : ∀ t : ℝ, AEStronglyMeasurable (X t) P)
    (hXc : ∀ᵐ ω ∂P, ContinuousOn (fun s => X s ω) {s | (s : WithTop ℝ) < τ ω})
    (hQright : ∀ t > 0, Tendsto (fun s => Q s z) (𝓝[>] t) (𝓝 (Q t z)))
    (hBack : ∀ t > 0, ∀ ε > 0, Q (t + ε) z =
      ∫ ω, killedTerminalTest τ X (Q ε) t ω ∂P)
    (hInit : ∀ x ∈ good, Tendsto (fun ε => Q ε x) (𝓝[>] (0 : ℝ)) (𝓝 (f x)))
    (hGood : ∀ᵐ t : ℝ ∂volume.restrict (Ioi (0 : ℝ)),
      ∀ᵐ ω ∂P, (t : WithTop ℝ) < τ ω → X t ω ∈ good)
    (hMeas : ∀ t > 0, ∀ ε > 0, AEStronglyMeasurable (killedTerminalTest τ X (Q ε) t) P)
    (hBound : ∀ t > 0, ∃ bound : Ω → ℝ, Integrable bound P ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ∀ᵐ ω ∂P, ‖killedTerminalTest τ X (Q ε) t ω‖ ≤ bound ω)
    {t : ℝ} (ht : 0 < t) :
    (∫ ω, killedTerminalTest τ X f t ω ∂P) = Q t z := by
  apply killedTerminalExpectation_eq_of_ae_time_eq τ X f hτ hX hXc _ hQright _ ht
  filter_upwards [hGood, ae_restrict_mem measurableSet_Ioi] with s hgs hs
  obtain ⟨bound, hint, hb⟩ := hBound s hs
  exact killedTerminalExpectation_eq_of_backward_at_good_time τ X f Q z good s
    (hQright s hs) (hBack s hs) hInit hgs (hMeas s hs) bound hint hb

end InterlacingDiffusions
