module

public import InterlacingDiffusions.Kernel.KilledBackwardLimit
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! From the actual signed compact-test backward identity to equality of laws
on the full live carrier. The stopped-test identity, uniform domination and
interior initial trace are separate prerequisites. -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal BoundedContinuousFunction CompactlySupported

namespace InterlacingDiffusions

def signedKernelAction {E : Type*} [MeasurableSpace E] (M : Measure E)
    (q : ℝ → E → E → ℝ) (f : E → ℝ) (t : ℝ) (x : E) : ℝ :=
  ∫ y, q t x y * f y ∂M

theorem signedKernelAction_continuousOn {E : Type*} [TopologicalSpace E] [T2Space E]
    [MeasurableSpace E] [BorelSpace E] (M : Measure E) [IsFiniteMeasureOnCompacts M]
    (q : ℝ → E → E → ℝ) (f : C_c(E, ℝ))
    (hq : ContinuousOn (fun p : (ℝ × E) × E => q p.1.1 p.1.2 p.2)
      ((Ioi (0 : ℝ) ×ˢ (univ : Set E)) ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × E => signedKernelAction M q f p.1 p.2)
      (Ioi (0 : ℝ) ×ˢ univ) := by
  apply continuousOn_integral_of_compact_support f.hasCompactSupport
  · exact hq.mul (f.continuous.comp continuous_snd).continuousOn
  · intro p y _ hy
    have hy' : f y = 0 := image_eq_zero_of_notMem_tsupport hy
    exact mul_eq_zero_of_right _ hy'

/-- The test identities produce the actual killed measure and nonnegative
density. Only the initial trace on good terminal states is used, together
with almost-everywhere time avoidance and a positive-time continuity
argument. The measures and tests live on the same full carrier. -/
theorem killedTerminalMeasure_eq_of_signed_backward {Ω E : Type*}
    [MeasurableSpace Ω] [MetricSpace E] [LocallyCompactSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {P : Measure Ω} [IsFiniteMeasure P]
    (τ : Ω → WithTop ℝ) (X : ℝ → Ω → E) (z : E) (good : Set E)
    (hτ : ∀ t : ℝ, MeasurableSet {ω | (t : WithTop ℝ) < τ ω})
    (hX : ∀ t : ℝ, AEStronglyMeasurable (X t) P)
    (hXc : ∀ᵐ ω ∂P, ContinuousOn (fun s => X s ω) {s | (s : WithTop ℝ) < τ ω})
    (M : Measure E) [IsFiniteMeasureOnCompacts M] (q : ℝ → E → E → ℝ)
    (hq : ContinuousOn (fun p : (ℝ × E) × E => q p.1.1 p.1.2 p.2)
      ((Ioi (0 : ℝ) ×ˢ (univ : Set E)) ×ˢ univ))
    (hqInt : ∀ t > 0, Integrable (q t z) M)
    (hBack : ∀ f : C_c(E, ℝ), ∀ t > 0, ∀ ε > 0, signedKernelAction M q f (t + ε) z =
      ∫ ω, killedTerminalTest τ X (signedKernelAction M q f ε) t ω ∂P)
    (hInit : ∀ f : C_c(E, ℝ), ∀ x ∈ good,
      Tendsto (fun ε => signedKernelAction M q f ε x) (𝓝[>] (0 : ℝ)) (𝓝 (f x)))
    (hGood : ∀ᵐ t : ℝ ∂volume.restrict (Ioi (0 : ℝ)),
      ∀ᵐ ω ∂P, (t : WithTop ℝ) < τ ω → X t ω ∈ good)
    (hBound : ∀ f : C_c(E, ℝ), ∀ t > 0, ∃ bound : Ω → ℝ, Integrable bound P ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ ω ∂P,
        ‖killedTerminalTest τ X (signedKernelAction M q f ε) t ω‖ ≤ bound ω)
    {t : ℝ} (ht : 0 < t) :
    (0 ≤ᵐ[M] q t z) ∧ killedTerminalMeasure P τ X t =
      M.withDensity (fun y => ENNReal.ofReal (q t z y)) := by
  apply measure_identification_of_signed_compact_tests (killedTerminalMeasure P τ X t) M
    (q t z) (hqInt t ht)
  intro f
  let Q := signedKernelAction M q f
  have hc := signedKernelAction_continuousOn M q f hq
  have hct : ContinuousOn (fun s => Q s z) (Ioi (0 : ℝ)) :=
    hc.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hs => ⟨hs, mem_univ _⟩)
  have hcε (ε : ℝ) (hε : 0 < ε) : Continuous (Q ε) := by
    rw [← continuousOn_univ]
    exact hc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hy => ⟨hε, hy⟩)
  have hm (r : ℝ) (_hr : 0 < r) (ε : ℝ) (hε : 0 < ε) :
      AEStronglyMeasurable (killedTerminalTest τ X (Q ε) r) P := by
    apply ((hcε ε hε).comp_aestronglyMeasurable (hX r)).indicator (hτ r) |>.congr
    exact Filter.Eventually.of_forall fun ω => by
      by_cases h : (r : WithTop ℝ) < τ ω <;> simp [killedTerminalTest, h]
  have hright (s : ℝ) (hs : 0 < s) : Tendsto (fun r => Q r z) (𝓝[>] s) (𝓝 (Q s z)) :=
    ((hct s hs).continuousAt (isOpen_Ioi.mem_nhds hs)).tendsto.mono_left nhdsWithin_le_nhds
  rw [integral_killedTerminalMeasure P τ X t (hτ t) (hX t).aemeasurable f f.continuous.measurable]
  exact killedTerminalExpectation_eq_of_backward τ X f.toBoundedContinuousFunction Q z good
    hτ hX hXc hright (hBack f) (hInit f) hGood hm (hBound f) ht

end InterlacingDiffusions
