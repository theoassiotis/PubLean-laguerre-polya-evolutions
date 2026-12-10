module

public import InterlacingDiffusions.Stochastic.C12KilledBackwardExhaustion
public import InterlacingDiffusions.Stochastic.C12ReflectedPrefix

/-! Direct consumption of the actual local reflected-prefix Itô means in the
killed backward exhaustion argument. Local equations are used only on their
own prefixes; the actual ambient path is matched there. Clock exhaustion,
killed-boundary trace and noncircular domination remain explicit. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

/-- The genuine local C¹,² reflected-prefix formula, at the literal raw closed
exit clocks, followed by verified path exhaustion and DCT. No stopped-mean or
backward-identity premise is assumed in this consumer. -/
theorem reflectedPrefix_c12_killed_backward_mean
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (brownian : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (brownian i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (brownian i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => brownian i t ω - brownian i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => brownian i t ω - brownian i s ω) (fun ω => brownian j t ω - brownian j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω =>
        (brownian i t ω - brownian i s ω,brownian j t ω - brownian j s ω)) inferInstance) (ℱ s) P)
    (σ b : ι → ℝ → ℝ) (lower upper : ι → Ω → C(ℝ≥0, ℝ)) (cutoff : ℕ → Ω → ℝ≥0)
    (S : ∀ n i, ReflectedPrefixEquation P (brownian i) (hB i) ℱ (hBa i) (hind i)
      (σ i) (b i) (lower i) (upper i) (cutoff n))
    (X : ℝ≥0 → Ω → ι → ℝ) (z : ι → ℝ)
    (hmatch : ∀ n, ∀ᵐ ω ∂P, ∀ s ≤ cutoff n ω, ∀ i, (S n i).path s ω = X s ω i)
    (hX0 : ∀ᵐ ω ∂P, X 0 ω = z)
    {U : Set (ℝ × (ι → ℝ))} {F : ℝ → (ι → ℝ) → ℝ}
    (J : Analysis.C12JetsOn U F) (hU : IsOpen U)
    (C : ℕ → Set (ℝ × (ι → ℝ))) (hC : ∀ n, IsCompact (C n)) (hCU : ∀ n, C n ⊆ U)
    (htrace : ∀ n, ∀ᵐ ω ∂P, ∀ s ≤ cutoff n ω, ((s : ℝ),fun i => (S n i).path s ω) ∈ C n)
    (hnL : ∀ n, ∀ᵐ ω ∂P, ∀ s ≤ cutoff n ω, ∀ i,
      (S n i).path s ω = lower i ω s → J.partial i s (fun j => (S n j).path s ω) = 0)
    (hnU : ∀ n, ∀ᵐ ω ∂P, ∀ s ≤ cutoff n ω, ∀ i,
      (S n i).path s ω = upper i ω s → J.partial i s (fun j => (S n j).path s ω) = 0)
    (hgen : ∀ n, ∀ᵐ ω ∂P, ∀ s ≤ cutoff n ω,
      c12OnPrefixGenerator J (fun i => b i ((S n i).path s ω))
        (fun i => σ i ((S n i).path s ω)) s (fun i => (S n i).path s ω) = 0)
    (q : ℕ → ℝ≥0 → Ω → ℝ) (hqa : ∀ n, StronglyAdapted ℱ (q n))
    (hqc : ∀ n, ∀ᵐ ω ∂P, Continuous (fun s => q n s ω)) (T : ℝ≥0)
    (hcut : ∀ n, ∀ᵐ ω ∂P, min T (boundedClosedExitTime (q n) T ω) ≤ cutoff n ω)
    (N : ℕ → ι → ℝ≥0)
    (hnoise : ∀ n i, ∀ᵐ ω ∂P, ∀ s ≤ cutoff n ω, ‖σ i ((S n i).path s ω)‖ ≤ (N n i : ℝ))
    (τ : Ω → WithTop ℝ) (κ : Ω → ℝ≥0) (W B : Set (ℝ × (ι → ℝ)))
    (hzero : ∀ p ∈ B, F p.1 p.2 = 0)
    (hρle : ∀ᵐ ω ∂P, ∀ n, min T (boundedClosedExitTime (q n) T ω) ≤ κ ω)
    (hρ : ∀ᵐ ω ∂P,
      Tendsto (fun n => min T (boundedClosedExitTime (q n) T ω)) atTop (𝓝 (κ ω)))
    (hX : ∀ᵐ ω ∂P, ContinuousWithinAt (fun s => X s ω) (Iic (κ ω)) (κ ω))
    (hsourceTrace : ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      ((min T (boundedClosedExitTime (q n) T ω) : ℝ),X (min T (boundedClosedExitTime (q n) T ω)) ω) ∈ W)
    (hF : ∀ᵐ ω ∂P, ContinuousWithinAt (Function.uncurry F) W ((κ ω : ℝ),X (κ ω) ω))
    (hlive : ∀ᵐ ω ∂P, (T : WithTop ℝ) < τ ω → κ ω = T)
    (hdead : ∀ᵐ ω ∂P, ¬(T : WithTop ℝ) < τ ω → ((κ ω : ℝ),X (κ ω) ω) ∈ B)
    (bound : Ω → ℝ) (hboundInt : Integrable bound P)
    (hbound : ∀ n, ∀ᵐ ω ∂P,
      ‖F (min T (boundedClosedExitTime (q n) T ω)) (X (min T (boundedClosedExitTime (q n) T ω)) ω)‖ ≤ bound ω) :
    Integrable (killedTerminalTest τ (fun s ω => X s.toNNReal ω) (F T) T) P ∧
      (∫ ω, killedTerminalTest τ (fun s ω => X s.toNNReal ω) (F T) T ω ∂P) = F 0 z := by
  let ρ : ℕ → Ω → ℝ≥0 := fun n ω => min T (boundedClosedExitTime (q n) T ω)
  have hmean (n : ℕ) : Integrable (fun ω => F (ρ n ω) (X (ρ n ω) ω) - F 0 (X 0 ω)) P ∧
      (∫ ω, F (ρ n ω) (X (ρ n ω) ω) - F 0 (X 0 ω) ∂P) = 0 := by
    have hm := reflectedPrefix_c12_local_closed_exit_mean brownian hB ℱ hBa hind hcross hjoint
      (S n) J hU (C n) (hC n) (hCU n) (htrace n) (hnL n) (hnU n) (hgen n)
      (q n) (hqa n) (hqc n) T T le_rfl (hcut n) (N n) (hnoise n)
    have heq : (fun ω => F (ρ n ω) (fun i => (S n i).path (ρ n ω) ω) -
        F 0 (fun i => (S n i).path 0 ω)) =ᵐ[P]
        (fun ω => F (ρ n ω) (X (ρ n ω) ω) - F 0 (X 0 ω)) := by
      filter_upwards [hmatch n,hcut n] with ω hpath hc
      have ht : (fun i => (S n i).path (ρ n ω) ω) = X (ρ n ω) ω :=
        funext (hpath (ρ n ω) hc)
      have h0 : (fun i => (S n i).path 0 ω) = X 0 ω := funext (hpath 0 (bot_le))
      rw [ht,h0]
    exact ⟨hm.1.congr heq,(integral_congr_ae heq).symm.trans hm.2⟩
  exact killed_backward_of_stopped_means X F z τ T κ ρ W B hzero hX0 hmean hρle hρ hX
    hsourceTrace hF hlive hdead bound hboundInt hbound

end InterlacingDiffusions.Stochastic
