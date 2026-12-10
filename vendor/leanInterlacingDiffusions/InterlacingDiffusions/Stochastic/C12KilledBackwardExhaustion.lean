module

public import InterlacingDiffusions.Kernel.KilledBackwardLimit
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! From actual stopped-test means to the killed backward identity. Actual
clock exhaustion, the ambient killed-boundary trace and a noncircular uniform
integrable envelope remain explicit source prerequisites. No positivity,
submass, endpoint classification or law identification is asserted. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology NNReal

namespace InterlacingDiffusions.Stochastic

/-- Elementary stopped-path convergence, including an off-live-carrier death
point. One-sided path/test continuity suffices, with the actual stopped trace
remaining in the relevant source set. -/
lemma stopped_test_tendsto_killed {E : Type*} [TopologicalSpace E]
    (X : ℝ≥0 → E) (F : ℝ → E → ℝ) (τ : WithTop ℝ) (T κ : ℝ≥0)
    (ρ : ℕ → ℝ≥0) (W B : Set (ℝ × E))
    (hρle : ∀ n, ρ n ≤ κ) (hρ : Tendsto ρ atTop (𝓝 κ))
    (hX : ContinuousWithinAt X (Iic κ) κ)
    (htrace : ∀ᶠ n in atTop, ((ρ n : ℝ),X (ρ n)) ∈ W)
    (hF : ContinuousWithinAt (uncurry F) W ((κ : ℝ),X κ))
    (hlive : (T : WithTop ℝ) < τ → κ = T)
    (hdead : ¬(T : WithTop ℝ) < τ → ((κ : ℝ),X κ) ∈ B)
    (hzero : ∀ p ∈ B, F p.1 p.2 = 0) :
    Tendsto (fun n => F (ρ n) (X (ρ n))) atTop
      (𝓝 (if (T : WithTop ℝ) < τ then F T (X T) else 0)) := by
  have hρw : Tendsto ρ atTop (𝓝[Iic κ] κ) :=
    tendsto_nhdsWithin_iff.mpr ⟨hρ,Eventually.of_forall hρle⟩
  have hpair : Tendsto (fun n => ((ρ n : ℝ),X (ρ n))) atTop (𝓝 ((κ : ℝ),X κ)) :=
    (continuous_subtype_val.tendsto κ |>.comp hρ).prodMk_nhds (hX.tendsto.comp hρw)
  have hpw : Tendsto (fun n => ((ρ n : ℝ),X (ρ n))) atTop
      (𝓝[W] ((κ : ℝ),X κ)) := tendsto_nhdsWithin_iff.mpr ⟨hpair,htrace⟩
  have ht := hF.tendsto.comp hpw
  by_cases hs : (T : WithTop ℝ) < τ
  · simpa only [ite_eq_left hs,hlive hs,uncurry,Function.comp_def] using ht
  · simpa only [ite_eq_right hs,uncurry,Function.comp_def,hzero _ (hdead hs)] using ht

/-- Exact stopped increments and a deterministic start give the actual
stopped-test expectation. This consumes the literal output of local stopped
Itô means, not a martingale or backward-identity hypothesis. -/
lemma stopped_test_mean_of_increment {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → E) (F : ℝ → E → ℝ) (z : E) (ρ : Ω → ℝ≥0)
    (hX0 : ∀ᵐ ω ∂P, X 0 ω = z)
    (hmean : Integrable (fun ω => F (ρ ω) (X (ρ ω) ω) - F 0 (X 0 ω)) P ∧
      (∫ ω, F (ρ ω) (X (ρ ω) ω) - F 0 (X 0 ω) ∂P) = 0) :
    Integrable (fun ω => F (ρ ω) (X (ρ ω) ω)) P ∧
      (∫ ω, F (ρ ω) (X (ρ ω) ω) ∂P) = F 0 z := by
  have h0 : (fun ω => F 0 (X 0 ω)) =ᵐ[P] (fun _ => F 0 z) :=
    hX0.mono fun ω hω => congrArg (F 0) hω
  have hi0 : Integrable (fun ω => F 0 (X 0 ω)) P :=
    (integrable_const (F 0 z)).congr h0.symm
  have his : Integrable (fun ω => F (ρ ω) (X (ρ ω) ω)) P := by
    apply (hmean.1.add hi0).congr
    exact Eventually.of_forall fun ω => sub_add_cancel _ _
  refine ⟨his,?_⟩
  have he := hmean.2
  rw [integral_sub his hi0,integral_congr_ae h0,integral_const] at he
  simpa only [probReal_univ,one_smul,sub_eq_zero] using he

/-- Exhaustion and dominated convergence remove the source cutoffs from
actual stopped means. All boundary and domination inputs remain explicit and
can be discharged independently for each endpoint regime. -/
theorem killed_backward_of_stopped_means {Ω E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → E) (F : ℝ → E → ℝ) (z : E)
    (τ : Ω → WithTop ℝ) (T : ℝ≥0) (κ : Ω → ℝ≥0) (ρ : ℕ → Ω → ℝ≥0)
    (W B : Set (ℝ × E)) (hzero : ∀ p ∈ B, F p.1 p.2 = 0)
    (hX0 : ∀ᵐ ω ∂P, X 0 ω = z)
    (hmean : ∀ n, Integrable (fun ω => F (ρ n ω) (X (ρ n ω) ω) - F 0 (X 0 ω)) P ∧
      (∫ ω, F (ρ n ω) (X (ρ n ω) ω) - F 0 (X 0 ω) ∂P) = 0)
    (hρle : ∀ᵐ ω ∂P, ∀ n, ρ n ω ≤ κ ω)
    (hρ : ∀ᵐ ω ∂P, Tendsto (fun n => ρ n ω) atTop (𝓝 (κ ω)))
    (hX : ∀ᵐ ω ∂P, ContinuousWithinAt (fun s => X s ω) (Iic (κ ω)) (κ ω))
    (htrace : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, (((ρ n ω : ℝ≥0) : ℝ),X (ρ n ω) ω) ∈ W)
    (hF : ∀ᵐ ω ∂P, ContinuousWithinAt (uncurry F) W ((κ ω : ℝ),X (κ ω) ω))
    (hlive : ∀ᵐ ω ∂P, (T : WithTop ℝ) < τ ω → κ ω = T)
    (hdead : ∀ᵐ ω ∂P, ¬(T : WithTop ℝ) < τ ω → ((κ ω : ℝ),X (κ ω) ω) ∈ B)
    (bound : Ω → ℝ) (hboundInt : Integrable bound P)
    (hbound : ∀ n, ∀ᵐ ω ∂P, ‖F (ρ n ω) (X (ρ n ω) ω)‖ ≤ bound ω) :
    Integrable (killedTerminalTest τ (fun s ω => X s.toNNReal ω) (F T) T) P ∧
      (∫ ω, killedTerminalTest τ (fun s ω => X s.toNNReal ω) (F T) T ω ∂P) = F 0 z := by
  have hs (n : ℕ) := stopped_test_mean_of_increment X F z (ρ n) hX0 (hmean n)
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => F (ρ n ω) (X (ρ n ω) ω)) atTop
      (𝓝 (killedTerminalTest τ (fun s ω => X s.toNNReal ω) (F T) T ω)) := by
    filter_upwards [hρle,hρ,hX,htrace,hF,hlive,hdead] with ω hle hρ hX htr hF hl hd
    simpa only [killedTerminalTest,Real.toNNReal_coe] using
      stopped_test_tendsto_killed (fun s => X s ω) F (τ ω) T (κ ω) (fun n => ρ n ω)
        W B hle hρ hX htr hF hl hd hzero
  have hi : Integrable (killedTerminalTest τ (fun s ω => X s.toNNReal ω) (F T) T) P :=
    ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hs n).1.aestronglyMeasurable) hlim,
      hasFiniteIntegral_of_dominated_convergence hboundInt.2 hbound hlim⟩
  have hc := tendsto_integral_of_dominated_convergence bound
    (fun n => (hs n).1.aestronglyMeasurable) hboundInt hbound hlim
  have hconst : (fun n => ∫ ω, F (ρ n ω) (X (ρ n ω) ω) ∂P) = (fun _ => F 0 z) :=
    funext fun n => (hs n).2
  rw [hconst] at hc
  exact ⟨hi,tendsto_nhds_unique hc tendsto_const_nhds⟩

/-- Literal positive-epsilon backward identity, with θ=T+ε and the actual
strict-survival test at time T. The hypotheses are exactly the stopped means,
ambient exhaustion geometry, killed trace and noncircular envelope above. -/
theorem killed_backward_identity_of_stopped_means {Ω E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → E) (Q : ℝ → E → ℝ) (z : E)
    (τ : Ω → WithTop ℝ) (T : ℝ≥0) (ε : ℝ) (_hε : 0 < ε)
    (κ : Ω → ℝ≥0) (ρ : ℕ → Ω → ℝ≥0) (W B : Set (ℝ × E))
    (hzero : ∀ p ∈ B, Q ((T : ℝ)+ε-p.1) p.2 = 0)
    (hX0 : ∀ᵐ ω ∂P, X 0 ω = z)
    (hmean : ∀ n, Integrable (fun ω =>
      Q ((T : ℝ)+ε-ρ n ω) (X (ρ n ω) ω) - Q ((T : ℝ)+ε) (X 0 ω)) P ∧
      (∫ ω, Q ((T : ℝ)+ε-ρ n ω) (X (ρ n ω) ω) - Q ((T : ℝ)+ε) (X 0 ω) ∂P) = 0)
    (hρle : ∀ᵐ ω ∂P, ∀ n, ρ n ω ≤ κ ω)
    (hρ : ∀ᵐ ω ∂P, Tendsto (fun n => ρ n ω) atTop (𝓝 (κ ω)))
    (hX : ∀ᵐ ω ∂P, ContinuousWithinAt (fun s => X s ω) (Iic (κ ω)) (κ ω))
    (htrace : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ((ρ n ω : ℝ),X (ρ n ω) ω) ∈ W)
    (hQ : ∀ᵐ ω ∂P, ContinuousWithinAt
      (fun p : ℝ × E => Q ((T : ℝ)+ε-p.1) p.2) W ((κ ω : ℝ),X (κ ω) ω))
    (hlive : ∀ᵐ ω ∂P, (T : WithTop ℝ) < τ ω → κ ω = T)
    (hdead : ∀ᵐ ω ∂P, ¬(T : WithTop ℝ) < τ ω → ((κ ω : ℝ),X (κ ω) ω) ∈ B)
    (bound : Ω → ℝ) (hboundInt : Integrable bound P)
    (hbound : ∀ n, ∀ᵐ ω ∂P, ‖Q ((T : ℝ)+ε-ρ n ω) (X (ρ n ω) ω)‖ ≤ bound ω) :
    Integrable (killedTerminalTest τ (fun s ω => X s.toNNReal ω) (Q ε) T) P ∧
      Q ((T : ℝ)+ε) z = ∫ ω, killedTerminalTest τ (fun s ω => X s.toNNReal ω) (Q ε) T ω ∂P := by
  have hm : ∀ n, Integrable (fun ω =>
      Q ((T : ℝ)+ε-ρ n ω) (X (ρ n ω) ω) - Q ((T : ℝ)+ε-0) (X 0 ω)) P ∧
      (∫ ω, Q ((T : ℝ)+ε-ρ n ω) (X (ρ n ω) ω) - Q ((T : ℝ)+ε-0) (X 0 ω) ∂P) = 0 := by
    simpa only [sub_zero] using hmean
  have h := killed_backward_of_stopped_means X (fun s x => Q ((T : ℝ)+ε-s) x) z τ T κ ρ
    W B hzero hX0 hm hρle hρ hX htrace hQ hlive hdead bound hboundInt hbound
  simpa only [sub_zero,add_sub_cancel_left] using And.intro h.1 h.2.symm

end InterlacingDiffusions.Stochastic
