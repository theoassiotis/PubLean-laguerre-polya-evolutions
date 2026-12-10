module

public import InterlacingDiffusions.Analysis.ScalarDiffusionInteriorSDE
public import InterlacingDiffusions.Stochastic.ScalarItoFiniteVariationContinuous
public import LaguerreEvolution.Internal.AdaptedTimePrimitive
public import LaguerreEvolution.Internal.CountableStoppingApproximation
import Mathlib.Tactic

/-! Actual auxiliary semimartingale continuation for scalar compact-exit SDEs.
Only the given integrands are continued, with no original post-exit equation. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic.ScalarStoppedPrefixSDE

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {l u x : ℝ} {T : ℝ≥0}
  (S : ScalarStoppedPrefixSDE P B hB ℱ hBa hind σ b l u x T)

/-- The supplied drift primitive and actual Brownian integral define a genuine
global auxiliary path, without solving the original SDE beyond exit. -/
def auxiliaryPath : ℝ≥0 → Ω → ℝ :=
  fun t ω => x + adaptedTimePrimitive S.drift t ω + S.integral t ω

theorem auxiliaryPath_adapted : StronglyAdapted ℱ S.auxiliaryPath := fun t =>
  (stronglyMeasurable_const.add
    (adaptedTimePrimitive_stronglyAdapted ℱ S.drift S.drift_adapted t)).add (S.integral_adapted t)

theorem auxiliaryPath_continuous : ∀ᵐ ω ∂P, Continuous (fun t => S.auxiliaryPath t ω) := by
  filter_upwards [(adaptedTimePrimitive_spec P S.drift S.drift_continuous).2,
    S.integral_continuous] with ω hd hi
  exact (continuous_const.add hd).add hi

theorem integral_zero : S.integral 0 =ᵐ[P] (fun _ => 0) := by
  obtain ⟨H,hH,hI⟩ := S.integral_terminal 0
  exact hI.trans (ito_terminal_cutoff_zero hB.toIsPreBrownianReal ℱ hBa hind S.noise H hH)

theorem auxiliaryPath_zero : S.auxiliaryPath 0 =ᵐ[P] fun _ => x := by
  filter_upwards [S.integral_zero] with ω hi
  simp only [auxiliaryPath,adaptedTimePrimitive_zero,Pi.zero_apply,hi,add_zero]

/-- One common event carries agreement at every time through the actual exit. -/
theorem auxiliaryPath_prefix : ∀ᵐ ω ∂P, ∀ t, t ≤ scalarInteriorExit S.path l u T ω →
    S.auxiliaryPath t ω = S.path t ω := by
  filter_upwards [(adaptedTimePrimitive_spec P S.drift S.drift_continuous).1,
    S.equation] with ω hd he t ht
  change x + adaptedTimePrimitive S.drift t ω + S.integral t ω = S.path t ω
  rw [hd t]
  exact (he t ht).symm

/-- All auxiliary coordinate residuals have their actual original-integrand
predictable-L² terminal characterizations at every deterministic horizon. -/
theorem auxiliaryPath_terminal (t : ℝ≥0) : ∃ H : predictableL2Closure ℱ P,
    (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand S.noise t ∧
      (fun ω => S.auxiliaryPath t ω - S.auxiliaryPath 0 ω -
        (∫ r in Ioc (0 : ℝ) (t : ℝ), S.drift r.toNNReal ω)) =ᵐ[P]
        itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H := by
  obtain ⟨H,hH,hI⟩ := S.integral_terminal t
  refine ⟨H,hH,?_⟩
  filter_upwards [(adaptedTimePrimitive_spec P S.drift S.drift_continuous).1,
    S.auxiliaryPath_zero,hI] with ω hd h0 hi
  rw [h0]
  dsimp only [auxiliaryPath]
  rw [hd t]
  linarith only [hi]

/-- The auxiliary equation also uses the actual canonical continuous local
integral, when the supplied constructed continuation has a global cap. -/
theorem integral_eq_canonical (C : ℝ≥0)
    (hC : ∀ᵐ ω ∂P, ∀ t, ‖S.noise t ω‖ ≤ (C : ℝ)) :
    ∀ᵐ ω ∂P, ∀ t,
      S.integral t ω = continuousLocalIto hB ℱ hBa hind S.noise
        S.noise_adapted S.noise_continuous t ω := by
  have h := continuousLocalIto_prefix_bounded_agreement hB ℱ hBa hind
    S.noise S.noise_adapted S.noise_continuous S.noise S.noise_adapted
    S.noise_continuous C hC S.integral S.integral_continuous S.integral_terminal
  exact h.mono fun ω hh t => (hh t (fun _ _ => rfl) t le_rfl).symm

/-- The actual scalar exit terminal of a continuous test is integrable,
because the actual stopped state stays in the compact spatial interval. -/
theorem integrable_exit_test (hT : 0 < T) (hlx : l < x) (hxu : x < u)
    (f : ℝ → ℝ) (hf : Continuous f) :
    Integrable (fun ω => f (S.path (scalarInteriorExit S.path l u T ω) ω)) P := by
  have ha := S.adapted.stoppedProcess S.continuous_path S.exit_isStoppingTime
  have heq : (fun ω => stoppedProcess S.path
      (fun ω => (scalarInteriorExit S.path l u T ω : WithTop ℝ≥0)) T ω) =
      (fun ω => S.path (scalarInteriorExit S.path l u T ω) ω) := by
    funext ω
    have hle : (scalarInteriorExit S.path l u T ω : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) :=
      WithTop.coe_le_coe.mpr (boundedClosedExitTime_le (scalarInteriorSensor S.path l u) T ω)
    simp only [stoppedProcess,min_eq_right hle,WithTop.untopA,WithTop.untopD_coe]
  have hm : StronglyMeasurable (fun ω => f (S.path (scalarInteriorExit S.path l u T ω) ω)) := by
    have hh : StronglyMeasurable (fun ω => S.path (scalarInteriorExit S.path l u T ω) ω) := by
      rw [← heq]
      exact (ha T).mono (ℱ.le T)
    exact hf.comp_stronglyMeasurable hh
  obtain ⟨D,hD⟩ := (isCompact_Icc : IsCompact (Icc l u)).exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hm.aestronglyMeasurable D (Eventually.of_forall fun ω =>
    hD _ (S.prefix_bounds hT hlx hxu ω le_rfl))

end InterlacingDiffusions.Stochastic.ScalarStoppedPrefixSDE
