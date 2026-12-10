module

public import HuaPickrell.EulerHistoryLaw
public import HuaPickrell.VariablePayoffLimit
import Mathlib.Tactic

/-! Signed terminal-and-history gauge expectations from finite Gaussian Euler
laws. Convergence of the actual likelihood weights remains an explicit input;
there is no unrestricted path-space change-of-measure assertion. -/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Topology BoundedContinuousFunction

namespace HuaPickrell.EulerGaugeHistoryLaw
open EulerPathTests EulerHistoryLaw VectorEulerTilt

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

noncomputable def pathPayoff (ε R a : ℝ) (f : AdditiveEuler.Row n →ᵇ ℝ)
    (X : Time → Ω → AdditiveEuler.Row n) (T : Time) (ω : Ω) : ℝ :=
  historyCutoff ε R a (pathSummary (fun t => X t ω) T) * f (X T ω)

/-- A bounded Lipschitz target drift, its free reference solution, and a
likelihood limit in probability give the actual signed compact-history gauge
expectation, with both sides absolutely integrable. -/
theorem terminal_history_gauge_expectation
    (D : BrownianBasis n Ω μ) (b : AdditiveEuler.Row n → AdditiveEuler.Row n)
    {L : ℝ≥0} (hb : LipschitzWith L b) {B : ℝ} (hbound : ∀ z i, |b z i| ≤ B)
    (x : AdditiveEuler.Row n) (X₀ X₁ : Time → Ω → AdditiveEuler.Row n)
    (hX₀ : IsAmbientAdditiveSolution D (fun _ _ => 0) x X₀)
    (hX₁ : IsAmbientAdditiveSolution D (fun i z => b z i) x X₁)
    (T : Time) (hT : 0 < T) (ε R a : ℝ) (f : AdditiveEuler.Row n →ᵇ ℝ)
    (W : Ω → ℝ)
    (hW : TendstoInMeasure μ (fun m => realChainLikelihood (fun _ : AdditiveEuler.Row n => 0) b D
      (uniformStep T m) x (m + 1)) atTop W) :
    Integrable (pathPayoff ε R a f X₁ T) μ ∧
      Integrable (fun ω => W ω * pathPayoff ε R a f X₀ T ω) μ ∧
      (∫ ω, pathPayoff ε R a f X₁ T ω ∂μ) =
        ∫ ω, W ω * pathPayoff ε R a f X₀ T ω ∂μ := by
  let b₀ : AdditiveEuler.Row n → AdditiveEuler.Row n := fun _ => 0
  have hb₀ : Measurable b₀ := measurable_const
  have hb₁ : Measurable b := hb.continuous.measurable
  have hLip₀ : LipschitzWith 0 b₀ := by
    apply LipschitzWith.of_dist_le_mul
    intro z y
    simp [b₀]
  let w : ℕ → Ω → ℝ := fun m => realChainLikelihood b₀ b D (uniformStep T m) x (m + 1)
  let ψ : ℕ → Ω → ℝ := fun m ω => historyPayoff ε R a f m
    (historyChain b₀ D (uniformStep T m) x (m + 1) ω)
  let η : ℕ → Ω → ℝ := fun m ω => historyPayoff ε R a f m
    (historyChain b D (uniformStep T m) x (m + 1) ω)
  let M : ℝ≥0 := ⟨‖f‖, norm_nonneg _⟩
  have hstep (m : ℕ) : 0 < uniformStep T m := by
    unfold uniformStep
    exact div_pos hT (by positivity)
  have hmesh (m : ℕ) : ((m + 1 : ℕ) : ℝ) * (uniformStep T m : ℝ) = (T : ℝ) := by
    unfold uniformStep
    push_cast
    field_simp
  have hw (m : ℕ) : AEStronglyMeasurable (w m) μ :=
    (((measurable_chainLikelihood_at hb₀ hb₁ D (uniformStep T m) x (m + 1)).mono
      (D.filtration.le _) le_rfl).ennreal_toReal).aestronglyMeasurable
  have hψ (m : ℕ) : AEStronglyMeasurable (ψ m) μ :=
    ((continuous_historyPayoff ε R a f m).measurable.comp
      ((measurable_historyChain_at hb₀ D (uniformStep T m) x (m + 1)).mono
        (D.filtration.le _) le_rfl)).aestronglyMeasurable
  have hη (m : ℕ) : AEStronglyMeasurable (η m) μ :=
    ((continuous_historyPayoff ε R a f m).measurable.comp
      ((measurable_historyChain_at hb₁ D (uniformStep T m) x (m + 1)).mono
        (D.filtration.le _) le_rfl)).aestronglyMeasurable
  have hψbound (m : ℕ) : ∀ᵐ ω ∂μ, ‖ψ m ω‖ ≤ (M : ℝ) :=
    Eventually.of_forall fun ω => historyPayoff_abs_le ε R a f m _
  have hηbound (m : ℕ) : ∀ᵐ ω ∂μ, ‖η m ω‖ ≤ (M : ℝ) :=
    Eventually.of_forall fun ω => historyPayoff_abs_le ε R a f m _
  have hψconv : ∀ᵐ ω ∂μ, Tendsto (fun m => ψ m ω) atTop (𝓝 (pathPayoff ε R a f X₀ T ω)) :=
    ae_historyPayoff_tendsto D b₀ hLip₀ x X₀ hX₀ T ε R a f
  have hηconv : ∀ᵐ ω ∂μ, Tendsto (fun m => η m ω) atTop (𝓝 (pathPayoff ε R a f X₁ T ω)) :=
    ae_historyPayoff_tendsto D b hb x X₁ hX₁ T ε R a f
  let K : ℝ := Real.exp ((T : ℝ) * ((n : ℝ) * B ^ 2) / 2)
  have hL2 (m : ℕ) : (∫⁻ ω, ENNReal.ofReal (w m ω ^ 2) ∂μ) ≤ ENNReal.ofReal K := by
    dsimp only [w]
    simp_rw [ofReal_realChainLikelihood_sq]
    have hh := lintegral_chainLikelihood_sq_le_coordinateBound hb₀ hb₁ D
      (uniformStep T m) (hstep m) x (B := B)
      (fun z i => by simpa only [b₀, Pi.zero_apply, sub_zero] using hbound z i) (m + 1)
    simpa only [hmesh m] using hh
  obtain ⟨_, hFreeInt, hFreeLim⟩ :=
    VariablePayoffLimit.integral_variable_bounded_mul_tendsto_of_lintegral_sq
      w W hw K hL2 hW ψ (pathPayoff ε R a f X₀ T) hψ M hψbound hψconv
  have hTargetMeas : AEStronglyMeasurable (pathPayoff ε R a f X₁ T) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop hη hηconv
  have hTargetBound := VariablePayoffLimit.ae_bound_of_ae_tendsto M hηbound hηconv
  have hTargetInt : Integrable (pathPayoff ε R a f X₁ T) μ :=
    (integrable_const (M : ℝ)).mono' hTargetMeas hTargetBound
  have hTargetLim : Tendsto (fun m => ∫ ω, η m ω ∂μ) atTop
      (𝓝 (∫ ω, pathPayoff ε R a f X₁ T ω ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => (M : ℝ)) hη (integrable_const _)
      hηbound hηconv
  have hEq (m : ℕ) : (∫ ω, ψ m ω * w m ω ∂μ) = ∫ ω, η m ω ∂μ := by
    calc
      _ = ∫ ω, realChainLikelihood b₀ b D (uniformStep T m) x (m + 1) ω *
          historyPayoff ε R a f m (historyChain b₀ D (uniformStep T m) x (m + 1) ω) ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun ω => mul_comm _ _
      _ = _ := integral_realChainLikelihood_history hb₀ hb₁ D (uniformStep T m) (hstep m) x (m + 1)
        (historyPayoff ε R a f m) (continuous_historyPayoff ε R a f m).measurable
  have hEqLimits := tendsto_nhds_unique hTargetLim
    (hFreeLim.congr' (Eventually.of_forall hEq))
  refine ⟨hTargetInt, hFreeInt.congr (Eventually.of_forall fun ω => mul_comm _ _), ?_⟩
  calc
    _ = ∫ ω, pathPayoff ε R a f X₀ T ω * W ω ∂μ := hEqLimits
    _ = _ := integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)

end HuaPickrell.EulerGaugeHistoryLaw
