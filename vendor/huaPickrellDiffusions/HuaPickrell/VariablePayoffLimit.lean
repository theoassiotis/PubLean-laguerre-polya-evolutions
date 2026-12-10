module

public import HuaPickrell.ScalarGaugeEulerLimit
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! Variable bounded payoff limits against uniformly L²-bounded likelihoods.
The weights may be signed. No stochastic or localization hypothesis is hidden
in the expectation-passage lemma. -/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace HuaPickrell.VariablePayoffLimit

set_option backward.isDefEq.respectTransparency false

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- The almost-everywhere limit inherits the common bound, on one event. -/
lemma ae_bound_of_ae_tendsto {ψ : ℕ → Ω → ℝ} {φ : Ω → ℝ} (M : ℝ≥0)
    (hbound : ∀ m, ∀ᵐ ω ∂μ, ‖ψ m ω‖ ≤ (M : ℝ))
    (hconv : ∀ᵐ ω ∂μ, Tendsto (fun m => ψ m ω) atTop (𝓝 (φ ω))) :
    ∀ᵐ ω ∂μ, ‖φ ω‖ ≤ (M : ℝ) := by
  filter_upwards [ae_all_iff.mpr hbound, hconv] with ω hb hc
  exact le_of_tendsto hc.norm (Eventually.of_forall hb)

/-- Uniform L² control of the weights, convergence in probability of the
weights, and almost-everywhere convergence of uniformly bounded payoffs imply
convergence of the actual signed expectations. -/
theorem integral_variable_bounded_mul_tendsto_of_l2_bound
    (W : ℕ → Ω → ℝ) (V : Ω → ℝ)
    (hW : ∀ m, AEStronglyMeasurable (W m) μ) (C : ℝ≥0)
    (hC : ∀ m, eLpNorm (W m) 2 μ ≤ (C : ℝ≥0∞))
    (hWconv : TendstoInMeasure μ W atTop V)
    (ψ : ℕ → Ω → ℝ) (φ : Ω → ℝ)
    (hψ : ∀ m, AEStronglyMeasurable (ψ m) μ) (M : ℝ≥0)
    (hψbound : ∀ m, ∀ᵐ ω ∂μ, ‖ψ m ω‖ ≤ (M : ℝ))
    (hψconv : ∀ᵐ ω ∂μ, Tendsto (fun m => ψ m ω) atTop (𝓝 (φ ω))) :
    (∀ m, Integrable (fun ω => ψ m ω * W m ω) μ) ∧
    Integrable (fun ω => φ ω * V ω) μ ∧
    Tendsto (fun m => ∫ ω, ψ m ω * W m ω ∂μ) atTop (𝓝 (∫ ω, φ ω * V ω ∂μ)) := by
  obtain ⟨hV, hL1⟩ := ScalarGaugeEulerLimit.l1_limit_of_l2_bound W V hW C hC hWconv
  have hVi : Integrable V μ := hV.integrable (by norm_num)
  have hWi (m) : Integrable (W m) μ :=
    (show MemLp (W m) 2 μ from (hC m).trans_lt (by simp)).integrable (by norm_num)
  have hφ : AEStronglyMeasurable φ μ :=
    aestronglyMeasurable_of_tendsto_ae atTop hψ hψconv
  have hφbound := ae_bound_of_ae_tendsto M hψbound hψconv
  have hmul (a b : Ω → ℝ) (ha : AEStronglyMeasurable a μ) (hb : Integrable b μ)
      (hab : ∀ᵐ ω ∂μ, ‖a ω‖ ≤ (M : ℝ)) : Integrable (fun ω => a ω * b ω) μ := by
    apply (hb.norm.const_mul (M : ℝ)).mono' (ha.mul hb.aestronglyMeasurable)
    filter_upwards [hab] with ω hω
    change ‖a ω * b ω‖ ≤ (M : ℝ) * ‖b ω‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hω (norm_nonneg _)
  have hProd (m) := hmul (ψ m) (W m) (hψ m) (hWi m) (hψbound m)
  have hProdV (m) := hmul (ψ m) V (hψ m) hVi (hψbound m)
  have hLimitProd := hmul φ V hφ hVi hφbound
  let F : ℕ → Ω → ℝ := fun m ω => ψ m ω * (W m ω - V ω)
  have hFi (m) : Integrable (F m) μ :=
    hmul (ψ m) (W m - V) (hψ m) ((hWi m).sub hVi) (hψbound m)
  have hNorm (m) : eLpNorm (F m) 1 μ ≤ (M : ℝ≥0∞) * eLpNorm (W m - V) 1 μ := by
    calc
      _ ≤ eLpNorm ((M : ℝ) • (W m - V)) 1 μ := by
        apply eLpNorm_mono_ae ((hψ m).mul ((hW m).sub hV.aestronglyMeasurable))
        filter_upwards [hψbound m] with ω hω
        simp only [Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, norm_mul,
          Real.norm_of_nonneg M.coe_nonneg]
        exact mul_le_mul_of_nonneg_right hω (norm_nonneg _)
      _ = _ := by
        rw [eLpNorm_const_smul, Real.enorm_eq_ofReal M.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  have hZero : Tendsto (fun m => eLpNorm (F m) 1 μ) atTop (𝓝 0) := by
    have hUpper : Tendsto (fun m => (M : ℝ≥0∞) * eLpNorm (W m - V) 1 μ) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := (M : ℝ≥0∞)) hL1
        (Or.inr (by simp : (M : ℝ≥0∞) ≠ ∞))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper
      (fun _ => bot_le) hNorm
  have hFirst : Tendsto (fun m => ∫ ω, F m ω ∂μ) atTop (𝓝 0) := by
    have hh := tendsto_integral_of_L1' (0 : Ω → ℝ) (Eventually.of_forall hFi)
      (by simpa only [sub_zero] using hZero)
    simpa only [Pi.zero_apply, integral_zero] using hh
  have hSecond : Tendsto (fun m => ∫ ω, ψ m ω * V ω ∂μ) atTop (𝓝 (∫ ω, φ ω * V ω ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun ω => (M : ℝ) * ‖V ω‖)
      (fun m => (hψ m).mul hV.aestronglyMeasurable) (hVi.norm.const_mul (M : ℝ))
    · intro m
      filter_upwards [hψbound m] with ω hω
      change ‖ψ m ω * V ω‖ ≤ (M : ℝ) * ‖V ω‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hω (norm_nonneg _)
    · exact hψconv.mono fun ω hω => hω.mul_const (V ω)
  have hEq (m : ℕ) : (∫ ω, ψ m ω * W m ω ∂μ) =
      (∫ ω, F m ω ∂μ) + ∫ ω, ψ m ω * V ω ∂μ := by
    rw [← integral_add (hFi m) (hProdV m)]
    apply integral_congr_ae
    exact Eventually.of_forall fun ω => by dsimp only [F]; ring
  refine ⟨hProd, hLimitProd, ?_⟩
  simpa only [← hEq, zero_add] using hFirst.add hSecond

/-- Adapter for the exact squared-integral cap produced by finite Euler tilts. -/
theorem integral_variable_bounded_mul_tendsto_of_lintegral_sq
    (W : ℕ → Ω → ℝ) (V : Ω → ℝ)
    (hW : ∀ m, AEStronglyMeasurable (W m) μ) (C : ℝ)
    (hC : ∀ m, (∫⁻ ω, ENNReal.ofReal (W m ω ^ 2) ∂μ) ≤ ENNReal.ofReal C)
    (hWconv : TendstoInMeasure μ W atTop V)
    (ψ : ℕ → Ω → ℝ) (φ : Ω → ℝ)
    (hψ : ∀ m, AEStronglyMeasurable (ψ m) μ) (M : ℝ≥0)
    (hψbound : ∀ m, ∀ᵐ ω ∂μ, ‖ψ m ω‖ ≤ (M : ℝ))
    (hψconv : ∀ᵐ ω ∂μ, Tendsto (fun m => ψ m ω) atTop (𝓝 (φ ω))) :
    (∀ m, Integrable (fun ω => ψ m ω * W m ω) μ) ∧
    Integrable (fun ω => φ ω * V ω) μ ∧
    Tendsto (fun m => ∫ ω, ψ m ω * W m ω ∂μ) atTop (𝓝 (∫ ω, φ ω * V ω ∂μ)) := by
  obtain ⟨K, hK⟩ := ScalarGaugeEulerLimit.l2_bound_of_lintegral_sq W hW C hC
  exact integral_variable_bounded_mul_tendsto_of_l2_bound W V hW K (fun m => (hK m).2)
    hWconv ψ φ hψ M hψbound hψconv

end HuaPickrell.VariablePayoffLimit
