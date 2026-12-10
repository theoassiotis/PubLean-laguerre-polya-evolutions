module

public import InterlacingDiffusions.Stochastic.OneWallGrowth
public import InterlacingDiffusions.Stochastic.OneWallGrowthEnergy
public import LaguerreEvolution.Internal.ItoCutoffEnergy
public import LaguerreEvolution.Internal.IntegralGronwallBound
import Mathlib.Tactic

/-! Actual reflected-prefix L² estimates with continuous coefficients of linear
growth. The input is a supplied bounded localized solution and actual Itô
characterization. Neither a moment estimate nor a nonexplosion conclusion is a
premise. The artificial upper wall does not enter the estimated constants. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- A genuine common L² envelope for a bounded reflected prefix. Its bound is
in terms of actual state moments, with constants independent of K and R. -/
theorem one_wall_bounded_prefix_L2_envelope {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (b σ : ℝ → ℝ) (Cb Cσ K A : ℝ≥0) (hb : Continuous b) (hσ : Continuous σ)
    (hbg : ∀ x, ‖b x‖ ≤ (Cb : ℝ) * (1 + |x|))
    (hσg : ∀ x, ‖σ x‖ ≤ (Cσ : ℝ) * (1 + |x|))
    (ξ : Ω → ℝ) (Z L : Ω → C(ℝ≥0, ℝ)) (R : ℝ)
    (S : ∀ ω, Reflection.TwoWallSolution (Z ω) (L ω) (ContinuousMap.const ℝ≥0 R))
    (X I : ℝ≥0 → Ω → ℝ) (hX : ∀ t ω, X t ω = (S ω).path t)
    (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hXb : ∀ᵐ ω ∂P, ∀ t, ‖X t ω‖ ≤ (K : ℝ))
    (hIm : Martingale I ℱ P) (hI2 : ∀ t, MemLp (I t) 2 P)
    (hIc : ∀ᵐ ω ∂P, Continuous (fun t => I t ω))
    (T : ℝ≥0)
    (hH : ∀ t, t ≤ T → ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun s ω => σ (X s ω)) t ∧
      I t =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind H)
    (hZ : ∀ᵐ ω ∂P, ∀ t, t ≤ T → (Z ω) t = ξ ω +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b (X r.toNNReal ω)) + I t ω)
    (hAR : (A : ℝ) ≤ R)
    (hcap : ∀ᵐ ω ∂P, (L ω) 0 ≤ ξ ω ∧ |ξ ω| ≤ (A : ℝ) ∧
      ∀ t ≤ T, |(L ω) t| ≤ (A : ℝ)) :
    ∃ U : Ω → ℝ, MemLp U 2 P ∧
      (∀ᵐ ω ∂P, 0 ≤ U ω ∧ ∀ t ≤ T, ‖X t ω‖ ≤ U ω) ∧
      (∫ ω, (U ω)^2 ∂P) ≤ 2 * (A : ℝ)^2 +
        (32 * (Cb : ℝ)^2 * T + 128 * (Cσ : ℝ)^2) *
          ((T : ℝ) + ∫ r in Ioc (0 : ℝ) (T : ℝ), ∫ ω, (X r.toNNReal ω)^2 ∂P) := by
  let V := adaptedTimePrimitive (fun t ω => ‖b (X t ω)‖) T
  obtain ⟨hV2, hVe, hVp⟩ := bounded_linear_growth_drift_variation
    ℱ b Cb K hb hbg X hXa hXc hXb T
  change MemLp V 2 P at hV2
  change (∫ ω, (V ω)^2 ∂P) ≤ _ at hVe
  change (∀ᵐ ω ∂P, 0 ≤ V ω ∧ ∀ t ≤ T,
    ‖∫ r in Ioc (0 : ℝ) (t : ℝ), b (X r.toNNReal ω)‖ ≤ V ω) at hVp
  obtain ⟨W, _, hW2, hW0, hWp, hWe⟩ :=
    InterlacingDiffusions.exists_L2_maximal_dominator ℱ I hIm hI2 hIc T
  obtain ⟨H, hHwin, hHI⟩ := hH T le_rfl
  have hIe : (∫ ω, (I T ω)^2 ∂P) =
      ∫ r in Ioc (0 : ℝ) (T : ℝ), ∫ ω, (σ (X r.toNNReal ω))^2 ∂P := by
    rw [integral_congr_ae (hHI.mono fun _ h => congrArg (fun x : ℝ => x^2) h)]
    exact ito_terminal_cutoff_energy_time hB ℱ hBa hind _ T H hHwin
  have hσe := (bounded_linear_growth_time_energy ℱ σ Cσ K hσ hσg X hXa hXc hXb T).2.2
  have hWcap : (∫ ω, (W ω)^2 ∂P) ≤ 8 * (Cσ : ℝ)^2 *
      ((T : ℝ) + ∫ r in Ioc (0 : ℝ) (T : ℝ), ∫ ω, (X r.toNNReal ω)^2 ∂P) := by
    rw [hIe] at hWe
    linarith only [hWe, hσe]
  let U := fun ω => (A : ℝ) + 2 * (V ω + W ω)
  have hU2 : MemLp U 2 P := (memLp_const (A : ℝ)).add ((hV2.add hW2).const_mul 2)
  refine ⟨U, hU2, ?_, ?_⟩
  · filter_upwards [hVp, hWp, hZ, hcap] with ω hv hw hz hcapω
    refine ⟨add_nonneg A.coe_nonneg (mul_nonneg (by norm_num) (add_nonneg hv.1 (hW0 ω))), ?_⟩
    intro t ht
    have hin (s : ℝ≥0) (hs : s ≤ T) : |(Z ω) s - ξ ω| ≤ V ω + W ω := by
      rw [hz s hs]
      have heq : ξ ω + (∫ r in Ioc (0 : ℝ) (s : ℝ), b (X r.toNNReal ω)) + I s ω - ξ ω =
          (∫ r in Ioc (0 : ℝ) (s : ℝ), b (X r.toNNReal ω)) + I s ω := by ring
      rw [heq]
      exact (abs_add_le _ _).trans (add_le_add (by simpa only [Real.norm_eq_abs] using hv.2 s hs)
        (by simpa only [Real.norm_eq_abs] using hw s hs))
    have hp := (S ω).abs_le_const_reference R (ξ ω) T hcapω.1 hcapω.2.1
      hcapω.2.2 hAR (add_nonneg hv.1 (hW0 ω)) hin t ht
    rw [Real.norm_eq_abs, hX]
    exact hp
  · have hi : Integrable (fun ω => 2 * (A : ℝ)^2 + 16 * (V ω)^2 + 16 * (W ω)^2) P :=
      ((integrable_const _).add (hV2.integrable_sq.const_mul 16)).add (hW2.integrable_sq.const_mul 16)
    calc
      _ ≤ ∫ ω, 2 * (A : ℝ)^2 + 16 * (V ω)^2 + 16 * (W ω)^2 ∂P := by
        apply integral_mono hU2.integrable_sq hi
        intro ω
        dsimp [U]
        nlinarith only [sq_nonneg ((A : ℝ) - 2 * (V ω + W ω)), sq_nonneg (V ω - W ω)]
      _ = 2 * (A : ℝ)^2 + 16 * (∫ ω, (V ω)^2 ∂P) + 16 * (∫ ω, (W ω)^2 ∂P) := by
        rw [integral_add (f := fun ω => 2 * (A : ℝ)^2 + 16 * (V ω)^2)
          (g := fun ω => 16 * (W ω)^2)
          ((integrable_const _).add (hV2.integrable_sq.const_mul 16))
          (hW2.integrable_sq.const_mul 16),
          integral_add (f := fun _ : Ω => 2 * (A : ℝ)^2)
          (g := fun ω => 16 * (V ω)^2) (integrable_const _)
          (hV2.integrable_sq.const_mul 16), integral_const_mul, integral_const_mul]
        simp [integral_const_mul]
      _ ≤ _ := by dsimp [V] at *; nlinarith only [hVe, hWcap]

end InterlacingDiffusions.Stochastic
