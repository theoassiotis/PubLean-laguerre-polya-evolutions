module

public import InterlacingDiffusions.Stochastic.OneWallGlobalExistence
public import InterlacingDiffusions.Stochastic.YamadaWatanabeGeneral

/-! Paper normalization on the real state domain: sigma = sqrt(2a), with
(YW) stated for sqrt(a). The drift growth condition is derived from its
Lipschitz hypothesis. No diffusion-kernel or endpoint-law claim is made. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace InterlacingDiffusions.Stochastic

/-- The linear-growth bound on the drift follows from its Lipschitz bound. -/
theorem lipschitz_drift_linearGrowth {b : ℝ → ℝ} {L : ℝ≥0}
    (hb : LipschitzWith L b) (x : ℝ) :
    ‖b x‖ ≤ (‖b 0‖ + (L : ℝ)) * (1 + |x|) := by
  have h := hb.dist_le_mul x 0
  simp only [Real.dist_eq, sub_zero] at h
  have hn := norm_add_le (b x - b 0) (b 0)
  rw [sub_add_cancel] at hn
  simp only [Real.norm_eq_abs] at hn ⊢
  nlinarith [L.coe_nonneg, mul_nonneg (abs_nonneg (b 0)) (abs_nonneg x)]

/-- Exact square of the paper's noise coefficient, on its nonnegative domain. -/
theorem sqrt_two_sde_noise_sq {a : ℝ → ℝ} (ha : ∀ x, 0 ≤ a x) (x : ℝ) :
    (Real.sqrt (2 * a x)) ^ 2 = 2 * a x :=
  Real.sq_sqrt (mul_nonneg (by norm_num) (ha x))

/-- Global lower-wall existence in the paper's real-state-domain normalization.
The printed modulus/growth hypotheses concern sqrt(a); the actual SDE uses
sqrt(2a). Drift growth is derived, not imposed as an extra source hypothesis. -/
theorem exists_sqrt_two_lower_wall_global {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (a b : ℝ → ℝ) (ha : Continuous a) (_ha_nonneg : ∀ x, 0 ≤ a x)
    (Lb M Csqrt : ℝ≥0) (hb : LipschitzWith Lb b)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hmodulus : ∀ x y : ℝ, x ≠ y →
      |Real.sqrt (a x) - Real.sqrt (a y)|^2 ≤ ρ |x-y|)
    (hgrowth : ∀ x, ‖Real.sqrt (a x)‖ ≤ (Csqrt : ℝ) * (1 + |x|))
    (ξ : Ω → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ)
    (l : Ω → C(ℝ≥0, ℝ)) (hl : Adapted ℱ (fun t ω => l ω t))
    (hinit : ∀ ω, l ω 0 ≤ ξ ω)
    (hl0 : ∀ ω, ‖l ω 0‖ ≤ (M : ℝ)) (hξ0 : ∀ ω, ‖ξ ω‖ ≤ (M : ℝ)) :
    Nonempty (OneLowerWallGlobalSolution P B hB ℱ hBa hind
      (fun x => Real.sqrt (2 * a x)) b ξ l) := by
  let Cb : ℝ≥0 := ⟨‖b 0‖ + (Lb : ℝ), add_nonneg (norm_nonneg _) Lb.coe_nonneg⟩
  let Cσ : ℝ≥0 := ⟨Real.sqrt 2 * (Csqrt : ℝ),
    mul_nonneg (Real.sqrt_nonneg _) Csqrt.coe_nonneg⟩
  have hσc : Continuous (fun x => Real.sqrt (2 * a x)) :=
    Real.continuous_sqrt.comp (continuous_const.mul ha)
  have hn : ∀ x y : ℝ, x ≠ y →
      (Real.sqrt (2*a x) - Real.sqrt (2*a y))^2 ≤ (2 : ℝ≥0) * ρ |x-y| := by
    intro x y hxy
    apply sqrt_two_noise_bound (D₀ := Set.univ) ?_ x (mem_univ x) y (mem_univ y) hxy
    intro u _ v _ huv
    simpa only [sq_abs] using hmodulus u v huv
  have hσg : ∀ x, ‖Real.sqrt (2*a x)‖ ≤ (Cσ : ℝ) * (1 + |x|) := by
    intro x
    have he : ‖Real.sqrt (2*a x)‖ = Real.sqrt 2 * ‖Real.sqrt (a x)‖ := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), norm_mul,
        Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2)]
    rw [he]
    calc
      _ ≤ Real.sqrt 2 * ((Csqrt : ℝ) * (1 + |x|)) :=
        mul_le_mul_of_nonneg_left (hgrowth x) (Real.sqrt_nonneg _)
      _ = _ := by change _ = (Real.sqrt 2 * (Csqrt : ℝ)) * (1 + |x|); ring
  exact exists_oneLowerWallGlobalSolution hB ℱ hBa hind hnull b _ Lb M Cb Cσ hb hσc
    hρ 2 hn (fun x => lipschitz_drift_linearGrowth hb x) hσg ξ hξa l hl hinit hl0 hξ0

end InterlacingDiffusions.Stochastic
