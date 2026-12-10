module

public import LaguerreEvolution.Internal.MeanSquareIntegralBounds
public import LaguerreEvolution.Internal.BrownianTaylorRemainderLimit
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! Actual real L² limits and quantitative mean-square tails from geometric
successive differences. No limit or Cauchy premise is assumed. -/

public section

open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma mean_square_geometric_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : ℕ → Ω → ℝ) (hX : ∀ n, MemLp (X n) 2 P) (A : ℝ) (hA : 0 ≤ A)
    (hstep : ∀ n, (∫ ω, (X (n + 1) ω - X n ω) ^ 2 ∂P) ≤ A * (1 / 4 : ℝ) ^ n) :
    ∃ Z : Ω → ℝ, MemLp Z 2 P ∧
      Tendsto (fun n => ∫ ω, (X n ω - Z ω) ^ 2 ∂P) atTop (𝓝 0) ∧
      ∀ n, (∫ ω, (X n ω - Z ω) ^ 2 ∂P) ≤ 4 * A * (1 / 4 : ℝ) ^ n := by
  let S := fun n => (hX n).toLp (X n)
  have henergy (n) (G : Ω →₂[P] ℝ) : ‖S n - G‖ ^ 2 = ∫ ω, (X n ω - G ω) ^ 2 ∂P := by
    rw [realL2_norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (S n) G, (hX n).coeFn_toLp] with ω hs hx
    change S n ω = X n ω at hx
    simp only [Pi.sub_apply] at hs
    rw [hx] at hs
    exact congrArg (fun z : ℝ => z ^ 2) hs
  have hpow (n : ℕ) : ((1 / 2 : ℝ) ^ n) ^ 2 = (1 / 4 : ℝ) ^ n := by
    rw [← pow_mul, Nat.mul_comm n 2, pow_mul]
    norm_num
  have hdist (n) : dist (S n) (S (n + 1)) ≤ Real.sqrt A * (1 / 2 : ℝ) ^ n := by
    rw [dist_eq_norm]
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (by positivity))).mp
    rw [mul_pow, Real.sq_sqrt hA, hpow]
    have he : ‖S n - S (n + 1)‖ ^ 2 = ∫ ω, (X (n + 1) ω - X n ω) ^ 2 ∂P := by
      rw [henergy]
      apply integral_congr_ae
      filter_upwards [(hX (n + 1)).coeFn_toLp] with ω hx
      rw [hx]
      ring
    rw [he]
    exact hstep n
  have hc : CauchySeq S := cauchySeq_of_le_geometric (1 / 2 : ℝ) (Real.sqrt A) (by norm_num) hdist
  obtain ⟨Z, hZ⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨Z, Lp.memLp Z, ?_, ?_⟩
  · have hn := (tendsto_iff_norm_sub_tendsto_zero.mp hZ).pow 2
    simpa only [henergy, zero_pow (by decide : 2 ≠ 0)] using hn
  · intro n
    have hd := dist_le_of_le_geometric_of_tendsto (1 / 2 : ℝ) (Real.sqrt A) (by norm_num) hdist hZ n
    rw [dist_eq_norm] at hd
    have hs := pow_le_pow_left₀ (norm_nonneg _) hd 2
    rw [henergy] at hs
    calc
      _ ≤ (Real.sqrt A * (1 / 2 : ℝ) ^ n / (1 - 1 / 2 : ℝ)) ^ 2 := hs
      _ = _ := by rw [div_pow, mul_pow, Real.sq_sqrt hA, hpow]; ring

set_option backward.isDefEq.respectTransparency false in
lemma mean_square_geometric_limit_stronglyMeasurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (m : MeasurableSpace Ω)
    (X : ℕ → Ω → ℝ) (hXm : ∀ n, StronglyMeasurable[m] (X n))
    (hX : ∀ n, MemLp (X n) 2 P) (A : ℝ) (hA : 0 ≤ A)
    (hstep : ∀ n, (∫ ω, (X (n + 1) ω - X n ω) ^ 2 ∂P) ≤ A * (1 / 4 : ℝ) ^ n) :
    ∃ Z : Ω → ℝ, StronglyMeasurable[m] Z ∧ MemLp Z 2 P ∧
      Tendsto (fun n => ∫ ω, (X n ω - Z ω) ^ 2 ∂P) atTop (𝓝 0) ∧
      ∀ n, (∫ ω, (X n ω - Z ω) ^ 2 ∂P) ≤ 4 * A * (1 / 4 : ℝ) ^ n := by
  obtain ⟨Z, hZ2, hlim, hbound⟩ := @mean_square_geometric_limit Ω mΩ P X hX A hA hstep
  have hm := @real_tendstoInMeasure_of_mean_square_tendsto Ω mΩ P X Z
    (fun n => (hX n).sub hZ2) hlim
  obtain ⟨ns, _, hae⟩ := hm.exists_seq_tendsto_ae
  let W := fun ω => limsup (fun n => X (ns n) ω) atTop
  have hWm : StronglyMeasurable[m] W := (Measurable.limsup (fun n => (hXm (ns n)).measurable)).stronglyMeasurable
  have hWZ : W =ᵐ[P] Z := hae.mono fun _ h => h.limsup_eq
  have hW2 : MemLp W 2 P := (memLp_congr_ae hWZ).mpr hZ2
  have heq (n) : (∫ ω, (X n ω - W ω) ^ 2 ∂P) = ∫ ω, (X n ω - Z ω) ^ 2 ∂P :=
    integral_congr_ae (hWZ.mono fun ω h => by change (X n ω - W ω) ^ 2 = (X n ω - Z ω) ^ 2; rw [h])
  exact ⟨W, hWm, hW2, by simpa only [heq] using hlim, fun n => by rw [heq]; exact hbound n⟩

end LaguerreGeneral.Internal
