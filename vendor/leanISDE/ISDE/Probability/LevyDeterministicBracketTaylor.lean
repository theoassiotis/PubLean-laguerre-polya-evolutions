import ISDE.Probability.LevyDeterministicBracketMesh
import LaguerreEvolution.Internal.TaylorMeshPathLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The expected Taylor remainder on a deterministic mesh tends to zero.
The quadratic sum is controlled by endpoint squares and the self-weighted
martingale sum, so no fourth moment or Brownian representation is required. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ISDE

open LaguerreGeneral.Internal

/-- The uniform Itô mesh over the interval `[s,t]`, with `n+1` pieces. -/
noncomputable def shiftedUniformItoTime (s t : ℝ≥0) (n j : ℕ) : ℝ≥0 :=
  s + uniformItoTime (t - s) n j

theorem shiftedUniformItoTime_mono (s t : ℝ≥0) (n : ℕ) :
    Monotone (shiftedUniformItoTime s t n) :=
  fun _ _ h => add_le_add_right (uniformItoTime_mono (t - s) n h) s

@[simp] theorem shiftedUniformItoTime_zero (s t : ℝ≥0) (n : ℕ) :
    shiftedUniformItoTime s t n 0 = s := by simp [shiftedUniformItoTime, uniformItoTime_zero]

@[simp] theorem shiftedUniformItoTime_last {s t : ℝ≥0} (hst : s ≤ t) (n : ℕ) :
    shiftedUniformItoTime s t n (n+1) = t := by
  rw [shiftedUniformItoTime, uniformItoTime_last, add_comm, tsub_add_cancel_of_le hst]

theorem shiftedUniformItoTime_increment (s t : ℝ≥0) (n j : ℕ) :
    ((shiftedUniformItoTime s t n (j+1) : ℝ≥0) : ℝ) -
      (shiftedUniformItoTime s t n j : ℝ) = ((t - s : ℝ≥0) : ℝ) / (n + 1) := by
  simp only [shiftedUniformItoTime, NNReal.coe_add, uniformItoTime_next]
  ring

private theorem norm_taylorRemainder_le_of_derivative_oscillation
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (x y C : ℝ)
    (h : ∀ z ∈ uIoo x y, ‖iteratedDeriv 2 f z - iteratedDeriv 2 f x‖ ≤ 2*C) :
    ‖secondOrderTaylorRemainder f x y‖ ≤ C * (y-x)^2 := by
  by_cases he : x = y
  · subst y
    simp [secondOrderTaylorRemainder_self]
  obtain ⟨z, hz, hmean⟩ := taylor_second_order_mean f hf x y he
  have hr : secondOrderTaylorRemainder f x y =
      (iteratedDeriv 2 f z - iteratedDeriv 2 f x) / 2 * (y - x) ^ 2 := by
    unfold secondOrderTaylorRemainder
    rw [hmean]
    ring
  rw [hr, norm_mul, norm_div, Real.norm_of_nonneg (sq_nonneg _), Real.norm_ofNat]
  exact mul_le_mul_of_nonneg_right (by linarith only [h z hz]) (sq_nonneg _)

section Taylor

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- The expectation of the sum of absolute second-order Taylor remainders
on a uniform mesh goes to zero for a continuous martingale with deterministic
linear bracket and a test function with bounded, uniformly continuous
second derivative. -/
theorem tendsto_integral_absTaylorRemainder_of_deterministicBracket
    (ℱ : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ) (hM : Martingale M ℱ P)
    (hMc : ∀ᵐ w ∂P, Continuous (fun t => M t w)) (q : ℝ≥0)
    (hSquare : Martingale (fun t w => M t w ^ 2 - (q : ℝ) * (t : ℝ)) ℱ P)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (C : ℝ≥0)
    (hfb : ∀ x, ‖iteratedDeriv 2 f x‖ ≤ (C : ℝ))
    (hfu : UniformContinuous (iteratedDeriv 2 f))
    {s t : ℝ≥0} (hst : s ≤ t) :
    Tendsto (fun n => ∫ w, ∑ j ∈ Finset.range (n+1),
        ‖secondOrderTaylorRemainder f (M (shiftedUniformItoTime s t n j) w)
          (M (shiftedUniformItoTime s t n (j+1)) w)‖ ∂P) atTop (𝓝 0) := by
  let u := shiftedUniformItoTime s t
  let X (n j : ℕ) (w : Ω) := M (u n j) w
  let Q (n : ℕ) (w : Ω) := ∑ j ∈ Finset.range (n+1), (X n (j+1) w - X n j w)^2
  let S (n : ℕ) := martingaleMeshIntegral M (u n) (fun j => M (u n j)) (n+1)
  let D : ℝ := (q : ℝ) * ((t : ℝ) - (s : ℝ)) * ∫ w, M t w ^ 2 ∂P
  let E (w : Ω) := |M t w ^ 2 - M s w ^ 2|
  let R (n : ℕ) (w : Ω) := ∑ j ∈ Finset.range (n+1),
    ‖secondOrderTaylorRemainder f (X n j w) (X n (j+1) w)‖
  let ρ (n : ℕ) (w : Ω) := R n w / Q n w
  have h₂ := memLp_of_deterministicBracket ℱ M q hSquare hM
  have hXa (n j : ℕ) : AEStronglyMeasurable (X n j) P := (hM.integrable (u n j)).aestronglyMeasurable
  have hQa (n : ℕ) : AEStronglyMeasurable (Q n) P :=
    Finset.aestronglyMeasurable_fun_sum _ fun j _ => ((hXa n (j+1)).sub (hXa n j)).pow 2
  have hSa (n : ℕ) : AEStronglyMeasurable (S n) P :=
    Finset.aestronglyMeasurable_fun_sum _ fun j _ => (hXa n j).mul ((hXa n (j+1)).sub (hXa n j))
  have hRa (n : ℕ) : AEStronglyMeasurable (R n) P := by
    apply Finset.aestronglyMeasurable_fun_sum
    intro j _
    apply AEStronglyMeasurable.norm
    dsimp only [secondOrderTaylorRemainder]
    have h1 := hf.continuous_deriv (by norm_num)
    have h2 := hf.continuous_iteratedDeriv' 2
    simp only [div_eq_mul_inv]
    exact (((hf.continuous.comp_aestronglyMeasurable (hXa n (j+1))).sub
      (hf.continuous.comp_aestronglyMeasurable (hXa n j))).sub
      ((h1.comp_aestronglyMeasurable (hXa n j)).mul ((hXa n (j+1)).sub (hXa n j)))).sub
      (((h2.comp_aestronglyMeasurable (hXa n j)).mul aestronglyMeasurable_const).mul
        (((hXa n (j+1)).sub (hXa n j)).pow 2))
  have hρa (n : ℕ) : AEStronglyMeasurable (ρ n) P :=
    ((hRa n).aemeasurable.div (hQa n).aemeasurable).aestronglyMeasurable
  have hQ0 (n : ℕ) (w : Ω) : 0 ≤ Q n w := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hR0 (n : ℕ) (w : Ω) : 0 ≤ R n w := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hρ0 (n : ℕ) (w : Ω) : 0 ≤ ρ n w := div_nonneg (hR0 n w) (hQ0 n w)
  have hρ_le_of_le (n : ℕ) (w : Ω) {a : ℝ} (ha : 0 ≤ a)
      (h : R n w ≤ a * Q n w) : ρ n w ≤ a := by
    by_cases hzero : Q n w = 0
    · simpa only [ρ, hzero, div_zero] using ha
    · exact (div_le_iff₀ (lt_of_le_of_ne (hQ0 n w) (Ne.symm hzero))).mpr h
  have hR_le (n : ℕ) (w : Ω) : R n w ≤ (C : ℝ) * Q n w := by
    dsimp only [R,Q]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    apply norm_taylorRemainder_le_of_derivative_oscillation f hf
    intro z _
    exact (norm_sub_le _ _).trans (by linarith only [hfb z, hfb (X n j w)])
  have hρ_le (n : ℕ) (w : Ω) : ρ n w ≤ (C : ℝ) := hρ_le_of_le n w C.coe_nonneg (hR_le n w)
  have hR_eq (n : ℕ) (w : Ω) : R n w = ρ n w * Q n w := by
    by_cases hn : Q n w = 0
    · simp only [hn, mul_zero]
      exact le_antisymm (by simpa only [hn,mul_zero] using hR_le n w) (hR0 n w)
    · exact (div_mul_cancel₀ _ hn).symm
  have hρlim : ∀ᵐ w ∂P, Tendsto (fun n => ρ n w) atTop (𝓝 0) := by
    filter_upwards [hMc] with w hw
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ,hδ,hosc⟩ := Metric.uniformContinuous_iff.mp hfu ε hε
    have hm := uniformPathIncrements_eventually_small (fun r w => M (s+r) w) (t-s) w
      (hw.comp (continuous_const.add continuous_id)) δ hδ
    filter_upwards [hm] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hρ0 n w)]
    refine (hρ_le_of_le n w (show 0 ≤ ε/2 by positivity) ?_).trans_lt (by linarith)
    dsimp only [R,Q]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    apply norm_taylorRemainder_le_of_derivative_oscillation f hf
    intro z hz
    have hzd := (Real.dist_le_of_mem_uIcc (uIoo_subset_uIcc_self hz)
      (left_mem_uIcc : X n j w ∈ uIcc (X n j w) (X n (j+1) w))).trans_lt
      (hn j (Finset.mem_range.mp hj))
    have h := hosc hzd
    simpa only [Real.dist_eq, Real.norm_eq_abs, show 2 * (ε / 2) = ε by ring] using h.le
  have hS2 (n : ℕ) : Integrable (fun w => S n w ^ 2) P ∧
      (∫ w, S n w ^ 2 ∂P) ≤ D := by
    simpa only [u, S, D, shiftedUniformItoTime_last hst, shiftedUniformItoTime_zero] using
      selfWeightedMesh_secondMoment_bound ℱ M q hSquare hM
        (u n) (shiftedUniformItoTime_mono s t n) (n+1)
  have hSLp (n : ℕ) : MemLp (S n) 2 P := (memLp_two_iff_integrable_sq (hSa n)).mpr (hS2 n).1
  have hE : Integrable E P := ((h₂ t).integrable_sq.sub (h₂ s).integrable_sq).abs
  have hρ₂ (n : ℕ) : MemLp (ρ n) 2 P := (memLp_const (C : ℝ)).mono (hρa n)
    (Eventually.of_forall fun w => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hρ0 n w), abs_of_nonneg C.coe_nonneg] using hρ_le n w)
  have hρS (n : ℕ) : Integrable (fun w => ρ n w * ‖S n w‖) P :=
    (hρ₂ n).integrable_mul (hSLp n).norm
  have hρE (n : ℕ) : Integrable (fun w => ρ n w * E w) P :=
    hE.bdd_mul (hρa n) (Eventually.of_forall fun w => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hρ0 n w)] using hρ_le n w)
  have hQeq (n : ℕ) (w : Ω) : Q n w = M t w ^ 2 - M s w ^ 2 - 2 * S n w := by
    have hh := Finset.sum_range_sub (fun j => X n j w ^ 2) (n+1)
    change (∑ j ∈ Finset.range (n+1), _) = _ - _ - 2 * (∑ j ∈ Finset.range (n+1), _)
    rw [← show X n (n+1) w ^ 2 - X n 0 w ^ 2 = M t w ^ 2 - M s w ^ 2 by
      simp only [X,u,shiftedUniformItoTime_last hst,shiftedUniformItoTime_zero],
      ← hh, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    change (X n (j+1) w - X n j w) ^ 2 =
      X n (j+1) w ^ 2 - X n j w ^ 2 - 2 * (X n j w * (X n (j+1) w - X n j w))
    ring
  have hR_bound (n : ℕ) (w : Ω) : R n w ≤ ρ n w * E w + 2 * (ρ n w * ‖S n w‖) := by
    have h₀ : M t w ^ 2 - M s w ^ 2 - 2 * S n w ≤ E w + 2 * |S n w| := by
      dsimp only [E]
      linarith only [le_abs_self (M t w ^ 2 - M s w ^ 2), neg_le_abs (S n w)]
    have h := mul_le_mul_of_nonneg_left h₀ (hρ0 n w)
    rw [hR_eq, hQeq, Real.norm_eq_abs]
    dsimp only [E]
    linarith only [h]
  have hRi (n : ℕ) : Integrable (R n) P := by
    apply ((hρE n).add ((hρS n).const_mul 2)).mono' (hRa n)
    filter_upwards with w
    rw [Real.norm_of_nonneg (hR0 n w)]
    exact hR_bound n w
  have hρE_lim : Tendsto (fun n => ∫ w, ρ n w * E w ∂P) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence (fun w => (C : ℝ) * E w)
        (f := fun _ => (0 : ℝ)) (fun n => (hρE n).aestronglyMeasurable) (hE.const_mul C)
        (fun n => Eventually.of_forall fun w => by
          rw [Real.norm_of_nonneg (mul_nonneg (hρ0 n w) (abs_nonneg _))]
          exact mul_le_mul_of_nonneg_right (hρ_le n w) (abs_nonneg _))
        (hρlim.mono fun w hw => by simpa only [zero_mul] using hw.mul_const (E w))
  have hρSq_lim : Tendsto (fun n => ∫ w, ρ n w ^ 2 ∂P) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (fun _ => (C : ℝ)^2) (f := fun _ => (0 : ℝ)) (fun n => show AEStronglyMeasurable (fun w => ρ n w ^ 2) P from (hρa n).pow 2)
      (integrable_const _) (fun n => Eventually.of_forall fun w => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hρ0 n w) (hρ_le n w) 2)
      (hρlim.mono fun w hw => by simpa only [zero_pow (by decide : 2 ≠ 0)] using hw.pow 2)
  have hCS (n : ℕ) : (∫ w, ρ n w * ‖S n w‖ ∂P) ≤
      Real.sqrt (∫ w, ρ n w ^ 2 ∂P) * Real.sqrt D := by
    have hpp : Real.HolderConjugate 2 2 :=
      Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
    have h₀ := integral_mul_norm_le_Lp_mul_Lq hpp
      (by simpa only [ENNReal.ofReal_ofNat] using hρ₂ n)
      (by simpa only [ENNReal.ofReal_ofNat] using hSLp n)
    simp only [Real.norm_eq_abs, abs_of_nonneg (hρ0 n _), ← Real.sqrt_eq_rpow,
      Real.rpow_two, sq_abs] at h₀
    exact h₀.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hS2 n).2)
      (Real.sqrt_nonneg _))
  have hρS_lim : Tendsto (fun n => ∫ w, ρ n w * ‖S n w‖ ∂P) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => integral_nonneg fun w => mul_nonneg (hρ0 n w) (norm_nonneg _)) hCS
    simpa only [Function.comp_apply, Real.sqrt_zero, zero_mul] using
      ((Real.continuous_sqrt.tendsto 0).comp hρSq_lim).mul_const (Real.sqrt D)
  have hIbound (n : ℕ) : (∫ w, R n w ∂P) ≤
      (∫ w, ρ n w * E w ∂P) + 2 * (∫ w, ρ n w * ‖S n w‖ ∂P) := by
    have h := integral_mono (hRi n) ((hρE n).add ((hρS n).const_mul 2)) (hR_bound n)
    simpa only [Pi.add_apply, integral_add (hρE n) ((hρS n).const_mul 2), integral_const_mul] using h
  apply squeeze_zero (fun n => integral_nonneg (hR0 n)) hIbound
  simpa only [mul_zero, add_zero] using hρE_lim.add (hρS_lim.const_mul 2)

end Taylor

end ISDE
