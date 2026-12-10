module

public import HuaPickrell.VectorEulerGaugeLimit
public import HuaPickrell.EulerHistoryLaw
public import HuaPickrell.DoobGaugePathRatio
import Mathlib.Tactic

/-! The finite vector likelihood product is the exponential of the multivariable Itô sum. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ENNReal ProbabilityTheory Topology

namespace HuaPickrell.VectorGaugeChainComparison

open LaguerreGeneral.Internal VectorEulerTilt VectorEulerGaugeLimit EulerPathTests EulerHistoryLaw

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

noncomputable def gradientDrift (F : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) (i : Fin n) : ℝ :=
  2 * vectorPartial F i y

theorem norm_vectorPartial_le (F : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) (i : Fin n) :
    ‖vectorPartial F i y‖ ≤ ‖fderiv ℝ F y‖ := by
  unfold vectorPartial
  exact (ContinuousLinearMap.le_opNorm _ _).trans_eq
    (by simp only [Pi.norm_single, norm_one, mul_one])

theorem norm_vectorSecondPartial_le (F : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) (i j : Fin n) :
    ‖vectorSecondPartial F i j y‖ ≤ ‖fderiv ℝ (fderiv ℝ F) y‖ := by
  unfold vectorSecondPartial
  have h (L : (Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ)) :
      ‖L (Pi.single i 1)‖ ≤ ‖L‖ := (ContinuousLinearMap.le_opNorm _ _).trans_eq
        (by simp only [Pi.norm_single, norm_one, mul_one])
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (by simpa only [Pi.norm_single, norm_one, mul_one] using h (fderiv ℝ (fderiv ℝ F) y))

theorem abs_gradientDrift_le (F : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) (i : Fin n) :
    |gradientDrift F y i| ≤ 2 * ‖fderiv ℝ F y‖ := by
  unfold gradientDrift
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), ← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_vectorPartial_le F y i) (by norm_num)

omit [IsProbabilityMeasure μ] in
theorem zero_history_eq_reference (D : BrownianBasis n Ω μ) (h : Time)
    (x : Fin n → ℝ) (k : ℕ) (ω : Ω) :
    historyChain (fun _ => 0) D h x k ω 0 = reference D x ((k : Time) * h) ω := by
  induction k with
  | zero =>
    ext i
    simp [reference]
  | succ k ih =>
    rw [historyChain_current_succ, ih]
    ext i
    simp only [reference, Pi.add_apply, smul_zero, add_zero, vectorNoise,
      Nat.cast_succ, add_mul, one_mul]
    ring

omit [IsProbabilityMeasure μ] in
theorem realChainLikelihood_eq_exp_logLikelihood (D : BrownianBasis n Ω μ)
    (F : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (T : Time) (m : ℕ) (ω : Ω) :
    realChainLikelihood (fun _ => 0) (gradientDrift F) D (uniformStep T m) x (m + 1) ω =
      Real.exp (logLikelihood F D x T m ω) := by
  let h := uniformStep T m
  let X := reference D x
  rw [realChainLikelihood_prod, logLikelihood, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro j hj
  have hRef := zero_history_eq_reference D h x j ω
  change (∏ i, ScalarGaugeEuler.stepLikelihood (gradientDrift F (historyChain (fun _ => 0) D h x j ω 0) i - 0)
    h 0 (vectorNoise D ((j : Time) * h) h ω i)) = _
  rw [hRef]
  simp only [ScalarGaugeEuler.stepLikelihood, sub_zero, gradientDrift, ← Real.exp_sum]
  congr 1
  change (∑ i, (2 * vectorPartial F i (X ((j : Time) * h) ω) *
      vectorNoise D ((j : Time) * h) h ω i / 2 -
      (h : ℝ) * (2 * vectorPartial F i (X ((j : Time) * h) ω)) ^ 2 / 4)) = _
  simp only [gridTime_eq T m j, gridTime_eq T m (j + 1)]
  have hn (i : Fin n) : vectorNoise D ((j : Time) * h) h ω i =
      X (((j + 1 : ℕ) : Time) * h) ω i - X ((j : Time) * h) ω i := by
    simp only [X, reference, vectorNoise, Nat.cast_succ, add_mul, one_mul]
    ring
  simp_rw [hn]
  rw [Finset.sum_sub_distrib]
  have hH : (h : ℝ) = (T : ℝ) / (m + 1) := by
    simp [h, uniformStep]
  rw [← hH, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl (fun i _ => by ring)
  · exact Finset.sum_congr rfl (fun i _ => by ring)

/-- The checked multivariable Itô limit for the actual finite-grid likelihood chain. -/
theorem chainLikelihood_tendsto_gaugeWeight (D : BrownianBasis n Ω μ) (F : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) (T : Time) (hF : ContDiff ℝ 2 F) (C₁ C₂ : ℝ≥0)
    (h₁ : ∀ y i, ‖vectorPartial F i y‖ ≤ (C₁ : ℝ))
    (h₂ : ∀ y i j, ‖vectorSecondPartial F i j y‖ ≤ (C₂ : ℝ)) :
    TendstoInMeasure μ
      (fun m => realChainLikelihood (fun _ => 0) (gradientDrift F) D (uniformStep T m) x (m + 1))
      atTop (fun ω => DoobGaugePathRatio.gaugeWeight F x (fun t => reference D x t ω) T) := by
  have he : (fun m => realChainLikelihood (fun _ => 0) (gradientDrift F) D (uniformStep T m) x (m + 1)) =
      (fun m ω => Real.exp (logLikelihood F D x T m ω)) :=
    funext fun m => funext (realChainLikelihood_eq_exp_logLikelihood D F x T m)
  rw [he]
  exact likelihood_tendstoInMeasure D x F hF C₁ C₂ h₁ h₂ T

end HuaPickrell.VectorGaugeChainComparison
