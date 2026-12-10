module

public import LaguerreEvolution.Internal.DyadicAbsoluteSign
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-! The actual Jacobi variance produces a uniformly vanishing Itô correction.
No drift, SDE, order, separation or stochastic uniqueness premise is used. -/

public section

open Set Filter MeasureTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

lemma jacobi_absolute_correction_bound (n : ℕ) (x y : ℝ)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    0 ≤ iteratedDeriv 2 (dyadicAbsolute n) (x - y) *
        (jacobiItoDiffusion x - jacobiItoDiffusion y) ^ 2 ∧
      iteratedDeriv 2 (dyadicAbsolute n) (x - y) *
        (jacobiItoDiffusion x - jacobiItoDiffusion y) ^ 2 ≤ 8 / (n + 1 : ℝ) := by
  rw [iteratedDeriv_two_dyadicAbsolute]
  have hc := dyadicAbsoluteCurvature_nonneg n (x - y)
  refine ⟨mul_nonneg hc (sq_nonneg _), ?_⟩
  calc
    _ ≤ dyadicAbsoluteCurvature n (x - y) * (4 * |x - y|) :=
      mul_le_mul_of_nonneg_left (jacobiItoDiffusion_sub_sq_le x y hx hy) hc
    _ = 4 * (|x - y| * dyadicAbsoluteCurvature n (x - y)) := by ring
    _ ≤ 4 * (2 / (n + 1 : ℝ)) :=
      mul_le_mul_of_nonneg_left (dyadicAbsolute_weighted_curvature_le n (x - y)) (by norm_num)
    _ = _ := by ring

lemma jacobi_absolute_correction_integral_bound (n : ℕ) (x y : ℝ≥0 → ℝ)
    (hxc : Continuous x) (hyc : Continuous y)
    (hx : ∀ t, x t ∈ Icc (0 : ℝ) 1) (hy : ∀ t, y t ∈ Icc (0 : ℝ) 1) (T : ℝ≥0) :
    0 ≤ (1 / 2 : ℝ) * ∫ r in Ioc (0 : ℝ) (T : ℝ),
        iteratedDeriv 2 (dyadicAbsolute n) (x r.toNNReal - y r.toNNReal) *
          (jacobiItoDiffusion (x r.toNNReal) - jacobiItoDiffusion (y r.toNNReal)) ^ 2 ∧
      (1 / 2 : ℝ) * (∫ r in Ioc (0 : ℝ) (T : ℝ),
        iteratedDeriv 2 (dyadicAbsolute n) (x r.toNNReal - y r.toNNReal) *
          (jacobiItoDiffusion (x r.toNNReal) - jacobiItoDiffusion (y r.toNNReal)) ^ 2) ≤
        4 * T / (n + 1 : ℝ) := by
  let q := fun r : ℝ => iteratedDeriv 2 (dyadicAbsolute n) (x r.toNNReal - y r.toNNReal) *
    (jacobiItoDiffusion (x r.toNNReal) - jacobiItoDiffusion (y r.toNNReal)) ^ 2
  have hcont : Continuous q :=
    ((((contDiff_dyadicAbsolute n).continuous_iteratedDeriv' 2).comp (hxc.sub hyc)).mul
      (((jacobiItoDiffusion_continuous.comp hxc).sub
        (jacobiItoDiffusion_continuous.comp hyc)).pow 2)).comp continuous_real_toNNReal
  have hi : IntegrableOn q (Ioc (0 : ℝ) (T : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp (hcont.intervalIntegrable 0 T)
  have hq (r : ℝ) : 0 ≤ q r ∧ q r ≤ 8 / (n + 1 : ℝ) :=
    jacobi_absolute_correction_bound n _ _ (hx _) (hy _)
  have hn : 0 ≤ ∫ r in Ioc (0 : ℝ) (T : ℝ), q r := integral_nonneg (fun r => (hq r).1)
  have hb := integral_mono hi (integrable_const (8 / (n + 1 : ℝ))) (fun r => (hq r).2)
  rw [setIntegral_const, Real.volume_real_Ioc_of_le T.coe_nonneg, sub_zero, smul_eq_mul] at hb
  change 0 ≤ (1 / 2 : ℝ) * (∫ r in Ioc (0 : ℝ) (T : ℝ), q r) ∧ _
  constructor
  · positivity
  · have hmul := mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    convert hmul using 1
    ring

lemma tendsto_jacobi_absolute_correction_integral (x y : ℝ≥0 → ℝ)
    (hxc : Continuous x) (hyc : Continuous y)
    (hx : ∀ t, x t ∈ Icc (0 : ℝ) 1) (hy : ∀ t, y t ∈ Icc (0 : ℝ) 1) (T : ℝ≥0) :
    Tendsto (fun n => (1 / 2 : ℝ) * ∫ r in Ioc (0 : ℝ) (T : ℝ),
      iteratedDeriv 2 (dyadicAbsolute n) (x r.toNNReal - y r.toNNReal) *
        (jacobiItoDiffusion (x r.toNNReal) - jacobiItoDiffusion (y r.toNNReal)) ^ 2) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => 4 * T / (n + 1 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (4 * T : ℝ)
  apply squeeze_zero_norm (fun n => ?_) hlim
  rw [Real.norm_eq_abs, abs_of_nonneg (jacobi_absolute_correction_integral_bound n x y hxc hyc hx hy T).1]
  exact (jacobi_absolute_correction_integral_bound n x y hxc hyc hx hy T).2

lemma jacobi_absolute_correction_integral_bound_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X Y : ℝ≥0 → Ω → ℝ)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hX : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ Icc (0 : ℝ) 1)
    (hY : ∀ᵐ ω ∂P, ∀ t, Y t ω ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ ω ∂P, ∀ n (T : ℝ≥0),
      0 ≤ (1 / 2 : ℝ) * ∫ r in Ioc (0 : ℝ) (T : ℝ),
        iteratedDeriv 2 (dyadicAbsolute n) (X r.toNNReal ω - Y r.toNNReal ω) *
          (jacobiItoDiffusion (X r.toNNReal ω) - jacobiItoDiffusion (Y r.toNNReal ω)) ^ 2 ∧
      (1 / 2 : ℝ) * (∫ r in Ioc (0 : ℝ) (T : ℝ),
        iteratedDeriv 2 (dyadicAbsolute n) (X r.toNNReal ω - Y r.toNNReal ω) *
          (jacobiItoDiffusion (X r.toNNReal ω) - jacobiItoDiffusion (Y r.toNNReal ω)) ^ 2) ≤
        4 * T / (n + 1 : ℝ) := by
  filter_upwards [hXc, hYc, hX, hY] with ω hXcω hYcω hXω hYω
  exact fun n T => jacobi_absolute_correction_integral_bound n _ _ hXcω hYcω hXω hYω T

end LaguerreGeneral.Internal
