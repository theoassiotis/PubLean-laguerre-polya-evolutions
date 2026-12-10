module

public import LaguerreEvolution.Internal.JacobiClippedVariance
import Mathlib.Tactic

/-! Literal endpoint-preserving Jacobi square-root smoothings. Positive scales
give global Lipschitz coefficients; Hölder/error bounds are uniform in scale. -/

@[expose] public section

open Set
open scoped NNReal

namespace LaguerreGeneral.Internal

noncomputable def jacobiNoiseRegularization (ε x : ℝ) : ℝ :=
  2 * (Real.sqrt (jacobiClippedVariance x + ε) - Real.sqrt ε)

lemma jacobiNoiseRegularization_continuous (ε : ℝ) : Continuous (jacobiNoiseRegularization ε) := by
  exact continuous_const.mul ((Real.continuous_sqrt.comp
    (jacobiClippedVariance_lipschitz.continuous.add continuous_const)).sub continuous_const)

lemma jacobiNoiseRegularization_zero_outside (ε x : ℝ) (hx : x ≤ 0 ∨ 1 ≤ x) :
    jacobiNoiseRegularization ε x = 0 := by
  simp only [jacobiNoiseRegularization, jacobiClippedVariance_zero_outside x hx,
    zero_add, sub_self, mul_zero]

lemma jacobiNoiseRegularization_zero_scale (x : ℝ) :
    jacobiNoiseRegularization 0 x = jacobiItoDiffusion x := by
  simp only [jacobiNoiseRegularization, add_zero, Real.sqrt_zero, sub_zero]
  exact (jacobiItoDiffusion_eq_clipped x).symm

lemma jacobiNoiseRegularization_range (ε : ℝ) (hε : 0 ≤ ε) (x : ℝ) :
    jacobiNoiseRegularization ε x ∈ Icc (0 : ℝ) 1 := by
  have hq := jacobiClippedVariance_range x
  have hm : Real.sqrt ε ≤ Real.sqrt (jacobiClippedVariance x + ε) :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_left hq.1)
  have hs := sqrt_sub_sq_le_abs_sub (jacobiClippedVariance x + ε) ε (add_nonneg hq.1 hε) hε
  rw [add_sub_cancel_right, abs_of_nonneg hq.1] at hs
  have hh : Real.sqrt (jacobiClippedVariance x + ε) - Real.sqrt ε ≤ (1 / 2 : ℝ) := by
    apply (sq_le_sq₀ (sub_nonneg.mpr hm) (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp
    nlinarith only [hs, hq.2]
  constructor <;> dsimp only [jacobiNoiseRegularization] <;> linarith only [hm, hh]

lemma jacobiNoiseRegularization_bound (ε : ℝ) (hε : 0 ≤ ε) (x : ℝ) :
    ‖jacobiNoiseRegularization ε x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (jacobiNoiseRegularization_range ε hε x).1]
  exact (jacobiNoiseRegularization_range ε hε x).2

lemma jacobiNoiseRegularization_lipschitz (ε : ℝ) (hε : 0 < ε) :
    LipschitzWith (Real.toNNReal (1 / Real.sqrt ε)) (jacobiNoiseRegularization ε) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  let u := Real.sqrt (jacobiClippedVariance x + ε)
  let v := Real.sqrt (jacobiClippedVariance y + ε)
  let r := Real.sqrt ε
  have hr : 0 < r := Real.sqrt_pos.mpr hε
  have hqx := (jacobiClippedVariance_range x).1
  have hqy := (jacobiClippedVariance_range y).1
  have hu : r ≤ u := Real.sqrt_le_sqrt (le_add_of_nonneg_left hqx)
  have hv : r ≤ v := Real.sqrt_le_sqrt (le_add_of_nonneg_left hqy)
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = jacobiClippedVariance x + ε := Real.sq_sqrt (add_nonneg hqx hε.le)
  have hv2 : v ^ 2 = jacobiClippedVariance y + ε := Real.sq_sqrt (add_nonneg hqy hε.le)
  have hp : |u - v| * (u + v) = |jacobiClippedVariance x - jacobiClippedVariance y| := by
    calc
      _ = |(u - v) * (u + v)| := by rw [abs_mul, abs_of_nonneg (add_nonneg hu0 hv0)]
      _ = _ := by congr 1; nlinarith only [hu2, hv2]
  have hab : |jacobiNoiseRegularization ε x - jacobiNoiseRegularization ε y| = 2 * |u - v| := by
    have he : jacobiNoiseRegularization ε x - jacobiNoiseRegularization ε y = 2 * (u - v) := by
      dsimp only [jacobiNoiseRegularization, u, v]
      ring
    rw [he, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hqdiff : |jacobiClippedVariance x - jacobiClippedVariance y| ≤ |x - y| := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using jacobiClippedVariance_lipschitz.dist_le_mul x y
  have he : |jacobiNoiseRegularization ε x - jacobiNoiseRegularization ε y| * r ≤ |x - y| := by
    calc
      _ = |u - v| * (2 * r) := by rw [hab]; ring
      _ ≤ |u - v| * (u + v) := mul_le_mul_of_nonneg_left (by linarith only [hu, hv]) (abs_nonneg _)
      _ = _ := hp
      _ ≤ _ := hqdiff
  calc
    _ ≤ |x - y| / r := (le_div_iff₀ hr).mpr he
    _ = _ := by dsimp only [r]; ring

lemma jacobiNoiseRegularization_sub_sq_le (ε : ℝ) (hε : 0 ≤ ε) (x y : ℝ) :
    (jacobiNoiseRegularization ε x - jacobiNoiseRegularization ε y) ^ 2 ≤ 4 * |x - y| := by
  have hs := sqrt_sub_sq_le_abs_sub (jacobiClippedVariance x + ε) (jacobiClippedVariance y + ε)
    (add_nonneg (jacobiClippedVariance_range x).1 hε) (add_nonneg (jacobiClippedVariance_range y).1 hε)
  have hq : |jacobiClippedVariance x - jacobiClippedVariance y| ≤ |x - y| := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using jacobiClippedVariance_lipschitz.dist_le_mul x y
  have he : jacobiNoiseRegularization ε x - jacobiNoiseRegularization ε y =
      2 * (Real.sqrt (jacobiClippedVariance x + ε) - Real.sqrt (jacobiClippedVariance y + ε)) := by
    dsimp only [jacobiNoiseRegularization]
    ring
  have hsub : (jacobiClippedVariance x + ε) - (jacobiClippedVariance y + ε) =
      jacobiClippedVariance x - jacobiClippedVariance y := by ring
  rw [hsub] at hs
  rw [he, mul_pow]
  nlinarith only [hs, hq]

lemma jacobiNoiseRegularization_uniform_error (ε : ℝ) (hε : 0 ≤ ε) (x : ℝ) :
    |jacobiNoiseRegularization ε x - jacobiItoDiffusion x| ≤ 2 * Real.sqrt ε := by
  let u := Real.sqrt (jacobiClippedVariance x + ε)
  let v := Real.sqrt (jacobiClippedVariance x)
  let r := Real.sqrt ε
  have hq := (jacobiClippedVariance_range x).1
  have hm : v ≤ u := Real.sqrt_le_sqrt (le_add_of_nonneg_right hε)
  have hs := sqrt_sub_sq_le_abs_sub (jacobiClippedVariance x + ε) (jacobiClippedVariance x)
    (add_nonneg hq hε) hq
  have hsub : jacobiClippedVariance x + ε - jacobiClippedVariance x = ε := by ring
  rw [hsub, abs_of_nonneg hε] at hs
  have hd : u - v ≤ r := by
    apply (sq_le_sq₀ (sub_nonneg.mpr hm) (Real.sqrt_nonneg ε)).mp
    rw [Real.sq_sqrt hε]
    exact hs
  have hr : 0 ≤ r := Real.sqrt_nonneg ε
  rw [jacobiItoDiffusion_eq_clipped x]
  change |2 * (u - r) - 2 * v| ≤ 2 * r
  apply abs_le.mpr
  constructor <;> linarith only [hm, hd, hr]

lemma jacobiNoiseRegularization_uniform_error_sq (ε : ℝ) (hε : 0 ≤ ε) (x : ℝ) :
    (jacobiNoiseRegularization ε x - jacobiItoDiffusion x) ^ 2 ≤ 4 * ε := by
  have h := (sq_le_sq₀ (abs_nonneg (jacobiNoiseRegularization ε x - jacobiItoDiffusion x))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg ε))).mpr
      (jacobiNoiseRegularization_uniform_error ε hε x)
  simpa only [sq_abs, mul_pow, Real.sq_sqrt hε, show (2 : ℝ) ^ 2 = 4 by norm_num] using h

lemma jacobiNoiseRegularization_cross_sub_sq_le (ε η : ℝ) (hε : 0 ≤ ε) (hη : 0 ≤ η) (x y : ℝ) :
    (jacobiNoiseRegularization ε x - jacobiNoiseRegularization η y) ^ 2 ≤
      12 * |x - y| + 12 * (ε + η) := by
  let a := jacobiNoiseRegularization ε x - jacobiNoiseRegularization ε y
  let b := jacobiNoiseRegularization ε y - jacobiItoDiffusion y
  let c := jacobiItoDiffusion y - jacobiNoiseRegularization η y
  have he : jacobiNoiseRegularization ε x - jacobiNoiseRegularization η y = a + b + c := by
    dsimp only [a, b, c]
    ring
  have hh : (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
    nlinarith only [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]
  have ha := jacobiNoiseRegularization_sub_sq_le ε hε x y
  have hb := jacobiNoiseRegularization_uniform_error_sq ε hε y
  have hc := jacobiNoiseRegularization_uniform_error_sq η hη y
  rw [he]
  dsimp only [a, b, c] at hh
  nlinarith only [hh, ha, hb, hc]

end LaguerreGeneral.Internal
