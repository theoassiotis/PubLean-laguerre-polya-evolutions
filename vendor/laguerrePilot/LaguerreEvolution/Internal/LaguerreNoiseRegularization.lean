module

public import LaguerreEvolution.Internal.LaguerreClippedCoefficients
import Mathlib.Tactic

/-! Literal lower-endpoint-preserving Laguerre square-root smoothings after
spatial clipping. Positive noise scales give global Lipschitz coefficients;
Hölder and approximation bounds are uniform in the spatial cutoff. -/

@[expose] public section

open Set
open scoped NNReal

namespace LaguerreGeneral.Internal

noncomputable def laguerreNoiseRegularization (R ε x : ℝ) : ℝ :=
  2 * (Real.sqrt (laguerreClip R x + ε) - Real.sqrt ε)

lemma laguerreNoiseRegularization_continuous (R ε : ℝ) : Continuous (laguerreNoiseRegularization R ε) := by
  exact continuous_const.mul ((Real.continuous_sqrt.comp
    ((laguerreClip_lipschitz R).continuous.add continuous_const)).sub continuous_const)

lemma laguerreNoiseRegularization_zero_nonpos (R ε x : ℝ) (hx : x ≤ 0) :
    laguerreNoiseRegularization R ε x = 0 := by
  simp only [laguerreNoiseRegularization, laguerreClip_of_nonpos R x hx,
    zero_add, sub_self, mul_zero]

lemma laguerreNoiseRegularization_zero_scale (R x : ℝ) :
    laguerreNoiseRegularization R 0 x = laguerreItoDiffusion (laguerreClip R x) := by
  simp only [laguerreNoiseRegularization, add_zero, Real.sqrt_zero, sub_zero, laguerreItoDiffusion]

lemma laguerreNoiseRegularization_range (R ε : ℝ) (hR : 0 ≤ R) (hε : 0 ≤ ε) (x : ℝ) :
    laguerreNoiseRegularization R ε x ∈ Icc (0 : ℝ) (2 * Real.sqrt R) := by
  have hq := laguerreClip_range R x hR
  have hm : Real.sqrt ε ≤ Real.sqrt (laguerreClip R x + ε) :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_left hq.1)
  have hs := sqrt_sub_sq_le_abs_sub (laguerreClip R x + ε) ε (add_nonneg hq.1 hε) hε
  rw [add_sub_cancel_right, abs_of_nonneg hq.1] at hs
  have hh : Real.sqrt (laguerreClip R x + ε) - Real.sqrt ε ≤ Real.sqrt R := by
    apply (sq_le_sq₀ (sub_nonneg.mpr hm) (Real.sqrt_nonneg R)).mp
    rw [Real.sq_sqrt hR]
    exact hs.trans hq.2
  constructor <;> dsimp only [laguerreNoiseRegularization] <;> linarith only [hm, hh]

lemma laguerreNoiseRegularization_bound (R ε : ℝ) (hR : 0 ≤ R) (hε : 0 ≤ ε) (x : ℝ) :
    ‖laguerreNoiseRegularization R ε x‖ ≤ 2 * Real.sqrt R := by
  rw [Real.norm_eq_abs, abs_of_nonneg (laguerreNoiseRegularization_range R ε hR hε x).1]
  exact (laguerreNoiseRegularization_range R ε hR hε x).2

lemma laguerreNoiseRegularization_zero_cutoff (ε x : ℝ) :
    laguerreNoiseRegularization 0 ε x = 0 := by
  have hc : laguerreClip 0 x = 0 := max_eq_left (min_le_left _ _)
  simp only [laguerreNoiseRegularization, hc, zero_add, sub_self, mul_zero]

lemma laguerreNoiseRegularization_nonneg (R ε x : ℝ) :
    0 ≤ laguerreNoiseRegularization R ε x := by
  have hm : Real.sqrt ε ≤ Real.sqrt (laguerreClip R x + ε) :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_left (le_max_left 0 (min R x)))
  exact mul_nonneg (by norm_num) (sub_nonneg.mpr hm)

lemma laguerreNoiseRegularization_le_source_clipped (R ε : ℝ) (hε : 0 ≤ ε) (x : ℝ) :
    laguerreNoiseRegularization R ε x ≤ laguerreItoDiffusion (laguerreClip R x) := by
  have hq : 0 ≤ laguerreClip R x := le_max_left _ _
  have hm : Real.sqrt ε ≤ Real.sqrt (laguerreClip R x + ε) :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_left hq)
  have hs := sqrt_sub_sq_le_abs_sub (laguerreClip R x + ε) ε (add_nonneg hq hε) hε
  rw [add_sub_cancel_right, abs_of_nonneg hq] at hs
  have hh : Real.sqrt (laguerreClip R x + ε) - Real.sqrt ε ≤ Real.sqrt (laguerreClip R x) := by
    apply (sq_le_sq₀ (sub_nonneg.mpr hm) (Real.sqrt_nonneg _)).mp
    rwa [Real.sq_sqrt hq]
  exact mul_le_mul_of_nonneg_left hh (by norm_num)

lemma laguerreNoiseRegularization_sq_le_clipped (R ε : ℝ) (hε : 0 ≤ ε) (x : ℝ) :
    laguerreNoiseRegularization R ε x ^ 2 ≤ 4 * laguerreClip R x := by
  have hs := (sq_le_sq₀ (laguerreNoiseRegularization_nonneg R ε x)
    (laguerreItoDiffusion_nonneg _)).mpr (laguerreNoiseRegularization_le_source_clipped R ε hε x)
  have hq : 0 ≤ laguerreClip R x := le_max_left _ _
  rwa [laguerreItoDiffusion_sq (laguerreClip R x) hq] at hs

lemma laguerreNoiseRegularization_sq_le (R ε : ℝ) (hε : 0 ≤ ε) (x : ℝ) (hx : 0 ≤ x) :
    laguerreNoiseRegularization R ε x ^ 2 ≤ 4 * x := by
  have hc : laguerreClip R x ≤ x := max_le hx (min_le_right _ _)
  exact (laguerreNoiseRegularization_sq_le_clipped R ε hε x).trans
    (mul_le_mul_of_nonneg_left hc (by norm_num))

lemma laguerreNoiseRegularization_sq_le_max (R ε : ℝ) (hε : 0 ≤ ε) (x : ℝ) :
    laguerreNoiseRegularization R ε x ^ 2 ≤ 4 * max 0 x := by
  by_cases hx : 0 ≤ x
  · simpa only [max_eq_right hx] using laguerreNoiseRegularization_sq_le R ε hε x hx
  · rw [laguerreNoiseRegularization_zero_nonpos R ε x (le_of_not_ge hx)]
    simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (le_max_left (0 : ℝ) x)

lemma laguerreNoiseRegularization_lipschitz (R ε : ℝ) (hε : 0 < ε) :
    LipschitzWith (Real.toNNReal (1 / Real.sqrt ε)) (laguerreNoiseRegularization R ε) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  let u := Real.sqrt (laguerreClip R x + ε)
  let v := Real.sqrt (laguerreClip R y + ε)
  let r := Real.sqrt ε
  have hr : 0 < r := Real.sqrt_pos.mpr hε
  have hqx := (le_max_left 0 (min R x))
  have hqy := (le_max_left 0 (min R y))
  have hu : r ≤ u := Real.sqrt_le_sqrt (le_add_of_nonneg_left hqx)
  have hv : r ≤ v := Real.sqrt_le_sqrt (le_add_of_nonneg_left hqy)
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = laguerreClip R x + ε := Real.sq_sqrt (add_nonneg hqx hε.le)
  have hv2 : v ^ 2 = laguerreClip R y + ε := Real.sq_sqrt (add_nonneg hqy hε.le)
  have hp : |u - v| * (u + v) = |laguerreClip R x - laguerreClip R y| := by
    calc
      _ = |(u - v) * (u + v)| := by rw [abs_mul, abs_of_nonneg (add_nonneg hu0 hv0)]
      _ = _ := by congr 1; nlinarith only [hu2, hv2]
  have hab : |laguerreNoiseRegularization R ε x - laguerreNoiseRegularization R ε y| = 2 * |u - v| := by
    have he : laguerreNoiseRegularization R ε x - laguerreNoiseRegularization R ε y = 2 * (u - v) := by
      dsimp only [laguerreNoiseRegularization, u, v]
      ring
    rw [he, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hqdiff : |laguerreClip R x - laguerreClip R y| ≤ |x - y| := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using (laguerreClip_lipschitz R).dist_le_mul x y
  have he : |laguerreNoiseRegularization R ε x - laguerreNoiseRegularization R ε y| * r ≤ |x - y| := by
    calc
      _ = |u - v| * (2 * r) := by rw [hab]; ring
      _ ≤ |u - v| * (u + v) := mul_le_mul_of_nonneg_left (by linarith only [hu, hv]) (abs_nonneg _)
      _ = _ := hp
      _ ≤ _ := hqdiff
  calc
    _ ≤ |x - y| / r := (le_div_iff₀ hr).mpr he
    _ = _ := by dsimp only [r]; ring

lemma laguerreNoiseRegularization_sub_sq_le (R ε : ℝ) (hε : 0 ≤ ε) (x y : ℝ) :
    (laguerreNoiseRegularization R ε x - laguerreNoiseRegularization R ε y) ^ 2 ≤ 4 * |x - y| := by
  have hs := sqrt_sub_sq_le_abs_sub (laguerreClip R x + ε) (laguerreClip R y + ε)
    (add_nonneg (le_max_left 0 (min R x)) hε) (add_nonneg (le_max_left 0 (min R y)) hε)
  have hq : |laguerreClip R x - laguerreClip R y| ≤ |x - y| := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using (laguerreClip_lipschitz R).dist_le_mul x y
  have he : laguerreNoiseRegularization R ε x - laguerreNoiseRegularization R ε y =
      2 * (Real.sqrt (laguerreClip R x + ε) - Real.sqrt (laguerreClip R y + ε)) := by
    dsimp only [laguerreNoiseRegularization]
    ring
  have hsub : (laguerreClip R x + ε) - (laguerreClip R y + ε) =
      laguerreClip R x - laguerreClip R y := by ring
  rw [hsub] at hs
  rw [he, mul_pow]
  nlinarith only [hs, hq]

lemma laguerreNoiseRegularization_uniform_error (R ε : ℝ) (hε : 0 ≤ ε) (x : ℝ) :
    |laguerreNoiseRegularization R ε x - laguerreItoDiffusion (laguerreClip R x)| ≤ 2 * Real.sqrt ε := by
  let u := Real.sqrt (laguerreClip R x + ε)
  let v := Real.sqrt (laguerreClip R x)
  let r := Real.sqrt ε
  have hq := (le_max_left 0 (min R x))
  have hm : v ≤ u := Real.sqrt_le_sqrt (le_add_of_nonneg_right hε)
  have hs := sqrt_sub_sq_le_abs_sub (laguerreClip R x + ε) (laguerreClip R x)
    (add_nonneg hq hε) hq
  have hsub : laguerreClip R x + ε - laguerreClip R x = ε := by ring
  rw [hsub, abs_of_nonneg hε] at hs
  have hd : u - v ≤ r := by
    apply (sq_le_sq₀ (sub_nonneg.mpr hm) (Real.sqrt_nonneg ε)).mp
    rw [Real.sq_sqrt hε]
    exact hs
  have hr : 0 ≤ r := Real.sqrt_nonneg ε
  unfold laguerreItoDiffusion
  change |2 * (u - r) - 2 * v| ≤ 2 * r
  apply abs_le.mpr
  constructor <;> linarith only [hm, hd, hr]

lemma laguerreNoiseRegularization_uniform_error_sq (R ε : ℝ) (hε : 0 ≤ ε) (x : ℝ) :
    (laguerreNoiseRegularization R ε x - laguerreItoDiffusion (laguerreClip R x)) ^ 2 ≤ 4 * ε := by
  have h := (sq_le_sq₀ (abs_nonneg (laguerreNoiseRegularization R ε x - laguerreItoDiffusion (laguerreClip R x)))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg ε))).mpr
      (laguerreNoiseRegularization_uniform_error R ε hε x)
  simpa only [sq_abs, mul_pow, Real.sq_sqrt hε, show (2 : ℝ) ^ 2 = 4 by norm_num] using h

lemma laguerreNoiseRegularization_cross_sub_sq_le (R ε η : ℝ) (hε : 0 ≤ ε) (hη : 0 ≤ η) (x y : ℝ) :
    (laguerreNoiseRegularization R ε x - laguerreNoiseRegularization R η y) ^ 2 ≤
      12 * |x - y| + 12 * (ε + η) := by
  let a := laguerreNoiseRegularization R ε x - laguerreNoiseRegularization R ε y
  let b := laguerreNoiseRegularization R ε y - laguerreItoDiffusion (laguerreClip R y)
  let c := laguerreItoDiffusion (laguerreClip R y) - laguerreNoiseRegularization R η y
  have he : laguerreNoiseRegularization R ε x - laguerreNoiseRegularization R η y = a + b + c := by
    dsimp only [a, b, c]
    ring
  have hh : (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
    nlinarith only [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]
  have ha := laguerreNoiseRegularization_sub_sq_le R ε hε x y
  have hb := laguerreNoiseRegularization_uniform_error_sq R ε hε y
  have hc := laguerreNoiseRegularization_uniform_error_sq R η hη y
  rw [he]
  dsimp only [a, b, c] at hh
  nlinarith only [hh, ha, hb, hc]

lemma laguerreNoiseRegularization_uniform_error_on_interval (R ε : ℝ) (hε : 0 ≤ ε)
    (x : ℝ) (hx : x ∈ Icc (0 : ℝ) R) :
    |laguerreNoiseRegularization R ε x - laguerreItoDiffusion x| ≤ 2 * Real.sqrt ε := by
  simpa only [laguerreClip_eq_self R x hx] using laguerreNoiseRegularization_uniform_error R ε hε x

lemma laguerreNoiseRegularization_uniform_error_sq_on_interval (R ε : ℝ) (hε : 0 ≤ ε)
    (x : ℝ) (hx : x ∈ Icc (0 : ℝ) R) :
    (laguerreNoiseRegularization R ε x - laguerreItoDiffusion x) ^ 2 ≤ 4 * ε := by
  simpa only [laguerreClip_eq_self R x hx] using laguerreNoiseRegularization_uniform_error_sq R ε hε x

end LaguerreGeneral.Internal
