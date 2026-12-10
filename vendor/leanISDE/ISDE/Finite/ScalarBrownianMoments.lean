import ISDE.Finite.ScalarBrownianBridge
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Finite Gaussian moments of the affine integrating factor and its
continuity in mean. This avoids assuming a common sample-path supremum bound. -/

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory Topology

namespace ISDE.Finite

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ}

private noncomputable def expWeight (B : ℝ≥0 → Ω → ℝ) (c d : ℝ) (t : ℝ≥0) (w : Ω) : ℝ :=
  Real.exp (c * B t w + d * (t : ℝ))

private theorem integrable_exp_gaussian {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) (a : ℝ) : Integrable (fun w => Real.exp (a*X w)) P := by
  apply (mgf_pos_iff (X := X) (μ := P) (t := a)).mp
  rw [mgf_gaussianReal hX]
  positivity

private theorem integrable_expWeight (hB : IsPreBrownianReal B P) (c d : ℝ) (t : ℝ≥0) :
    Integrable (expWeight B c d t) P := by
  unfold expWeight
  simp_rw [Real.exp_add]
  exact (integrable_exp_gaussian (hB.hasLaw_eval t) c).mul_const (Real.exp (d*(t : ℝ)))

omit [IsProbabilityMeasure P] in
private theorem integral_expWeight (hB : IsPreBrownianReal B P) (c d : ℝ) (t : ℝ≥0) :
    (∫ w, expWeight B c d t w ∂P) = Real.exp (d * (t : ℝ) + (t : ℝ)*c^2 / 2) := by
  simp_rw [expWeight, Real.exp_add (c * B t _), integral_mul_const]
  change mgf (B t) P c * Real.exp (d * (t : ℝ)) = _
  rw [mgf_gaussianReal (hB.hasLaw_eval t), ← Real.exp_add]
  congr 1
  ring

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
private theorem expWeight_sq (B : ℝ≥0 → Ω → ℝ) (c d : ℝ) (t : ℝ≥0) (w : Ω) :
    expWeight B c d t w ^ 2 = expWeight B (2*c) (2*d) t w := by
  unfold expWeight
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring

private theorem memLp_expWeight (hB : IsPreBrownianReal B P) (c d : ℝ) (t : ℝ≥0) :
    MemLp (expWeight B c d t) 2 P := by
  apply (memLp_two_iff_integrable_sq (integrable_expWeight hB c d t).aestronglyMeasurable).mpr
  simpa only [expWeight_sq] using integrable_expWeight hB (2*c) (2*d) t

private theorem hasLaw_brownian_add (hB : IsPreBrownianReal B P) (t s : ℝ≥0) :
    HasLaw (fun w => B t w+B s w) (gaussianReal 0 (t+s+2*min t s)) P := by
  let hG := hB.isGaussianProcess
  have hm (r : ℝ≥0) : MemLp (B r) 2 P := (hG.hasGaussianLaw_eval r).memLp_two
  have hsum : HasGaussianLaw (fun w => B t w+B s w) P := hG.hasGaussianLaw_fun_add
  refine ⟨hsum.aemeasurable, ?_⟩
  rw [hsum.map_eq_gaussianReal]
  have hmean : (∫ w, B t w + B s w ∂P) = 0 := by
    rw [integral_add (hB.integrable_eval t) (hB.integrable_eval s), hB.integral_eval,
      hB.integral_eval, add_zero]
  have hvar (r : ℝ≥0) : Var[B r; P] = (r : ℝ) := by
    rw [← covariance_self (hB.aemeasurable r), hB.covariance_eval, min_self]
  have hsumvar : Var[fun w => B t w+B s w; P] = ((t+s+2*min t s : ℝ≥0) : ℝ) := by
    change Var[B t + B s; P] = _
    rw [variance_add (hm t) (hm s), hvar, hvar, hB.covariance_eval]
    push_cast
    ring
  rw [hmean, hsumvar, Real.toNNReal_coe]

private theorem integral_expWeight_mul (hB : IsPreBrownianReal B P) (c d : ℝ) (t s : ℝ≥0) :
    (∫ w, expWeight B c d t w * expWeight B c d s w ∂P) =
      Real.exp (d * ((t : ℝ)+(s : ℝ)) + ((t : ℝ)+(s : ℝ)+2*(min t s : ℝ≥0))*c^2/2) := by
  have he (w : Ω) : expWeight B c d t w * expWeight B c d s w =
      Real.exp (c * (B t w+B s w)) * Real.exp (d*((t : ℝ)+(s : ℝ))) := by
    unfold expWeight
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  simp_rw [he, integral_mul_const]
  change mgf (fun w => B t w+B s w) P c * Real.exp (d*((t : ℝ)+(s : ℝ))) = _
  rw [mgf_gaussianReal (hasLaw_brownian_add hB t s), ← Real.exp_add]
  congr 1
  push_cast
  ring

private theorem continuous_integral_expWeight_sub_sq (hB : IsPreBrownianReal B P) (c d : ℝ) (s : ℝ≥0) :
    Continuous (fun t : ℝ≥0 => ∫ w, (expWeight B c d t w-expWeight B c d s w)^2 ∂P) := by
  have hex (t : ℝ≥0) :
      (∫ w, (expWeight B c d t w-expWeight B c d s w)^2 ∂P) =
        Real.exp ((2*d)*t + (t : ℝ)*(2*c)^2/2) +
        Real.exp ((2*d)*s + (s : ℝ)*(2*c)^2/2) -
        2*Real.exp (d*((t : ℝ)+(s : ℝ)) + ((t : ℝ)+(s : ℝ)+2*(min t s : ℝ≥0))*c^2/2) := by
    have ht := memLp_expWeight hB c d t
    have hs := memLp_expWeight hB c d s
    have hmul : Integrable (fun w => expWeight B c d t w*expWeight B c d s w) P :=
      memLp_one_iff_integrable.mp (ht.mul hs)
    simp_rw [show ∀ w, (expWeight B c d t w-expWeight B c d s w)^2 =
      expWeight B c d t w^2 + expWeight B c d s w^2 -
      2*(expWeight B c d t w*expWeight B c d s w) by intro w; ring]
    have hsub := integral_sub (ht.integrable_sq.add hs.integrable_sq) (hmul.const_mul 2)
    simp only [Pi.add_apply] at hsub
    rw [hsub, integral_add ht.integrable_sq hs.integrable_sq, integral_const_mul]
    simp_rw [expWeight_sq, integral_expWeight hB, integral_expWeight_mul hB]
  simp_rw [hex]
  fun_prop

private theorem integral_abs_le_sqrt_sq {f : Ω → ℝ} (hf : MemLp f 2 P) :
    (∫ w, |f w| ∂P) ≤ Real.sqrt (∫ w, f w ^ 2 ∂P) := by
  have hfa : MemLp (fun w => |f w|) (ENNReal.ofReal 2) P := by simpa [Real.norm_eq_abs] using hf.norm
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun w => abs_nonneg (f w))
    (show 0 ≤ᵐ[P] (fun _ : Ω => (1 : ℝ)) from Filter.Eventually.of_forall fun _ => zero_le_one)
    hfa (memLp_const _)
  simpa only [mul_one, Real.rpow_two, sq_abs, integral_const, probReal_univ, smul_eq_mul,
    one_mul, one_pow, Real.one_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_one] using h

/-- The powers of the actual integrating factor have finite expectations. -/
theorem integrable_brownian_exp_nat (hB : IsPreBrownianReal B P) (d : ℝ) (t : ℝ≥0) (n : ℕ) :
    Integrable (fun w => ‖Real.exp (B t w+d*(t : ℝ))‖^n) P := by
  convert integrable_expWeight hB n ((n : ℝ)*d) t using 1
  funext w
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
  unfold expWeight
  congr 1
  ring

omit [IsProbabilityMeasure P] in
/-- The exact moment of the scalar integrating factor. -/
theorem integral_brownian_exp_nat (hB : IsPreBrownianReal B P) (d : ℝ) (t : ℝ≥0) (n : ℕ) :
    (∫ w, ‖Real.exp (B t w+d*(t : ℝ))‖^n ∂P) =
      Real.exp ((n : ℝ)*d*(t : ℝ) + (t : ℝ)*(n : ℝ)^2/2) := by
  convert integral_expWeight hB n ((n : ℝ)*d) t using 1
  apply integral_congr_ae
  filter_upwards with w
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
  unfold expWeight
  congr 1
  ring

/-- The powers of the scalar integrating factor are continuous in mean in
time, proved from the exact joint Gaussian second moment for two times. -/
theorem tendsto_integral_abs_brownian_exp_pow_sub (hB : IsPreBrownianReal B P)
    (d : ℝ) (n : ℕ) (s : ℝ≥0) :
    Tendsto (fun t : ℝ≥0 => ∫ w,
      |Real.exp (B t w+d*(t : ℝ))^n-Real.exp (B s w+d*(s : ℝ))^n| ∂P) (𝓝 s) (𝓝 0) := by
  have hval (t : ℝ≥0) (w : Ω) : Real.exp (B t w+d*(t : ℝ))^n =
      expWeight B n ((n : ℝ)*d) t w := by
    rw [← Real.exp_nat_mul]
    unfold expWeight
    congr 1
    ring
  simp_rw [hval]
  have hC := (continuous_integral_expWeight_sub_sq hB n ((n : ℝ)*d) s).tendsto s
  simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), integral_zero] at hC
  have hS := Real.continuous_sqrt.continuousAt.tendsto.comp hC
  simp only [Real.sqrt_zero] at hS
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hS
  · intro t
    exact integral_nonneg fun _ => abs_nonneg _
  · intro t
    exact integral_abs_le_sqrt_sq ((memLp_expWeight hB n ((n : ℝ)*d) t).sub
      (memLp_expWeight hB n ((n : ℝ)*d) s))

end ISDE.Finite
