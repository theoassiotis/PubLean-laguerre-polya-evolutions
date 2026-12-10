module

public import LaguerrePolyaEvolutions.PositiveEvaluationCharacteristics
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A smooth test of finitely many real evaluations. All positive-model
evaluations at the negative spectral arguments lie in `[1, ∞)`, so the
cutoff used to invoke real Taylor's theorem leaves the probe and its jets fixed. -/

@[expose] public section

open Filter MeasureTheory Real Set
open scoped BigOperators Topology

namespace LaguerrePolyaEvolutions

/-- Smooth extension of inversion on the positive evaluation range. -/
noncomputable def positiveEvaluationInverse (x : ℝ) : ℝ := smoothTransition (4 * x - 2) * x⁻¹

theorem positiveEvaluationInverse_eq_inv {x : ℝ} (h : 3 / 4 ≤ x) :
    positiveEvaluationInverse x = x⁻¹ := by
  rw [positiveEvaluationInverse, smoothTransition.one_of_one_le (by linarith), one_mul]

theorem contDiff_positiveEvaluationInverse {k : ℕ∞} : ContDiff ℝ k positiveEvaluationInverse := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
    change y < (1 : ℝ) / 2 at hy
    rw [positiveEvaluationInverse, smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · have ha : ContDiff ℝ k (fun y : ℝ => 4 * y - 2) := by fun_prop
    exact (smoothTransition.contDiff.comp ha).contDiffAt.mul (contDiffAt_inv ℝ hx)

theorem eventuallyEq_positiveEvaluationInverse_inv {x : ℝ} (hx : 3 / 4 < x) :
    positiveEvaluationInverse =ᶠ[𝓝 x] fun y => y⁻¹ := by
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact positiveEvaluationInverse_eq_inv hy.le

/-- The coordinate derivative of the real inverse used in (43). -/
theorem hasDerivAt_positiveEvaluationInverse {x : ℝ} (hx : 3 / 4 < x) :
    HasDerivAt positiveEvaluationInverse (-(x ^ 2)⁻¹) x :=
  (hasDerivAt_inv (show x ≠ 0 by linarith)).congr_of_eventuallyEq
    (eventuallyEq_positiveEvaluationInverse_inv hx)

theorem hasDerivAt_deriv_positiveEvaluationInverse {x : ℝ} (hx : 3 / 4 < x) :
    HasDerivAt (deriv positiveEvaluationInverse) (2 * (x ^ 3)⁻¹) x := by
  have hne : x ≠ 0 := by linarith
  have hx₂ : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa only [Nat.reduceSub, pow_one, Nat.cast_ofNat] using hasDerivAt_pow 2 x
  have hd := (hx₂.inv (pow_ne_zero 2 hne)).neg
  have hd' : HasDerivAt (fun y : ℝ => -(y ^ 2)⁻¹) (2 * (x ^ 3)⁻¹) x := by
    convert hd using 1
    field_simp [hne]
  apply hd'.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact (hasDerivAt_positiveEvaluationInverse hy).deriv

/-- Smooth real test of the vector `((Φ(-sᵢ)).re)ᵢ`. -/
noncomputable def positiveEvaluationProductTest {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∏ i, positiveEvaluationInverse (x i)

theorem contDiff_positiveEvaluationProductTest {n : ℕ} {k : ℕ∞} :
    ContDiff ℝ k (positiveEvaluationProductTest (n := n)) := by
  unfold positiveEvaluationProductTest
  exact contDiff_prod fun i _ => contDiff_positiveEvaluationInverse.comp (contDiff_apply ℝ (fun _ => ℝ) i)

theorem positiveEvaluationProductTest_eq_productProbe {n : ℕ} (g : EPlus)
    (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i) :
    positiveEvaluationProductTest (fun i => (g.1.1 (-s i : ℂ)).re) = positiveProductProbe g s := by
  apply Finset.prod_congr rfl
  intro i hi
  exact positiveEvaluationInverse_eq_inv ((show (3 / 4 : ℝ) ≤ 1 by norm_num).trans
    (positive_eval_neg_re_ge_one g (s i) (hs i)))

end LaguerrePolyaEvolutions
