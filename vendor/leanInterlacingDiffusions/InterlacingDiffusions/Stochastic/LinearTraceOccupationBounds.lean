module

public import InterlacingDiffusions.Stochastic.LinearTraceOccupationMeasure
public import InterlacingDiffusions.Reflection.StieltjesPrimitive
public import InterlacingDiffusions.Stochastic.VectorItoFiniteVariationLocal
public import InterlacingDiffusions.Stochastic.StoppedCanonicalLocalIto
import Mathlib.Tactic

/-! Pathwise bounds for the actual drift, signed regulator and quadratic terms
of the linear-trace square-root test. Actual regulator variation is retained. -/

set_option maxSynthPendingDepth 4
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic
namespace LinearTraceOccupation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The actual quadratic variation density of the diagonal linear trace. -/
def quadratic (c : ι → ℝ) (K : ι → ℝ) : ℝ := ∑ i, c i ^ 2 * K i ^ 2

omit [DecidableEq ι] in
lemma quadratic_nonneg (c K : ι → ℝ) : 0 ≤ quadratic c K :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

omit [DecidableEq ι] in
lemma quadratic_bound (c K : ι → ℝ) (C : ι → ℝ≥0) (hb : ∀ i, ‖K i‖ ≤ (C i : ℝ)) :
    quadratic c K ≤ ∑ i, c i ^ 2 * (C i : ℝ)^2 := by
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg (c i))
  simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (C i).coe_nonneg).mpr
    (by simpa only [Real.norm_eq_abs] using hb i)

lemma drift_integral_bound (c : ι → ℝ) (d ε : ℝ) (hε : 0 < ε)
    (X : ℝ≥0 → ι → ℝ) (a : ℝ≥0 → ι → ℝ) (T : ℝ≥0) (i : ι)
    (ha : IntervalIntegrable (fun r : ℝ => a r.toNNReal i) volume 0 T) :
    ‖∫ r in Ioc (0 : ℝ) (T : ℝ), vectorPartial (test c d ε) i (X r.toNNReal) * a r.toNNReal i‖ ≤
      ∫ r in Ioc (0 : ℝ) (T : ℝ), |c i * a r.toNNReal i| := by
  have hi : IntegrableOn (fun r : ℝ => |c i * a r.toNNReal i|) (Ioc (0 : ℝ) (T : ℝ)) volume :=
    (ha.def'.mono_set (by rw [uIoc_of_le T.coe_nonneg])).const_mul (c i) |>.abs
  apply norm_integral_le_of_norm_le hi
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (partial_test_abs_le c d ε hε _ i) (abs_nonneg _)

lemma stieltjes_integral_bound (c : ι → ℝ) (d ε : ℝ) (hε : 0 < ε)
    (X : ℝ≥0 → ι → ℝ) (hX : Continuous X) (k : StieltjesFunction ℝ≥0) (T : ℝ≥0) (i : ι) :
    ‖∫ t in Icc (0 : ℝ≥0) T, vectorPartial (test c d ε) i (X t) ∂k.measure‖ ≤
      |c i| * (k T - k 0) := by
  have hc : Continuous (fun t => vectorPartial (test c d ε) i (X t)) :=
    (vectorPartial_continuous (test c d ε) (contDiff_test c d ε hε) i).comp hX
  have hh := Reflection.norm_stieltjesPrimitive_increment_le k hc.continuousOn
    (show (0 : ℝ≥0) ≤ T from bot_le) (show T ≤ T from le_rfl)
    (C := |c i|) (fun t _ => by simpa only [Real.norm_eq_abs] using partial_test_abs_le c d ε hε (X t) i)
  rw [Reflection.stieltjesPrimitive_zero, sub_zero] at hh
  exact hh

lemma quadratic_integral_eq {Ω : Type*} (c : ι → ℝ) (d ε : ℝ) (hε : 0 < ε)
    (X K : ℝ≥0 → Ω → ι → ℝ) (ρ : Ω → ℝ≥0) (ω : Ω)
    (hX : Continuous (fun t => X t ω)) (hK : Continuous (fun t => K t ω)) :
    (∑ i, ∫ r in Ioc (0 : ℝ) (ρ ω : ℝ),
      vectorSecondPartial (test c d ε) i i (X r.toNNReal ω) * K r.toNNReal ω i ^ 2) =
      curvatureIntegral (fun t ω => trace c d (X t ω)) (fun t ω => quadratic c (K t ω)) ρ ε ω := by
  have hi (i : ι) : IntegrableOn (fun r : ℝ =>
      vectorSecondPartial (test c d ε) i i (X r.toNNReal ω) * K r.toNNReal ω i ^ 2)
      (Ioc (0 : ℝ) (ρ ω : ℝ)) volume := by
    exact ((((vectorSecondPartial_continuous (test c d ε) (contDiff_test c d ε hε) i i).comp hX).mul
      (((continuous_apply i).comp hK).pow 2)).comp continuous_real_toNNReal).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r _
  simp only [secondPartial_test c d ε hε, quadratic, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end LinearTraceOccupation
end InterlacingDiffusions.Stochastic
