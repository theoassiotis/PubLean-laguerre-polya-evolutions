module

public import MatrixBougerol.BrownianTimeReversal
public import MatrixBougerol.JointBrownianFiltration
public import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A full Brownian extension of fixed-horizon reversal

The source reversal on `[0,T]` is extended past `T` with the original future
increments. The extension is an auxiliary Brownian process; it does not
change the finite-horizon process in Lemma 2.1. No matrix-SDE or stochastic
integral reversal is asserted here.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace MatrixBougerol.ExtendedBrownianReversal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {B : ℝ≥0 → Ω → ℝ}

/-- Literal reversal through time `T`, followed by the original future
increments, starting from the reversed terminal value. -/
noncomputable def extendedReversal (B : ℝ≥0 → Ω → ℝ) (T t : ℝ≥0) (ω : Ω) : ℝ :=
  if t ≤ T then B (T - t) ω - B T ω else B t ω - 2 * B T ω

theorem extendedReversal_of_le (T : ℝ≥0) {t : ℝ≥0} (ht : t ≤ T) (ω : Ω) :
    extendedReversal B T t ω = B (T - t) ω - B T ω := ite_eq_left ht

theorem extendedReversal_of_gt (T : ℝ≥0) {t : ℝ≥0} (ht : T < t) (ω : Ω) :
    extendedReversal B T t ω = B t ω - 2 * B T ω := ite_eq_right (not_le_of_gt ht)

theorem extendedReversal_isGaussianProcess (hB : IsPreBrownianReal B P) (T : ℝ≥0) :
    IsGaussianProcess (extendedReversal B T) P := by
  apply hB.isGaussianProcess.of_isGaussianProcess
  intro t
  by_cases ht : t ≤ T
  · refine ⟨{T - t, T},
      { toFun x := x ⟨T - t, by simp⟩ - x ⟨T, by simp⟩
        map_add' x y := by simp; abel
        map_smul' c x := by simp; ring }, ?_⟩
    intro ω
    exact extendedReversal_of_le T ht ω
  · refine ⟨{t, T},
      { toFun x := x ⟨t, by simp⟩ - 2 * x ⟨T, by simp⟩
        map_add' x y := by simp; ring
        map_smul' c x := by simp; ring }, ?_⟩
    intro ω
    exact ite_eq_right ht

theorem extendedReversal_integral (hB : IsPreBrownianReal B P) (T t : ℝ≥0) :
    (∫ ω, extendedReversal B T t ω ∂P) = 0 := by
  by_cases ht : t ≤ T
  · simp only [extendedReversal, ht, ite_true]
    rw [integral_sub (hB.integrable_eval _) (hB.integrable_eval _),
      hB.integral_eval, hB.integral_eval, sub_self]
  · simp only [extendedReversal, ht, ite_false]
    rw [integral_sub (hB.integrable_eval _) ((hB.integrable_eval _).const_mul 2),
      integral_const_mul, hB.integral_eval, hB.integral_eval, mul_zero, sub_self]

theorem covariance_linear_combination (hB : IsPreBrownianReal B P)
    (T u v : ℝ≥0) (a b : ℝ) :
    cov[fun ω => B u ω - a * B T ω, fun ω => B v ω - b * B T ω; P] =
      (min u v : ℝ≥0) - b * (min u T : ℝ≥0) - a * (min T v : ℝ≥0) +
        a * b * (T : ℝ) := by
  let : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  rw [covariance_fun_sub_fun_sub
    (hB.isGaussianProcess.hasGaussianLaw_eval u).memLp_two
    ((hB.isGaussianProcess.hasGaussianLaw_eval T).memLp_two.const_mul a)
    (hB.isGaussianProcess.hasGaussianLaw_eval v).memLp_two
    ((hB.isGaussianProcess.hasGaussianLaw_eval T).memLp_two.const_mul b)]
  simp_rw [covariance_const_mul_left, covariance_const_mul_right, hB.covariance_eval]
  simp only [min_self]
  ring

theorem extendedReversal_covariance (hB : IsPreBrownianReal B P) (T s t : ℝ≥0) :
    cov[extendedReversal B T s, extendedReversal B T t; P] = (min s t : ℝ≥0) := by
  let : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  change cov[fun ω => extendedReversal B T s ω, fun ω => extendedReversal B T t ω; P] = (min s t : ℝ≥0)
  by_cases hs : s ≤ T
  · by_cases ht : t ≤ T
    · simpa only [extendedReversal, hs, ht, ite_true] using
        BrownianTimeReversal.reversal_covariance hB T hs ht
    · have hc := covariance_linear_combination hB T (T - s) t 1 2
      simp only [one_mul] at hc
      simp only [extendedReversal, hs, ht, ite_true, ite_false]
      rw [hc]
      simp only [NNReal.coe_min, NNReal.coe_sub hs]
      have hsR : (s : ℝ) ≤ T := hs
      have htR : (T : ℝ) < t := lt_of_not_ge ht
      have hs0 : (0 : ℝ) ≤ s := s.coe_nonneg
      simp only [min_def]
      split_ifs <;> linarith
  · by_cases ht : t ≤ T
    · rw [covariance_comm]
      have hc := covariance_linear_combination hB T (T - t) s 1 2
      simp only [one_mul] at hc
      simp only [extendedReversal, hs, ht, ite_true, ite_false]
      rw [hc]
      simp only [NNReal.coe_min, NNReal.coe_sub ht]
      have hsR : (T : ℝ) < s := lt_of_not_ge hs
      have htR : (t : ℝ) ≤ T := ht
      have ht0 : (0 : ℝ) ≤ t := t.coe_nonneg
      simp only [min_def]
      split_ifs <;> linarith
    · simp only [extendedReversal, hs, ht, ite_false]
      rw [covariance_linear_combination hB T s t 2 2]
      simp only [NNReal.coe_min]
      have hsR : (T : ℝ) < s := lt_of_not_ge hs
      have htR : (T : ℝ) < t := lt_of_not_ge ht
      simp only [min_def]
      split_ifs <;> linarith

/-- The explicit full extension has Brownian finite-dimensional laws,
derived solely from the original Brownian finite-dimensional laws. -/
theorem extendedReversal_isPreBrownianReal (hB : IsPreBrownianReal B P) (T : ℝ≥0) :
    IsPreBrownianReal (extendedReversal B T) P := by
  apply (extendedReversal_isGaussianProcess hB T).isPreBrownianReal_of_covariance
  · exact extendedReversal_integral hB T
  · intro s t hst
    rw [extendedReversal_covariance hB T, min_eq_left hst]

/-- Original almost-sure continuity and `B(0)=0` glue the two branches. -/
theorem extendedReversal_isBrownianReal (hB : IsBrownianReal B P) (T : ℝ≥0) :
    IsBrownianReal (extendedReversal B T) P where
  toIsPreBrownianReal := extendedReversal_isPreBrownianReal hB.toIsPreBrownianReal T
  cont := by
    filter_upwards [hB.cont, hB.eval_zero_ae_eq_zero] with ω hω hzero
    have hT : Continuous (fun t : ℝ≥0 => T - t) := by fun_prop
    apply Continuous.if ?_ ((hω.comp hT).sub continuous_const)
      (hω.sub (continuous_const.mul continuous_const))
    intro t ht
    have he : t = T := Set.mem_singleton_iff.mp (frontier_Iic_subset T ht)
    subst t
    change B (T - T) ω - B T ω = B T ω - 2 * B T ω
    simp only [tsub_self, hzero]
    ring

theorem measurable_extendedReversal_eval (mB : ∀ t, Measurable (B t)) (T t : ℝ≥0) :
    Measurable (extendedReversal B T t) := by
  change Measurable (fun ω => extendedReversal B T t ω)
  by_cases ht : t ≤ T
  · simpa only [extendedReversal, ht, ite_true] using (mB (T - t)).fun_sub (mB T)
  · simpa only [extendedReversal, ht, ite_false] using
      (mB t).fun_sub (measurable_const.fun_mul (mB T))

/-- The full path transformation is measurable in the coordinate sigma algebra. -/
theorem measurable_extendedReversal_transform (T : ℝ≥0) :
    Measurable (fun x : ℝ≥0 → ℝ => fun t =>
      if t ≤ T then x (T - t) - x T else x t - 2 * x T) := by
  apply Measurable.of_eval
  intro t
  by_cases ht : t ≤ T
  · simp only [ht, ite_true]
    exact (measurable_pi_apply (T - t)).sub (measurable_pi_apply T)
  · simp only [ht, ite_false]
    exact (measurable_pi_apply t).sub (measurable_const.mul (measurable_pi_apply T))

theorem indepFun_extendedReversed_paths {C : ℝ≥0 → Ω → ℝ}
    (hBC : IndepFun (fun ω t => B t ω) (fun ω t => C t ω) P) (T : ℝ≥0) :
    IndepFun (fun ω t => extendedReversal B T t ω)
      (fun ω t => extendedReversal C T t ω) P := by
  exact hBC.comp
    (φ := fun x : ℝ≥0 → ℝ => fun t =>
      if t ≤ T then x (T - t) - x T else x t - 2 * x T)
    (ψ := fun x : ℝ≥0 → ℝ => fun t =>
      if t ≤ T then x (T - t) - x T else x t - 2 * x T)
    (measurable_extendedReversal_transform T) (measurable_extendedReversal_transform T)

/-- The extended reversals have joint increment independence relative to
their actual common natural filtration; no past-independence premise is added. -/
theorem extendedReversal_joint_increment_indep_past {C : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (hC : IsPreBrownianReal C P)
    (mB : ∀ t, Measurable (B t)) (mC : ∀ t, Measurable (C t))
    (hBC : IndepFun (fun ω t => B t ω) (fun ω t => C t ω) P)
    (T : ℝ≥0) {s t : ℝ≥0} (hst : s ≤ t) :
    Indep
      (MeasurableSpace.comap (fun ω =>
        (extendedReversal B T t ω - extendedReversal B T s ω,
          extendedReversal C T t ω - extendedReversal C T s ω)) inferInstance)
      (JointBrownianFiltration.jointFiltration
        (fun u => measurable_extendedReversal_eval mB T u)
        (fun u => measurable_extendedReversal_eval mC T u) s) P := by
  let : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  exact JointBrownianFiltration.joint_increment_indep_past
    (extendedReversal_isPreBrownianReal hB T) (extendedReversal_isPreBrownianReal hC T)
    (fun u => measurable_extendedReversal_eval mB T u)
    (fun u => measurable_extendedReversal_eval mC T u)
    (indepFun_extendedReversed_paths hBC T) hst

end MatrixBougerol.ExtendedBrownianReversal
