module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.CharFun
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Moments.Covariance

/-!
Fixed-horizon Brownian reversal in Lemma 2.1 of arXiv:1707.09915v2.
The literal reversal is B(T-t)-B(T), and the Brownian law is asserted only
for coordinates with t≤T. No stochastic-integral or matrix-SDE reversal is
claimed here.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open ProbabilityTheory.BrownianReal
open scoped NNReal ENNReal ProbabilityTheory

namespace MatrixBougerol.BrownianTimeReversal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure P] in
/-- The literal reversed coordinates are Gaussian; no global Brownian claim is made. -/
lemma reversal_isGaussianProcess (hB : IsPreBrownianReal B P) (T : ℝ≥0) :
    IsGaussianProcess (fun t ω => B (T - t) ω - B T ω) P := by
  apply hB.isGaussianProcess.of_isGaussianProcess
  intro t
  refine ⟨{T - t, T},
    { toFun x := x ⟨T - t, by simp⟩ - x ⟨T, by simp⟩
      map_add' x y := by simp; abel
      map_smul' c x := by simp; ring }, ?_⟩
  intro ω
  rfl

omit [IsProbabilityMeasure P] in
lemma reversal_integral (hB : IsPreBrownianReal B P) (T t : ℝ≥0) :
    (∫ ω, B (T - t) ω - B T ω ∂P) = 0 := by
  rw [integral_sub (hB.integrable_eval _) (hB.integrable_eval _),
    hB.integral_eval, hB.integral_eval, sub_self]

lemma reversal_covariance (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    {s t : ℝ≥0} (hs : s ≤ T) (ht : t ≤ T) :
    cov[fun ω => B (T - s) ω - B T ω,
      fun ω => B (T - t) ω - B T ω; P] = min s t := by
  rw [covariance_fun_sub_fun_sub]
  · simp_rw [hB.covariance_eval]
    simp only [NNReal.coe_min, NNReal.coe_sub hs, NNReal.coe_sub ht]
    have hs0 : (0 : ℝ) ≤ s := s.coe_nonneg
    have ht0 : (0 : ℝ) ≤ t := t.coe_nonneg
    simp only [min_def]
    split_ifs <;> linarith
  all_goals exact (hB.isGaussianProcess.hasGaussianLaw_eval _).memLp_two

/-- Finite-dimensional Brownian reversal law, restricted to the fixed horizon. -/
lemma reversal_hasLaw (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (I : Finset ℝ≥0) (hI : ∀ t ∈ I, t ≤ T) :
    HasLaw (fun ω => I.restrict (fun t => B (T - t) ω - B T ω))
      (projectiveFamily I) P := by
  have hG := reversal_isGaussianProcess hB T
  refine ⟨.of_eval fun _ => hG.aemeasurable _, ?_⟩
  apply (MeasurableEquiv.toLp 2 (_ → ℝ)).map_measurableEquiv_injective
  rw [MeasurableEquiv.coe_toLp, ← PiLp.coe_symm_continuousLinearEquiv 2 ℝ]
  have := (hG.hasGaussianLaw I).isGaussian_map
  apply IsGaussian.ext
  · rw [integral_map, integral_map, integral_map]
    · simp only [id_eq]
      rw [ContinuousLinearEquiv.integral_comp_id_comm,
        ContinuousLinearEquiv.integral_comp_comm]
      simp only [PiLp.continuousLinearEquiv_symm_apply, integral_id_projectiveFamily,
        WithLp.toLp_zero, WithLp.toLp_eq_zero]
      congr with i
      rw [eval_integral]
      · exact reversal_integral hB T i
      · exact fun _ => (hG.hasGaussianLaw_eval _).integrable
    any_goals fun_prop
    exact .of_eval fun _ => hG.aemeasurable _
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_of_isSymm isPosSemidef_covarianceBilin.isSymm
      isPosSemidef_covarianceBilin.isSymm fun x => ?_
    simp only [ContinuousLinearMap.toBilinForm_apply]
    rw [PiLp.coe_symm_continuousLinearEquiv, covarianceBilin_apply_pi, covarianceBilin_apply_pi]
    · congrm ∑ i, ∑ j, _ * ?_
      rw [covariance_eval_projectiveFamily, covariance_map]
      · exact reversal_covariance hB T (hI i i.2) (hI j j.2)
      any_goals exact Measurable.aestronglyMeasurable (by fun_prop)
      exact .of_eval fun _ => hG.aemeasurable _
    · exact fun i => (IsGaussian.hasGaussianLaw_id.eval i).memLp_two
    · exact fun i => ((hG.hasGaussianLaw I).isGaussian_map.hasGaussianLaw_id.eval i).memLp_two

omit [IsProbabilityMeasure P] in
/-- Brownian continuity is preserved on the finite reversal interval. -/
lemma reversal_continuousOn (hB : IsBrownianReal B P) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ContinuousOn (fun t : ℝ≥0 => B (T - t) ω - B T ω)
      (Set.Icc 0 T) := by
  filter_upwards [hB.cont] with ω hω
  have hT : Continuous (fun t : ℝ≥0 => T - t) := by fun_prop
  exact ((hω.comp hT).sub continuous_const).continuousOn

omit [IsProbabilityMeasure P] in
/-- Reversing independent whole paths preserves independence on the finite horizon. -/
lemma indepFun_reversed_paths {C : ℝ≥0 → Ω → ℝ}
    (hBC : IndepFun (fun ω t => B t ω) (fun ω t => C t ω) P)
    (T : ℝ≥0) :
    IndepFun
      (fun ω (t : Set.Icc (0 : ℝ≥0) T) => B (T - t) ω - B T ω)
      (fun ω (t : Set.Icc (0 : ℝ≥0) T) => C (T - t) ω - C T ω) P := by
  exact hBC.comp
    (φ := fun x : ℝ≥0 → ℝ => fun t : Set.Icc (0 : ℝ≥0) T => x (T - t) - x T)
    (ψ := fun x : ℝ≥0 → ℝ => fun t : Set.Icc (0 : ℝ≥0) T => x (T - t) - x T)
    (by fun_prop) (by fun_prop)

end MatrixBougerol.BrownianTimeReversal
