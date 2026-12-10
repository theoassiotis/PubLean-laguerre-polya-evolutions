module

public import InterlacingDiffusions.Kernel.KilledTimeContinuity
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Tactic

/-! Uniqueness for the actual positive-time Laplace integrals in the
Siegmund-duality resolvent argument. Integer rates suffice by Weierstrass
approximation after pushing the finite exponentially weighted measures to
[0,1]. Right continuity then recovers equality at each positive time. -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Topology NNReal ENNReal CompactlySupported Polynomial

namespace InterlacingDiffusions

private theorem continuous_integral_compactContinuousMap {K : Type*}
    [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsFiniteMeasure μ] :
    Continuous (fun f : C(K, ℝ) => ∫ x, f x ∂μ) := by
  let L : ℝ≥0 := ⟨μ.real univ, ENNReal.toReal_nonneg⟩
  suffices LipschitzWith L (fun f : C(K, ℝ) => ∫ x, f x ∂μ) from this.continuous
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro f g
  have hf : Integrable (fun x => f x) μ := (BoundedContinuousFunction.mkOfCompact f).integrable μ
  have hg : Integrable (fun x => g x) μ := (BoundedContinuousFunction.mkOfCompact g).integrable μ
  rw [dist_eq_norm, dist_eq_norm, ← integral_sub hf hg]
  have h := norm_integral_le_of_norm_le_const (μ := μ) (C := ‖f - g‖)
    (Filter.Eventually.of_forall fun x => (f - g).norm_coe_le_norm x)
  exact h.trans_eq (show _ = (L : ℝ) * ‖f - g‖ from mul_comm _ _)

/-- The moments of two finite measures on the actual compact interval [0,1]
determine the measures, by ordinary polynomial approximation. -/
theorem measure_eq_of_unitInterval_moments
    (μ ν : Measure (Icc (0 : ℝ) 1)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n : ℕ, (∫ x, (x : ℝ)^n ∂μ) = ∫ x, (x : ℝ)^n ∂ν) : μ = ν := by
  have hi (p : ℝ[X]) (η : Measure (Icc (0 : ℝ) 1)) [IsFiniteMeasure η] :
      Integrable (fun x : Icc (0 : ℝ) 1 => p.eval (x : ℝ)) η :=
    (BoundedContinuousFunction.mkOfCompact (p.toContinuousMapOn _)).integrable η
  have hp (p : ℝ[X]) :
      (∫ x : Icc (0 : ℝ) 1, p.eval (x : ℝ) ∂μ) = ∫ x : Icc (0 : ℝ) 1, p.eval (x : ℝ) ∂ν := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [Polynomial.eval_add, integral_add (hi p μ) (hi q μ), integral_add (hi p ν) (hi q ν), hp, hq]
    | monomial n c =>
      simp only [Polynomial.eval_monomial, integral_const_mul, h n]
  let E : Set C(Icc (0 : ℝ) 1, ℝ) := {f | (∫ x, f x ∂μ) = ∫ x, f x ∂ν}
  have hClosed : IsClosed E :=
    isClosed_eq (continuous_integral_compactContinuousMap μ) (continuous_integral_compactContinuousMap ν)
  have hSub : (polynomialFunctions (Icc (0 : ℝ) 1) : Set C(Icc (0 : ℝ) 1, ℝ)) ⊆ E := by
    rw [polynomialFunctions_coe]
    rintro _ ⟨p, rfl⟩
    exact hp p
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  have hAll := closure_minimal hSub hClosed (continuousMap_mem_polynomialFunctions_closure
    (0 : ℝ) 1 f.toContinuousMap)
  exact hAll

private def negExpUnit (t : ℝ) : Icc (0 : ℝ) 1 :=
  ⟨Real.exp (-max t 0), (Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _))⟩

private theorem negExpUnit_measurable : Measurable negExpUnit :=
  ((continuous_neg.comp (continuous_id.max continuous_const)).rexp.subtype_mk _).measurable

private def negLogUnit (x : Icc (0 : ℝ) 1) : ℝ := -Real.log x

private theorem negLogUnit_measurable : Measurable negLogUnit :=
  (Real.measurable_log.comp measurable_subtype_coe).neg

private theorem negLog_negExpUnit_of_pos {t : ℝ} (ht : 0 < t) :
    negLogUnit (negExpUnit t) = t := by
  simp [negLogUnit, negExpUnit, max_eq_left ht.le]

private def laplaceWeightedMeasure (f : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity (fun t => ENNReal.ofReal (Real.exp (-t) * f t))

private theorem laplaceWeightedMeasure_isFinite {f : ℝ → ℝ} (hf : Measurable f)
    {C : ℝ} (hb : ∀ t, 0 ≤ f t ∧ f t ≤ C) : IsFiniteMeasure (laplaceWeightedMeasure f) := by
  have hi : Integrable (fun t => Real.exp (-t) * f t) (volume.restrict (Ioi (0 : ℝ))) :=
    (integrableOn_exp_neg_Ioi 0).mul_bdd hf.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => by simpa [Real.norm_eq_abs, abs_of_nonneg (hb t).1] using (hb t).2)
  constructor
  rw [laplaceWeightedMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi]
  · exact ENNReal.ofReal_lt_top
  · exact Filter.Eventually.of_forall fun t => mul_nonneg (Real.exp_pos _).le (hb t).1

private theorem moment_negExpUnit_map {f : ℝ → ℝ} (hf : Measurable f)
    (hn : ∀ t, 0 ≤ f t) (n : ℕ) :
    (∫ s : Icc (0 : ℝ) 1, (s : ℝ)^n ∂Measure.map negExpUnit (laplaceWeightedMeasure f)) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-((n : ℝ) + 1) * t) * f t := by
  have hPow : Measurable (fun s : Icc (0 : ℝ) 1 => (s : ℝ)^n) :=
    measurable_subtype_coe.pow_const n
  rw [integral_map negExpUnit_measurable.aemeasurable hPow.aestronglyMeasurable,
    laplaceWeightedMeasure, integral_withDensity_eq_integral_toReal_smul
      (by fun_prop) (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0 < t at ht
  change (ENNReal.ofReal (Real.exp (-t) * f t)).toReal * (Real.exp (-max t 0))^n = _
  rw [ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le (hn t)), max_eq_left ht.le,
    mul_right_comm, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 2
  ring

private theorem map_negLogUnit_negExpUnit (f : ℝ → ℝ) :
    Measure.map negLogUnit (Measure.map negExpUnit (laplaceWeightedMeasure f)) =
      laplaceWeightedMeasure f := by
  rw [Measure.map_map negLogUnit_measurable negExpUnit_measurable]
  conv_rhs => rw [← Measure.map_id (μ := laplaceWeightedMeasure f)]
  apply Measure.map_congr
  have h := (withDensity_absolutelyContinuous (volume.restrict (Ioi (0 : ℝ)))
    (fun t => ENNReal.ofReal (Real.exp (-t) * f t))) (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [h] with t ht using negLog_negExpUnit_of_pos ht

/-- Equality of positive-time Laplace integrals at integer rates yields
equality almost everywhere for bounded measurable nonnegative responses. -/
theorem ae_eq_of_positive_laplace_moments {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    {C : ℝ} (hfB : ∀ t, 0 ≤ f t ∧ f t ≤ C) (hgB : ∀ t, 0 ≤ g t ∧ g t ≤ C)
    (h : ∀ n : ℕ,
      (∫ t in Ioi (0 : ℝ), Real.exp (-((n : ℝ) + 1) * t) * f t) =
        ∫ t in Ioi (0 : ℝ), Real.exp (-((n : ℝ) + 1) * t) * g t) :
    f =ᵐ[volume.restrict (Ioi (0 : ℝ))] g := by
  let : IsFiniteMeasure (laplaceWeightedMeasure f) := laplaceWeightedMeasure_isFinite hf hfB
  let : IsFiniteMeasure (laplaceWeightedMeasure g) := laplaceWeightedMeasure_isFinite hg hgB
  have hMap : Measure.map negExpUnit (laplaceWeightedMeasure f) =
      Measure.map negExpUnit (laplaceWeightedMeasure g) := by
    apply measure_eq_of_unitInterval_moments
    intro n
    rw [moment_negExpUnit_map hf (fun t => (hfB t).1),
      moment_negExpUnit_map hg (fun t => (hgB t).1)]
    exact h n
  have hmeas : laplaceWeightedMeasure f = laplaceWeightedMeasure g := by
    rw [← map_negLogUnit_negExpUnit f, ← map_negLogUnit_negExpUnit g, hMap]
  have hfm : Measurable (fun t => ENNReal.ofReal (Real.exp (-t) * f t)) := by fun_prop
  have hgm : Measurable (fun t => ENNReal.ofReal (Real.exp (-t) * g t)) := by fun_prop
  have hd := (withDensity_eq_iff_of_sigmaFinite hfm.aemeasurable hgm.aemeasurable).mp hmeas
  filter_upwards [hd] with t ht
  have ht' := congrArg ENNReal.toReal ht
  rw [ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le (hfB t).1),
    ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le (hgB t).1)] at ht'
  exact mul_left_cancel₀ (Real.exp_pos _).ne' ht'

/-- The right-continuous responses are equal at every positive time. -/
theorem eq_of_positive_laplace_moments {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    {C : ℝ} (hfB : ∀ t, 0 ≤ f t ∧ f t ≤ C) (hgB : ∀ t, 0 ≤ g t ∧ g t ≤ C)
    (h : ∀ n : ℕ,
      (∫ t in Ioi (0 : ℝ), Real.exp (-((n : ℝ) + 1) * t) * f t) =
        ∫ t in Ioi (0 : ℝ), Real.exp (-((n : ℝ) + 1) * t) * g t)
    {t : ℝ} (ht : 0 < t)
    (hfr : Tendsto f (𝓝[>] t) (𝓝 (f t))) (hgr : Tendsto g (𝓝[>] t) (𝓝 (g t))) :
    f t = g t :=
  eq_of_ae_eq_rightContinuous ht hfr hgr (ae_eq_of_positive_laplace_moments hf hg hfB hgB h)

end InterlacingDiffusions
