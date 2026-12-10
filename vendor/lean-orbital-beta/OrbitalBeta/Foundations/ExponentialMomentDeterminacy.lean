module

public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Topology.Algebra.MvPolynomial

/-! Moment determinacy from actual positive absolute exponential moments.
Analytic continuation is used only on the genuine common integrability strip;
no equality of totalized MGFs outside that strip is assumed or asserted. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BigOperators
namespace OrbitalBeta.Foundations

/-- A positive absolute exponential moment supplies the whole open real
interval around zero inside the actual MGF integrability domain. -/
theorem Ioo_subset_interior_integrableExpSet_of_integrable_exp_abs
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} (X : Ω → ℝ) (hX : Measurable X)
    {r : ℝ} (hi : Integrable (fun x => Real.exp (r*|X x|)) ν) :
    Set.Ioo (-r) r ⊆ interior (integrableExpSet X ν) := by
  apply interior_maximal _ isOpen_Ioo
  intro t ht
  have ht' : |t| ≤ r := (abs_lt.mpr ht).le
  apply hi.mono' (Real.continuous_exp.measurable.comp (measurable_const.mul hX)).aestronglyMeasurable
  exact ae_of_all _ fun x => by
    change ‖Real.exp (t*X x)‖ ≤ Real.exp (r*|X x|)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    exact (le_abs_self (t*X x)).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ht' (abs_nonneg _))

/-- All ordinary moments determine finite real measures having some positive
absolute exponential moment each; the two radii may differ. -/
theorem measure_eq_of_exponential_abs_moments {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hμ : Integrable (fun x : ℝ => Real.exp (r*|x|)) μ)
    (hν : Integrable (fun x : ℝ => Real.exp (s*|x|)) ν)
    (hm : ∀ n : ℕ, (∫ x : ℝ, x^n ∂μ) = ∫ x : ℝ, x^n ∂ν) : μ = ν := by
  have hμ0 : (0 : ℝ) ∈ interior (integrableExpSet id μ) :=
    Ioo_subset_interior_integrableExpSet_of_integrable_exp_abs id measurable_id hμ
      ⟨neg_neg_of_pos hr,hr⟩
  have hν0 : (0 : ℝ) ∈ interior (integrableExpSet id ν) :=
    Ioo_subset_interior_integrableExpSet_of_integrable_exp_abs id measurable_id hν
      ⟨neg_neg_of_pos hs,hs⟩
  have hp := (analyticAt_complexMGF (X := id) (μ := μ) (z := 0) hμ0).hasFPowerSeriesAt
  have hq := (analyticAt_complexMGF (X := id) (μ := ν) (z := 0) hν0).hasFPowerSeriesAt
  have hder (n : ℕ) : iteratedDeriv n (complexMGF id μ) 0 = iteratedDeriv n (complexMGF id ν) 0 := by
    rw [iteratedDeriv_complexMGF hμ0 n, iteratedDeriv_complexMGF hν0 n]
    simp only [id_eq, zero_mul, Complex.exp_zero, mul_one]
    simp_rw [← Complex.ofReal_pow]
    rw [integral_complex_ofReal, integral_complex_ofReal, hm n]
  have hc : (fun n : ℕ => iteratedDeriv n (complexMGF id μ) 0/(n.factorial : ℂ)) =
      (fun n : ℕ => iteratedDeriv n (complexMGF id ν) 0/(n.factorial : ℂ)) := by
    funext n
    rw [hder n]
  rw [hc] at hp
  have hevent : complexMGF id μ =ᶠ[𝓝 (0 : ℂ)] complexMGF id ν := by
    filter_upwards [hp.eventually_hasSum, hq.eventually_hasSum] with z hzμ hzν
    simpa only [zero_add] using hzμ.unique hzν
  let S : Set ℂ := {z | z.re ∈ interior (integrableExpSet id μ) ∩ interior (integrableExpSet id ν)}
  have hμa : AnalyticOnNhd ℂ (complexMGF id μ) S :=
    fun z hz => analyticAt_complexMGF hz.1
  have hνa : AnalyticOnNhd ℂ (complexMGF id ν) S :=
    fun z hz => analyticAt_complexMGF hz.2
  have hS : IsPreconnected S :=
    (((convex_integrableExpSet (X := id) (μ := μ)).interior.inter
      (convex_integrableExpSet (X := id) (μ := ν)).interior).linear_preimage Complex.reLm).isPreconnected
  have h0 : (0 : ℂ) ∈ S := ⟨hμ0,hν0⟩
  have heq := hμa.eqOn_of_preconnected_of_eventuallyEq hνa hS h0 hevent
  apply Measure.ext_of_charFun
  funext t
  have ht : ((t : ℂ)*Complex.I) ∈ S := by
    change ((t : ℂ)*Complex.I).re ∈
      (interior (integrableExpSet id μ) ∩ interior (integrableExpSet id ν) : Set ℝ)
    simpa using (show (0 : ℝ) ∈ interior (integrableExpSet id μ) ∩
      interior (integrableExpSet id ν) from ⟨hμ0,hν0⟩)
  simpa only [complexMGF_id_mul_I] using heq ht

/-- Existential-radius probability formulation of exponential moment
uniqueness, with no common-radius premise. -/
theorem probabilityMeasure_eq_of_exponential_abs_moments {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∃ r : ℝ, 0 < r ∧ Integrable (fun x : ℝ => Real.exp (r*|x|)) μ)
    (hν : ∃ s : ℝ, 0 < s ∧ Integrable (fun x : ℝ => Real.exp (s*|x|)) ν)
    (hm : ∀ n : ℕ, (∫ x : ℝ, x^n ∂μ) = ∫ x : ℝ, x^n ∂ν) : μ = ν := by
  obtain ⟨r,hr,hri⟩ := hμ
  obtain ⟨s,hs,hsi⟩ := hν
  exact measure_eq_of_exponential_abs_moments hr hs hri hsi hm

section Normed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- A positive norm-exponential moment supplies a positive absolute
exponential moment of every actual continuous real linear projection. -/
theorem integrable_exp_abs_linearMap_of_exp_norm {μ : Measure E} (L : StrongDual ℝ E)
    {r : ℝ} (hr : 0 < r) (hi : Integrable (fun x : E => Real.exp (r*‖x‖)) μ) :
    ∃ s : ℝ, 0 < s ∧ Integrable (fun x : E => Real.exp (s*|L x|)) μ := by
  have hC : 0 < ‖L‖+1 := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  refine ⟨r/(‖L‖+1), div_pos hr hC, ?_⟩
  apply hi.mono' (by fun_prop)
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have hL : |L x| ≤ (‖L‖+1)*‖x‖ := by
      apply (show |L x| ≤ ‖L‖*‖x‖ by simpa only [Real.norm_eq_abs] using L.le_opNorm x).trans
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
    calc
      r/(‖L‖+1)*|L x| ≤ r/(‖L‖+1)*((‖L‖+1)*‖x‖) :=
        mul_le_mul_of_nonneg_left hL (div_pos hr hC).le
      _ = r*‖x‖ := by rw [← mul_assoc, div_mul_cancel₀ _ hC.ne']

/-- The actual pushforward measure of a linear projection has a positive
absolute exponential moment; the rate may depend on the projection. -/
theorem exists_exp_abs_moment_map_linearMap {μ : Measure E} (L : StrongDual ℝ E)
    (hμ : ∃ r : ℝ, 0 < r ∧ Integrable (fun x : E => Real.exp (r*‖x‖)) μ) :
    ∃ s : ℝ, 0 < s ∧ Integrable (fun y : ℝ => Real.exp (s*|y|)) (μ.map L) := by
  obtain ⟨r,hr,hi⟩ := hμ
  obtain ⟨s,hs,hsi⟩ := integrable_exp_abs_linearMap_of_exp_norm L hr hi
  refine ⟨s,hs,?_⟩
  exact (integrable_map_measure (by fun_prop) L.measurable.aemeasurable).mpr hsi

/-- Exponential norm moments and equality of every ordinary linear-projection
moment determine finite measures. This supplies finite-vector determinacy
without an inner product or a finite-dimensional instance on the vector space. -/
theorem measure_eq_of_exponential_norm_projection_moments
    [CompleteSpace E] [SecondCountableTopology E]
    {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∃ r : ℝ, 0 < r ∧ Integrable (fun x : E => Real.exp (r*‖x‖)) μ)
    (hν : ∃ s : ℝ, 0 < s ∧ Integrable (fun x : E => Real.exp (s*‖x‖)) ν)
    (hm : ∀ (L : StrongDual ℝ E) (n : ℕ),
      (∫ x : E, (L x)^n ∂μ) = ∫ x : E, (L x)^n ∂ν) : μ = ν := by
  apply Measure.ext_of_charFunDual
  funext L
  obtain ⟨r,hr,hri⟩ := exists_exp_abs_moment_map_linearMap L hμ
  obtain ⟨s,hs,hsi⟩ := exists_exp_abs_moment_map_linearMap L hν
  have heq : μ.map L = ν.map L := by
    apply measure_eq_of_exponential_abs_moments hr hs hri hsi
    intro n
    rw [integral_map L.measurable.aemeasurable (by fun_prop),
      integral_map L.measurable.aemeasurable (by fun_prop)]
    exact hm L n
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one, heq]

end Normed
end OrbitalBeta.Foundations
