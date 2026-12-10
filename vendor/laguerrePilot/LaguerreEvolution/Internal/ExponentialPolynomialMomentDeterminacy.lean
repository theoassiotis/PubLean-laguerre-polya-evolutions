module

public import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Tactic
/-! Moment determinacy from a genuine exponential-integrability neighborhood. -/
public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace LaguerreGeneral.Internal
lemma scalar_char_integral_eq_of_moments
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (X : Ω → ℝ) (Y : Ξ → ℝ)
    (hX : 0 ∈ interior (integrableExpSet X μ))
    (hY : 0 ∈ interior (integrableExpSet Y ν))
    (hm : ∀ k : ℕ, (∫ ω, X ω ^ k ∂μ) = ∫ ω, Y ω ^ k ∂ν) :
    (∫ ω, Complex.exp ((X ω : ℂ) * Complex.I) ∂μ) =
      ∫ ω, Complex.exp ((Y ω : ℂ) * Complex.I) ∂ν := by
  have hd : ∀ k : ℕ,
      iteratedDeriv k (complexMGF X μ) 0 = iteratedDeriv k (complexMGF Y ν) 0 := by
    intro k
    rw [iteratedDeriv_complexMGF (by simpa using hX),
      iteratedDeriv_complexMGF (by simpa using hY)]
    simp only [zero_mul, Complex.exp_zero, mul_one]
    norm_cast
    exact hm k
  have hpX := (analyticAt_complexMGF (by simpa using hX : (0 : ℂ).re ∈ interior (integrableExpSet X μ))).hasFPowerSeriesAt
  have hpY := (analyticAt_complexMGF (by simpa using hY : (0 : ℂ).re ∈ interior (integrableExpSet Y ν))).hasFPowerSeriesAt
  have heq : complexMGF X μ =ᶠ[𝓝 (0 : ℂ)] complexMGF Y ν := by
    filter_upwards [hpX.eventually_hasSum_sub,hpY.eventually_hasSum_sub] with z hz hz'
    exact hz.unique (by simpa only [hd] using hz')
  let U : Set ℂ := {z | z.re ∈ interior (integrableExpSet X μ) ∩ interior (integrableExpSet Y ν)}
  have hc : IsPreconnected U :=
    ((convex_integrableExpSet (X := X) (μ := μ)).interior.inter
      (convex_integrableExpSet (X := Y) (μ := ν)).interior).linear_preimage Complex.reLm |>.isPreconnected
  have hA : AnalyticOnNhd ℂ (complexMGF X μ) U :=
    analyticOnNhd_complexMGF.mono fun z hz => hz.1
  have hB : AnalyticOnNhd ℂ (complexMGF Y ν) U :=
    analyticOnNhd_complexMGF.mono fun z hz => hz.2
  have h0 : (0 : ℂ) ∈ U := by exact ⟨by simpa using hX,by simpa using hY⟩
  have hi : Complex.I ∈ U := by exact ⟨by simpa using hX,by simpa using hY⟩
  have h := hA.eqOn_of_preconnected_of_eventuallyEq hB hc h0 heq hi
  simpa only [complexMGF, mul_comm Complex.I] using h
end LaguerreGeneral.Internal

namespace LaguerreGeneral.Internal
open scoped BigOperators

lemma zero_mem_interior_integrableExpSet_of_exp_norm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    (L : E →L[ℝ] ℝ) (ε : ℝ) (hε : 0 < ε)
    (hExp : Integrable (fun x => Real.exp (ε * ‖x‖)) μ) :
    0 ∈ interior (integrableExpSet L μ) := by
  rw [mem_interior_iff_mem_nhds, mem_nhds_iff_exists_Ioo_subset]
  have hd : 0 < ε / (‖L‖ + 1) := div_pos hε (by positivity)
  refine ⟨-(ε / (‖L‖ + 1)), ε / (‖L‖ + 1), ⟨neg_neg_of_pos hd,hd⟩, ?_⟩
  intro t ht
  change Integrable (fun x => Real.exp (t * L x)) μ
  apply hExp.mono' (by fun_prop)
  apply Filter.Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  have ht' : |t| < ε / (‖L‖ + 1) := abs_lt.mpr ht
  have hc : |t| * ‖L‖ ≤ ε := by
    have h := (lt_div_iff₀ (by positivity : 0 < ‖L‖+1)).mp ht'
    nlinarith [abs_nonneg t]
  calc
    t * L x ≤ |t * L x| := le_abs_self _
    _ = |t| * ‖L x‖ := by rw [abs_mul,Real.norm_eq_abs]
    _ ≤ |t| * (‖L‖ * ‖x‖) := mul_le_mul_of_nonneg_left (L.le_opNorm x) (abs_nonneg t)
    _ ≤ ε * ‖x‖ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc (norm_nonneg x)

lemma linear_functional_eq_polynomial (n : ℕ) (L : (Fin n → ℝ) →L[ℝ] ℝ)
    (x : Fin n → ℝ) :
    MvPolynomial.eval x (∑ i, MvPolynomial.C (L (Pi.single i 1)) * MvPolynomial.X i) = L x := by
  have hx : x = ∑ i, x i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  simp only [map_sum,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X]
  conv_rhs => rw [hx]
  simp only [map_sum,map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma realPi_measure_eq_of_polynomial_moments_exp_norm (n : ℕ)
    (μ ν : Measure (Fin n → ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (hμ : Integrable (fun x => Real.exp (ε * ‖x‖)) μ)
    (hν : Integrable (fun x => Real.exp (δ * ‖x‖)) ν)
    (hm : ∀ p : MvPolynomial (Fin n) ℝ,
      (∫ x, MvPolynomial.eval x p ∂μ) = ∫ x, MvPolynomial.eval x p ∂ν) : μ = ν := by
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_apply,charFunDual_apply]
  apply scalar_char_integral_eq_of_moments L L
    (zero_mem_interior_integrableExpSet_of_exp_norm L ε hε hμ)
    (zero_mem_interior_integrableExpSet_of_exp_norm L δ hδ hν)
  intro k
  have h := hm ((∑ i, MvPolynomial.C (L (Pi.single i 1)) * MvPolynomial.X i)^k)
  simpa only [map_pow,linear_functional_eq_polynomial] using h

end LaguerreGeneral.Internal
