module

public import HuaPickrell.ScalarMoments
public import LaguerreEvolution.Internal.LaguerreMomentEquations
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic

/-! Genuine polynomial Dynkin equations for the actual scalar strong paths.
Finite expected noise energy is proved from the Gaussian Lamperti bounds. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

namespace HuaPickrell
namespace ScalarMoments

open LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

noncomputable def affinePolynomialGenerator (c d : ℝ) (p : Polynomial ℝ) : Polynomial ℝ :=
  (1 + Polynomial.X ^ 2) * p.derivative.derivative +
    (Polynomial.C c * Polynomial.X + Polynomial.C d) * p.derivative

theorem sigma_sq (z : ℝ) : sigma z ^ 2 = 2 * (1 + z ^ 2) := by
  rw [sigma, Real.sq_sqrt (by unfold a; positivity)]
  rfl

theorem polynomial_iteratedDeriv_two (p : Polynomial ℝ) (z : ℝ) :
    iteratedDeriv 2 (fun y => p.eval y) z = p.derivative.derivative.eval z := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have he : deriv (fun y => p.eval y) = fun y => p.derivative.eval y :=
    funext fun y => p.deriv
  rw [he]
  exact p.derivative.deriv

theorem affinePolynomialGenerator_eval (c d : ℝ) (p : Polynomial ℝ) (z : ℝ) :
    (affinePolynomialGenerator c d p).eval z =
      deriv (fun y => p.eval y) z * (c * z + d) +
        (1 / 2 : ℝ) * (iteratedDeriv 2 (fun y => p.eval y) z * sigma z ^ 2) := by
  simp only [affinePolynomialGenerator, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.deriv, polynomial_iteratedDeriv_two, sigma_sq]
  ring

/-- The differentiated polynomial noise has finite expected horizon energy. -/
theorem affine_polynomial_noise_energy (D : BrownianBasis 1 Ω μ) (c d x : ℝ)
    (X : Time → Ω → ℝ) (hX : IsScalarSolution (fun z => c * z + d) D x X)
    (p : Polynomial ℝ) (T : Time) :
    Integrable (fun z => horizonIntegrand
      (fun t ω => deriv (fun y => p.eval y) (X t ω) * sigma (X t ω)) T z ^ 2)
      (volume.prod μ) := by
  let q : Polynomial ℝ := Polynomial.C 2 * (1 + Polynomial.X ^ 2) * p.derivative ^ 2
  have h := affine_polynomial_horizon_integrable D c d x X hX T q
  have he : (fun z => horizonIntegrand
      (fun t ω => deriv (fun y => p.eval y) (X t ω) * sigma (X t ω)) T z ^ 2) =
      horizonIntegrand (fun t ω => q.eval (X t ω)) T := by
    funext z
    by_cases hz : z ∈ itoTimeWindow T
    · simp only [horizonIntegrand, indicator_of_mem hz, q, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_one,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.deriv, mul_pow, sigma_sq]
      ring
    · simp only [horizonIntegrand, indicator_of_notMem hz, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
  rwa [he]

private theorem polynomial_generator_time_integral (c d : ℝ) (p : Polynomial ℝ)
    (Y : Time → ℝ) (hY : Continuous Y) (T : Time) :
    (∫ r in Ioc (0 : ℝ) (T : ℝ), deriv (fun y => p.eval y) (Y r.toNNReal) *
      (c * Y r.toNNReal + d)) +
      (1 / 2 : ℝ) * ∫ r in Ioc (0 : ℝ) (T : ℝ),
        iteratedDeriv 2 (fun y => p.eval y) (Y r.toNNReal) * sigma (Y r.toNNReal) ^ 2 =
      ∫ r in Ioc (0 : ℝ) (T : ℝ), (affinePolynomialGenerator c d p).eval (Y r.toNNReal) := by
  have hD : Continuous (fun r : ℝ => deriv (fun y => p.eval y) (Y r.toNNReal) *
      (c * Y r.toNNReal + d)) := by
    simp only [Polynomial.deriv]
    fun_prop
  have hQ : Continuous (fun r : ℝ => iteratedDeriv 2 (fun y => p.eval y) (Y r.toNNReal) *
      sigma (Y r.toNNReal) ^ 2) := by
    simp only [polynomial_iteratedDeriv_two, sigma_sq]
    fun_prop
  have hDi := (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp (hD.intervalIntegrable (μ := volume) 0 T)
  have hQi := (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp (hQ.intervalIntegrable (μ := volume) 0 T)
  rw [← integral_const_mul, ← integral_add hDi (hQi.const_mul _)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r _
  exact (affinePolynomialGenerator_eval c d p _).symm

/-- The actual polynomial Itô decomposition, with an honest continuous L² martingale. -/
theorem affine_polynomial_ito_martingale (D : BrownianBasis 1 Ω μ) (c d x : ℝ)
    (X : Time → Ω → ℝ) (hX : IsScalarSolution (fun z => c * z + d) D x X)
    (p : Polynomial ℝ) :
    ∃ M : Time → Ω → ℝ, Martingale M D.filtration μ ∧
      (∀ᵐ ω ∂μ, Continuous (fun t => M t ω)) ∧ (∀ t, MemLp (M t) 2 μ) ∧
      (∀ t, (∫ ω, M t ω ∂μ) = 0) ∧
      ∀ᵐ ω ∂μ, ∀ t, p.eval (X t ω) = p.eval x + M t ω +
        ∫ r in Ioc (0 : ℝ) (t : ℝ), (affinePolynomialGenerator c d p).eval (X r.toNNReal ω) := by
  have ha : ∀ᵐ ω ∂μ, ∀ s t, IntervalIntegrable
      (fun r : ℝ => c * X r.toNNReal ω + d) volume s t :=
    hX.driftIntegrable.mono fun _ h s t => (h s 0).symm.trans (h t 0)
  have hEq : ∀ᵐ ω ∂μ, ∀ t, X t ω - X 0 ω =
      continuousLocalIto (D.brownian 0) D.filtration (D.adapted 0)
        (D.coordinateIncrementIndependent 0) (fun t ω => sigma (X t ω))
        (hX.integrandAdapted 0) (hX.integrandContinuous 0) t ω +
      ∫ r in Ioc (0 : ℝ) (t : ℝ), c * X r.toNNReal ω + d := by
    filter_upwards [hX.initial, hX.equation] with ω h0 he
    intro t
    rw [h0]
    have hh := he t 0
    change X t ω = x + _ + _ at hh
    linarith only [hh]
  have hf : ContDiff ℝ 2 (fun y : ℝ => p.eval y) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
        convert hp.add hq using 1
        funext y
        exact Polynomial.eval_add
    | monomial k a => simpa only [Polynomial.eval_monomial] using
        (contDiff_const.mul (contDiff_id.pow k) : ContDiff ℝ 2 (fun y : ℝ => a * y ^ k))
  obtain ⟨hLa, hLc, hformula⟩ := LocalIto.scalar_comp (D.brownian 0) D.filtration
    (D.adapted 0) (D.coordinateIncrementIndependent 0) X (fun t ω => c * X t ω + d)
    (fun t ω => sigma (X t ω)) hX.adapted hX.continuous ha
    (hX.integrandAdapted 0) (hX.integrandContinuous 0) hEq (fun y => p.eval y) hf
  let L := fun t ω => deriv (fun y => p.eval y) (X t ω) * sigma (X t ω)
  let M := continuousLocalIto (D.brownian 0) D.filtration (D.adapted 0)
    (D.coordinateIncrementIndependent 0) L hLa hLc
  have hE := affine_polynomial_noise_energy D c d x X hX p
  refine ⟨M, continuousLocalIto_martingale_of_finiteEnergy _ _ _ _ L hLa hLc hE,
    (continuousLocalIto_spec _ _ _ _ L hLa hLc).2.1,
    (fun t => continuousLocalIto_memLp_of_finiteEnergy _ _ _ _ L hLa hLc t (hE t)),
    continuousLocalIto_zero_mean_of_finiteEnergy _ _ _ _ L hLa hLc hE, ?_⟩
  filter_upwards [hformula, hX.initial, hX.continuous] with ω hfω h0 hc
  intro t
  have hi := hfω t
  rw [h0] at hi
  have ht := polynomial_generator_time_integral c d p (fun t => X t ω) hc t
  change p.eval (X t ω) - p.eval x = M t ω + _ + _ at hi
  linarith only [hi, ht]

/-- The polynomial Dynkin integral equation for the law of the actual path. -/
theorem affine_polynomial_moment_integral (D : BrownianBasis 1 Ω μ) (c d x : ℝ)
    (X : Time → Ω → ℝ) (hX : IsScalarSolution (fun z => c * z + d) D x X)
    (p : Polynomial ℝ) :
    ContinuousOn (fun t : ℝ => ∫ ω, p.eval (X t.toNNReal ω) ∂μ) (Ici 0) ∧
      ∀ T ∈ Ici (0 : ℝ), (∫ ω, p.eval (X T.toNNReal ω) ∂μ) = p.eval x +
        ∫ r in (0 : ℝ)..T, (∫ ω, (affinePolynomialGenerator c d p).eval (X r.toNNReal ω) ∂μ) := by
  obtain ⟨M, hMm, _, hM2, hMmean, hdecomp⟩ := affine_polynomial_ito_martingale D c d x X hX p
  have he (T : Time) : (∫ ω, p.eval (X T ω) ∂μ) = p.eval x +
      ∫ r in Ioc (0 : ℝ) (T : ℝ), (∫ ω, (affinePolynomialGenerator c d p).eval (X r.toNNReal ω) ∂μ) := by
    have hprod := polynomial_product_integrable D c d x X hX T (affinePolynomialGenerator c d p)
    have hMi := (hM2 T).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hAi := (integrable_const (p.eval x)).add hMi
    change Integrable (fun ω => p.eval x + M T ω) μ at hAi
    have hJi := hprod.integral_prod_right
    change Integrable (fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ),
      (affinePolynomialGenerator c d p).eval (X r.toNNReal ω)) μ at hJi
    calc
      _ = ∫ ω, p.eval x + M T ω +
          (∫ r in Ioc (0 : ℝ) (T : ℝ), (affinePolynomialGenerator c d p).eval (X r.toNNReal ω)) ∂μ :=
        integral_congr_ae (hdecomp.mono fun _ h => h T)
      _ = _ := by
        rw [integral_add hAi hJi, integral_add (integrable_const _) hMi,
          hMmean, integral_const, probReal_univ, one_smul, add_zero,
          ← integral_integral_swap hprod]
  have heq (T : ℝ) (hT : T ∈ Ici 0) : (∫ ω, p.eval (X T.toNNReal ω) ∂μ) = p.eval x +
      ∫ r in (0 : ℝ)..T, (∫ ω, (affinePolynomialGenerator c d p).eval (X r.toNNReal ω) ∂μ) := by
    have hh := he T.toNNReal
    rwa [Real.coe_toNNReal T hT, ← intervalIntegral.integral_of_le hT] at hh
  refine ⟨scalar_integral_equation_continuousOn_Ici _ _ _ ?_ heq, heq⟩
  intro T
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mpr
    (polynomial_product_integrable D c d x X hX T (affinePolynomialGenerator c d p)).integral_prod_left

end ScalarMoments
end HuaPickrell
