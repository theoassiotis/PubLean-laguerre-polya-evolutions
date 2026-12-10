module

public import OrbitalBeta.Foundations.FiniteJointLaplaceBounds
public import OrbitalBeta.Foundations.FinitePrefixCompactness
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Each actual fixed-top finite orbital joint Laplace transform is globally
complex Frechet differentiable in all parameters together. The derivative is
proved by differentiation under the actual finite-prefix integral, with compact
interlacing support supplying a uniform local bound. No limiting transform,
Bessel representation, joint independence or exchangeability is asserted. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped Topology BigOperators
namespace OrbitalBeta.Foundations
open Draft

/-- The continuous complex linear form in the joint transform exponent. -/
def prefixDiagonalLinearForm {n K : ℕ} (hK : K ≤ n+1) (p : OrbitalPrefix (n+1)) :
    (Fin K → ℂ) →L[ℂ] ℂ :=
  ∑ i : Fin K, (prefixDiagonal n (Fin.castLE hK i) p:ℂ) •
    ContinuousLinearMap.proj (R := ℂ) i

lemma prefixDiagonalLinearForm_apply {n K : ℕ} (hK : K ≤ n+1)
    (p : OrbitalPrefix (n+1)) (z : Fin K → ℂ) :
    prefixDiagonalLinearForm hK p z =
      ∑ i, z i*(prefixDiagonal n (Fin.castLE hK i) p:ℂ) := by
  simp only [prefixDiagonalLinearForm, sum_apply,
    smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma continuous_prefixDiagonalLinearForm {n K : ℕ} (hK : K ≤ n+1) :
    Continuous (prefixDiagonalLinearForm hK) := by
  apply continuous_finsetSum
  intro i _
  exact (Complex.continuous_ofReal.comp
    (continuous_prefixDiagonal n (Fin.castLE hK i))).smul continuous_const

lemma finiteJointDiagonalIntegrand_eq_exp_linearForm {n K : ℕ} (hK : K ≤ n+1)
    (z : Fin K → ℂ) (p : OrbitalPrefix (n+1)) :
    finiteJointDiagonalIntegrand hK z p = Complex.exp (prefixDiagonalLinearForm hK p z) := by
  rw [prefixDiagonalLinearForm_apply]
  rfl

/-- The actual derivative integrand, a continuous complex linear map. -/
def finiteJointDiagonalDerivative {n K : ℕ} (hK : K ≤ n+1) (z : Fin K → ℂ)
    (p : OrbitalPrefix (n+1)) : (Fin K → ℂ) →L[ℂ] ℂ :=
  Complex.exp (prefixDiagonalLinearForm hK p z) • prefixDiagonalLinearForm hK p

lemma continuous_finiteJointDiagonalDerivative_joint {n K : ℕ} (hK : K ≤ n+1) :
    Continuous (fun q : (Fin K → ℂ) × OrbitalPrefix (n+1) =>
      finiteJointDiagonalDerivative hK q.1 q.2) := by
  have hL : Continuous (fun q : (Fin K → ℂ) × OrbitalPrefix (n+1) =>
      prefixDiagonalLinearForm hK q.2) :=
    (continuous_prefixDiagonalLinearForm hK).comp continuous_snd
  exact (Complex.continuous_exp.comp (hL.clm_apply continuous_fst)).smul hL

lemma hasFDerivAt_finiteJointDiagonalIntegrand {n K : ℕ} (hK : K ≤ n+1)
    (p : OrbitalPrefix (n+1)) (z : Fin K → ℂ) :
    HasFDerivAt (fun w => finiteJointDiagonalIntegrand hK w p)
      (finiteJointDiagonalDerivative hK z p) z := by
  have heq : (fun w => finiteJointDiagonalIntegrand hK w p) =
      (fun w => Complex.exp (prefixDiagonalLinearForm hK p w)) :=
    funext fun w => finiteJointDiagonalIntegrand_eq_exp_linearForm hK w p
  rw [heq]
  exact (prefixDiagonalLinearForm hK p).hasFDerivAt.cexp

/-- Actual finite-prefix measures are supported on a compact interlacing fiber,
including weak rows with collisions. -/
lemma exists_compact_support_orbitalBetaPrefix (θ : Theta) (n : ℕ) (b : Row (n+1)) :
    ∃ C : Set (OrbitalPrefix (n+1)), IsCompact C ∧
      ∀ᵐ p ∂orbitalBetaPrefix θ n b, p ∈ C := by
  refine ⟨{p | PrefixInterlaces (n+1) p ∧ p.2 ∈ ({b} : Set (Row (n+1)))},
    isCompact_interlacingPrefix_top_mem n (isCompact_singleton : IsCompact ({b} : Set (Row (n+1)))), ?_⟩
  filter_upwards [orbitalBetaPrefix_ae_interlaces θ n b,
    finiteOrbital_top_ae (OrbitalBeta.dixonAnderson θ) n b] with p hp htop
  exact ⟨hp,Set.mem_singleton_iff.mpr htop⟩

lemma integrable_finiteJointDiagonalDerivative (t : PositiveTheta) (n K : ℕ)
    (b : Row (n+1)) (hK : K ≤ n+1) (z : Fin K → ℂ) :
    Integrable (finiteJointDiagonalDerivative hK z) (orbitalBetaPrefix (.finite t) n b) := by
  obtain ⟨C,hC,hμ⟩ := exists_compact_support_orbitalBetaPrefix (.finite t) n b
  have hc : Continuous (finiteJointDiagonalDerivative hK z) :=
    (continuous_finiteJointDiagonalDerivative_joint hK).comp
      (f := fun p : OrbitalPrefix (n+1) => (z, p)) (continuous_const.prodMk continuous_id)
  have hi := hc.continuousOn.integrableOn_compact hC (μ := orbitalBetaPrefix (.finite t) n b)
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hμ] at hi

/-- The full joint complex derivative equals the integral of the explicit
linear-form derivative. Compactness supplies all differentiation hypotheses. -/
theorem hasFDerivAt_finiteJointDiagonalLaplace (t : PositiveTheta) (n K : ℕ)
    (b : Row (n+1)) (hK : K ≤ n+1) (z₀ : Fin K → ℂ) :
    HasFDerivAt (finiteJointDiagonalLaplace t n K b hK)
      (∫ p, finiteJointDiagonalDerivative hK z₀ p ∂orbitalBetaPrefix (.finite t) n b) z₀ := by
  obtain ⟨C,hC,hμ⟩ := exists_compact_support_orbitalBetaPrefix (.finite t) n b
  let D := (Metric.closedBall z₀ 1) ×ˢ C
  have hD : IsCompact D := (isCompact_closedBall z₀ 1).prod hC
  have hc := continuous_finiteJointDiagonalDerivative_joint hK
  obtain ⟨B,hBraw⟩ := (hD.image hc).isBounded.exists_norm_le
  have hB (z : Fin K → ℂ) (p : OrbitalPrefix (n+1))
      (hz : z ∈ Metric.closedBall z₀ 1) (hp : p ∈ C) :
      ‖finiteJointDiagonalDerivative hK z p‖ ≤ B := by
    have hmem : finiteJointDiagonalDerivative hK z p ∈
        (fun q : (Fin K → ℂ) × OrbitalPrefix (n+1) =>
          finiteJointDiagonalDerivative hK q.1 q.2) '' D :=
      ⟨(z,p),⟨hz,hp⟩,rfl⟩
    exact hBraw _ hmem
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := orbitalBetaPrefix (.finite t) n b) (F := finiteJointDiagonalIntegrand hK)
    (F' := finiteJointDiagonalDerivative hK) (s := Metric.ball z₀ 1)
    (bound := fun _ => B) (Metric.ball_mem_nhds z₀ zero_lt_one)
  · exact Filter.Eventually.of_forall fun z => (continuous_finiteJointDiagonalIntegrand hK z).aestronglyMeasurable
  · exact integrable_finiteJointDiagonalIntegrand t n K b hK z₀
  · exact ((hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  · filter_upwards [hμ] with p hp
    intro z hz
    exact hB z p (Metric.ball_subset_closedBall hz) hp
  · exact integrable_const B
  · exact ae_of_all _ fun p z _ => hasFDerivAt_finiteJointDiagonalIntegrand hK p z

/-- Every fixed-top finite joint Laplace transform is entire in the full vector
of complex parameters, expressed as global complex Frechet differentiability. -/
theorem differentiable_finiteJointDiagonalLaplace (t : PositiveTheta) (n K : ℕ)
    (b : Row (n+1)) (hK : K ≤ n+1) :
    Differentiable ℂ (finiteJointDiagonalLaplace t n K b hK) :=
  fun z => (hasFDerivAt_finiteJointDiagonalLaplace t n K b hK z).differentiableAt

end OrbitalBeta.Foundations
