module

public import OrbitalBeta.Foundations.OrbitalBesselRepresentation
public import OrbitalBeta.Foundations.DunklKernelPowerSeries
public import OrbitalBeta.Foundations.SymmetricDunklTaylorPolynomial
public import OrbitalBeta.Foundations.JointDiagonalVector
public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Analytic.Uniqueness

/-! Actual homogeneous scalar-line moments of finite orbital diagonals.
The actual complex MGF derivative formula and the constructed Bessel power
series identify every degree; compact interlacing support supplies all moments. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory MvPolynomial Filter Set
open scoped Topology BigOperators
namespace OrbitalBeta.Foundations
open Draft

private theorem hasFPowerSeriesAt_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → ℂ → ℂ) (p : ι → FormalMultilinearSeries ℂ ℂ ℂ)
    (h : ∀ i ∈ s, HasFPowerSeriesAt (f i) (p i) 0) :
    HasFPowerSeriesAt (fun z => ∑ i ∈ s, f i z) (∑ i ∈ s, p i) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (hasFPowerSeriesAt_const (𝕜 := ℂ) (c := (0 : ℂ)) (e := (0 : ℂ)))
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((h i (Finset.mem_insert_self i s)).add
        (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))).congr
          (Eventually.of_forall fun z => rfl)

/-- The actual one-variable restriction of the symmetric multilinear series. -/
def symmetricDunklLineSeries {σ : Type*} [Fintype σ] [DecidableEq σ]
    (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℝ) (v : σ → ℂ) :
    FormalMultilinearSeries ℂ ℂ ℂ :=
  (Fintype.card (Equiv.Perm σ) : ℂ)⁻¹ •
    ∑ e : Equiv.Perm σ, (dunklKernelFormalSeries κ hκ (a ∘ e)).compContinuousLinearMap
      ((ContinuousLinearMap.id ℂ ℂ).smulRight v)

theorem hasFPowerSeriesAt_symmetricDunklLine {σ : Type*} [Fintype σ] [DecidableEq σ]
    (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℝ) (v : σ → ℂ) :
    HasFPowerSeriesAt (fun z : ℂ => symmetricDunklTaylorSum κ hκ a (z • v))
      (symmetricDunklLineSeries κ hκ a v) 0 := by
  have he (e : Equiv.Perm σ) :
      HasFPowerSeriesAt (fun z : ℂ => dunklTaylorSum κ hκ (a ∘ e) (z • v))
        ((dunklKernelFormalSeries κ hκ (a ∘ e)).compContinuousLinearMap
          ((ContinuousLinearMap.id ℂ ℂ).smulRight v)) 0 := by
    have h := (hasFPowerSeriesOnBall_dunklTaylorSum κ hκ (a ∘ e)).hasFPowerSeriesAt
    have h' : HasFPowerSeriesAt (dunklTaylorSum κ hκ (a ∘ e))
        (dunklKernelFormalSeries κ hκ (a ∘ e))
        (((ContinuousLinearMap.id ℂ ℂ).smulRight v) 0) := by simpa using h
    exact h'.compContinuousLinearMap
  have h := (hasFPowerSeriesAt_finset_sum Finset.univ _ _ (fun e _ => he e)).const_smul
    (c := (Fintype.card (Equiv.Perm σ) : ℂ)⁻¹)
  exact h.congr (Eventually.of_forall fun z => rfl)

private theorem formalSeries_sum_apply {ι : Type*} (s : Finset ι)
    (P : ι → FormalMultilinearSeries ℂ ℂ ℂ) (n : ℕ) :
    (∑ i ∈ s, P i) n = ∑ i ∈ s, P i n := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, FormalMultilinearSeries.add_apply, ih, Finset.sum_insert hi]

theorem symmetricDunklLineSeries_coeff {σ : Type*} [Fintype σ] [DecidableEq σ]
    (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℝ) (v : σ → ℂ) (n : ℕ) :
    (symmetricDunklLineSeries κ hκ a v).coeff n =
      aeval v (symmetricDunklHomogeneousTaylor κ hκ a n) := by
  have huv : (⇑((ContinuousLinearMap.id ℂ ℂ).smulRight v) ∘ (1 : Fin n → ℂ)) =
      (fun _ : Fin n => v) := by
    funext i
    change (1 : ℂ) • v = v
    exact one_smul ℂ v
  rw [aeval_symmetricDunklHomogeneousTaylor]
  simp only [symmetricDunklLineSeries, FormalMultilinearSeries.coeff,
    FormalMultilinearSeries.smul_apply, smul_apply, smul_eq_mul,
    formalSeries_sum_apply, sum_apply,
    FormalMultilinearSeries.compContinuousLinearMap_apply,
    huv, dunklKernelFormalSeries_diagonal]

/-- Every continuous real observable is integrable under an actual fixed-top
finite orbital prefix, using its proved compact interlacing support. -/
theorem integrable_continuous_orbitalBetaPrefix (t : PositiveTheta) (n : ℕ) (b : Row (n+1))
    (f : OrbitalPrefix (n+1) → ℝ) (hf : Continuous f) :
    Integrable f (orbitalBetaPrefix (.finite t) n b) := by
  obtain ⟨C,hC,hμ⟩ := exists_compact_support_orbitalBetaPrefix (.finite t) n b
  have h := hf.continuousOn.integrableOn_compact hC (μ := orbitalBetaPrefix (.finite t) n b)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hμ] at h

/-- The exact all-degree scalar-line moment coefficient of the ACTUAL finite
orbital diagonal vector equals the constructed homogeneous Bessel coefficient. -/
theorem integral_diagonal_linearForm_pow_div_factorial (t : PositiveTheta) (k : ℕ)
    (b : Row (k+1)) (v : Fin (k+1) → ℝ) (n : ℕ) :
    (∫ p, (∑ i, v i * prefixDiagonal k i p)^n/(n.factorial : ℝ)
      ∂orbitalBetaPrefix (.finite t) k b) =
      eval v (symmetricDunklHomogeneousTaylor t.val t.property.le b.val n) := by
  let μ := orbitalBetaPrefix (.finite t) k b
  let X : OrbitalPrefix (k+1) → ℝ := fun p => ∑ i, v i * prefixDiagonal k i p
  have hX : Continuous X := continuous_finsetSum _ fun i _ =>
    continuous_const.mul (continuous_prefixDiagonal k i)
  have hset : integrableExpSet X μ = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro s
    exact integrable_continuous_orbitalBetaPrefix t k b
      (fun p => Real.exp (s*X p)) (Real.continuous_exp.comp (continuous_const.mul hX))
  have hzero : (0 : ℂ).re ∈ interior (integrableExpSet X μ) := by simp [hset]
  have heq : complexMGF X μ = fun z : ℂ =>
      symmetricDunklTaylorSum t.val t.property.le b.val (z • (fun i => (v i : ℂ))) := by
    funext z
    rw [← finiteJointDiagonalLaplace_eq_symmetricDunklTaylorSum]
    unfold complexMGF finiteJointDiagonalLaplace finiteJointDiagonalIntegrand
    apply integral_congr_ae
    exact ae_of_all _ fun p => by
      simp [X, Complex.ofReal_sum, Complex.ofReal_mul, Pi.smul_apply,
        smul_eq_mul, Finset.mul_sum, mul_assoc]
  have hp := (analyticAt_complexMGF hzero).hasFPowerSeriesAt
  have hq := hasFPowerSeriesAt_symmetricDunklLine t.val t.property.le b.val (fun i => (v i : ℂ))
  have hq' : HasFPowerSeriesAt (complexMGF X μ)
      (symmetricDunklLineSeries t.val t.property.le b.val (fun i => (v i : ℂ))) 0 :=
    hq.congr (Eventually.of_forall (fun z => (congrFun heq z).symm))
  have hc := congrArg (fun q : FormalMultilinearSeries ℂ ℂ ℂ => q.coeff n)
    (hp.eq_formalMultilinearSeries hq')
  simp only [FormalMultilinearSeries.coeff_ofScalars, symmetricDunklLineSeries_coeff] at hc
  rw [iteratedDeriv_complexMGF hzero n] at hc
  simp only [zero_mul, Complex.exp_zero, mul_one] at hc
  rw [aeval_ofReal_eq_ofReal_eval] at hc
  apply Complex.ofReal_injective
  rw [integral_div, Complex.ofReal_div]
  have hcast : ((∫ p, X p ^ n ∂μ : ℝ) : ℂ) = ∫ p, (X p : ℂ)^n ∂μ := by
    simpa only [Complex.ofReal_pow] using
      (integral_complex_ofReal (μ := μ) (f := fun p => X p ^ n)).symm
  change ((∫ p, X p ^ n ∂μ : ℝ) : ℂ)/(n.factorial : ℂ) = _
  rw [hcast]
  exact hc

end OrbitalBeta.Foundations
