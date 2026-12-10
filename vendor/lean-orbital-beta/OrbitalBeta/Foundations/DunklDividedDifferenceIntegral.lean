module

public import OrbitalBeta.Foundations.DunklPolynomialEvaluation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! A genuine integral extension of the reflection divided difference to the
collision hyperplanes. All differentiability and derivative-continuity
hypotheses refer to the actual complex Fréchet derivative. -/
@[expose] public section
noncomputable section
open MeasureTheory MvPolynomial
open scoped Topology BigOperators
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- Swapping the two actual complex coordinates. -/
def swapComplexCoordinates (i j : σ) (z : σ → ℂ) : σ → ℂ :=
  fun k => z (Equiv.swap i j k)

/-- The segment from the swapped point to the original point. -/
def swapSegment (i j : σ) (z : σ → ℂ) (t : ℝ) : σ → ℂ :=
  swapComplexCoordinates i j z + (t : ℂ) • (z-swapComplexCoordinates i j z)

omit [Fintype σ] in
theorem continuous_swapComplexCoordinates (i j : σ) :
    Continuous (swapComplexCoordinates i j : (σ → ℂ) → (σ → ℂ)) :=
  continuous_pi (fun k => continuous_apply (Equiv.swap i j k))

omit [Fintype σ] in
theorem sub_swapComplexCoordinates (i j : σ) (z : σ → ℂ) :
    z-swapComplexCoordinates i j z = (z i-z j) • (Pi.single i 1-Pi.single j 1) := by
  ext k
  by_cases hij : i = j
  · subst j
    simp [swapComplexCoordinates, Equiv.swap_self]
  by_cases hki : k = i
  · subst k
    simp [swapComplexCoordinates, hij]
  by_cases hkj : k = j
  · subst k
    simp [swapComplexCoordinates, Ne.symm hij]
  · simp [swapComplexCoordinates, hki, hkj,
      Equiv.swap_apply_of_ne_of_ne hki hkj]

omit [Fintype σ] in
theorem swapComplexCoordinates_eq_of_collision (i j : σ) (z : σ → ℂ)
    (hij : z i = z j) : swapComplexCoordinates i j z = z := by
  have h := sub_swapComplexCoordinates i j z
  rw [hij, sub_self, zero_smul] at h
  exact (sub_eq_zero.mp h).symm

omit [Fintype σ] in
theorem continuous_swapSegment (i j : σ) :
    Continuous (fun q : (σ → ℂ) × ℝ => swapSegment i j q.1 q.2) := by
  unfold swapSegment
  exact ((continuous_swapComplexCoordinates i j).comp continuous_fst).add
    ((Complex.continuous_ofReal.comp continuous_snd).smul
      (continuous_fst.sub ((continuous_swapComplexCoordinates i j).comp continuous_fst)))

omit [Fintype σ] in
theorem swapSegment_eq_lineMap (i j : σ) (z : σ → ℂ) (t : ℝ) :
    swapSegment i j z t = AffineMap.lineMap (swapComplexCoordinates i j z) z t := by
  rw [AffineMap.lineMap_apply_module', RCLike.real_smul_eq_coe_smul (K := ℂ)]
  exact add_comm _ _

/-- The integral divided difference, defined at every complex point. -/
def analyticSwapDividedDifference (i j : σ) (f : (σ → ℂ) → ℂ) (z : σ → ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, fderiv ℂ f (swapSegment i j z t) (Pi.single i 1-Pi.single j 1)

omit [Fintype σ] in
@[simp] theorem analyticSwapDividedDifference_self (i : σ) (f : (σ → ℂ) → ℂ) (z : σ → ℂ) :
    analyticSwapDividedDifference i i f z = 0 := by
  simp [analyticSwapDividedDifference]

/-- Continuity across every collision follows from continuity of the actual
complex derivative and integration over a fixed compact interval. -/
theorem continuous_analyticSwapDividedDifference (i j : σ) (f : (σ → ℂ) → ℂ)
    (hdf : Continuous (fun z => fderiv ℂ f z)) :
    Continuous (analyticSwapDividedDifference i j f) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (a₀ := 0) (b₀ := 1)
  exact (hdf.comp (continuous_swapSegment i j)).clm_apply continuous_const

omit [Fintype σ] in
/-- At a collision the segment is constant, giving the actual derivative in
the root direction. This also covers i=j, when that direction is zero. -/
theorem analyticSwapDividedDifference_of_collision (i j : σ)
    (f : (σ → ℂ) → ℂ) (z : σ → ℂ) (hij : z i = z j) :
    analyticSwapDividedDifference i j f z = fderiv ℂ f z (Pi.single i 1-Pi.single j 1) := by
  have hswap := swapComplexCoordinates_eq_of_collision i j z hij
  simp [analyticSwapDividedDifference, swapSegment, hswap]

/-- The fundamental theorem of calculus gives the undivided reflection
identity at every point, including collisions. -/
theorem mul_analyticSwapDividedDifference (i j : σ) (f : (σ → ℂ) → ℂ)
    (hf : Differentiable ℂ f) (hdf : Continuous (fun z => fderiv ℂ f z))
    (z : σ → ℂ) :
    (z i-z j)*analyticSwapDividedDifference i j f z = f z-f (swapComplexCoordinates i j z) := by
  have hpath (t : ℝ) : HasDerivAt (swapSegment i j z)
      (z-swapComplexCoordinates i j z) t := by
    simpa only [funext (swapSegment_eq_lineMap i j z)] using
      (AffineMap.hasDerivAt_lineMap (𝕜 := ℝ)
        (a := swapComplexCoordinates i j z) (b := z) (x := t))
  have hderiv (t : ℝ) : HasDerivAt (fun s => f (swapSegment i j z s))
      (fderiv ℂ f (swapSegment i j z t) (z-swapComplexCoordinates i j z)) t :=
    ((hf _).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (hpath t)
  have hcont : Continuous (fun t : ℝ =>
      fderiv ℂ f (swapSegment i j z t) (z-swapComplexCoordinates i j z)) :=
    (hdf.comp ((continuous_swapSegment i j).comp (continuous_const.prodMk continuous_id))).clm_apply
      continuous_const
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
    (hcont.intervalIntegrable 0 1)
  have heval (t : ℝ) :
      fderiv ℂ f (swapSegment i j z t) (z-swapComplexCoordinates i j z) =
        (z i-z j)*fderiv ℂ f (swapSegment i j z t) (Pi.single i 1-Pi.single j 1) := by
    rw [sub_swapComplexCoordinates, map_smul, smul_eq_mul]
  simp_rw [heval] at hFTC
  rw [intervalIntegral.integral_const_mul] at hFTC
  simpa [analyticSwapDividedDifference, swapSegment] using hFTC

/-- Off a collision, the integral extension is the ordinary quotient. -/
theorem analyticSwapDividedDifference_of_ne (i j : σ) (f : (σ → ℂ) → ℂ)
    (hf : Differentiable ℂ f) (hdf : Continuous (fun z => fderiv ℂ f z))
    (z : σ → ℂ) (hij : z i ≠ z j) :
    analyticSwapDividedDifference i j f z =
      (f z-f (swapComplexCoordinates i j z))/(z i-z j) := by
  apply (eq_div_iff (sub_ne_zero.mpr hij)).mpr
  simpa only [mul_comm] using mul_analyticSwapDividedDifference i j f hf hdf z

/-- On every complex point, including collisions, the integral divided
 difference agrees with the actual polynomial divided difference. -/
theorem analyticSwapDividedDifference_complexPolynomial (i j : σ)
    (p : MvPolynomial σ ℝ) (z : σ → ℂ) :
    analyticSwapDividedDifference i j (fun w : σ → ℂ => aeval w p) z =
      aeval z (swapDividedDifference i j p) := by
  have hdf : Continuous (fun w : σ → ℂ => fderiv ℂ (fun v : σ → ℂ => aeval v p) w) := by
    have heq : (fun w : σ → ℂ => fderiv ℂ (fun v : σ → ℂ => aeval v p) w) =
        complexPolynomialDifferential p :=
      funext fun w => (hasFDerivAt_complexPolynomial p w).fderiv
    rw [heq]
    unfold complexPolynomialDifferential
    apply continuous_finsetSum
    intro k _
    exact (differentiable_complexPolynomial (pderiv k p)).continuous.smul continuous_const
  by_cases hij : i = j
  · subst j
    simp [analyticSwapDividedDifference]
  by_cases hz : z i = z j
  · rw [analyticSwapDividedDifference_of_collision i j _ z hz,
      map_sub, fderiv_complexPolynomial_single, fderiv_complexPolynomial_single]
    have hrename : pderiv i (rename (Equiv.swap i j) p) =
        rename (Equiv.swap i j) (pderiv j p) := by
      simpa using pderiv_rename (Equiv.swap i j).injective j p
    have hswap : (fun k => z (Equiv.swap i j k)) = z :=
      swapComplexCoordinates_eq_of_collision i j z hz
    have h := congrArg (fun q : MvPolynomial σ ℝ => aeval z (pderiv i q))
      (mul_swapDividedDifference i j p)
    simpa [pderiv_mul, map_sub, pderiv_X, hij, Ne.symm hij,
      hrename, aeval_rename, Function.comp_def, hswap, hz] using h.symm
  · rw [analyticSwapDividedDifference_of_ne i j _ (differentiable_complexPolynomial p) hdf z hz,
      aeval_swapDividedDifference_of_ne i j p z hz]
    rfl

end OrbitalBeta.Foundations
