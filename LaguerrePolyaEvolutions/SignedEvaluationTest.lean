module

public import LaguerrePolyaEvolutions.ProbeOperatorBounds
public import LaguerrePolyaEvolutions.SignedEvaluationCharacteristics
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import LaguerrePolyaEvolutions.PositiveEvaluationGenerator
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! A smooth real-coordinate test for the signed reciprocal product of (46).
Each evaluation index includes a Boolean flag selecting the real or imaginary
part, and the cutoff is constant near all admissible imaginary-axis values. -/

@[expose] public section

noncomputable section

open Filter Function Set
open scoped BigOperators Topology
open GLNSpde GLNSpde.Draft

namespace LaguerrePolyaEvolutions

/-- The real-linear evaluation coordinates, with `false` real and `true` imaginary. -/
abbrev SignedEvaluationRow (n : ℕ) := Fin n × Bool → ℝ

/-- Assemble two real entries into one complex evaluation by a real-linear map. -/
def signedEvaluationCoordinate {n : ℕ} (i : Fin n) : SignedEvaluationRow n →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.proj (i, false)) +
    Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.proj (i, true))

@[simp] theorem signedEvaluationCoordinate_apply {n : ℕ} (x : SignedEvaluationRow n) (i : Fin n) :
    signedEvaluationCoordinate i x = (x (i, false) : ℂ) + Complex.I * (x (i, true) : ℂ) := rfl

/-- The complex direction corresponding to a unit increment in a real coordinate. -/
def signedEvaluationBasisFactor (q : Bool) : ℂ := if q then Complex.I else 1

@[simp] theorem signedEvaluationCoordinate_single {n : ℕ} (i j : Fin n) (q : Bool) :
    signedEvaluationCoordinate i (Pi.single (j, q) 1) =
      if i = j then signedEvaluationBasisFactor q else 0 := by
  cases q <;> by_cases h : i = j <;> simp [h, signedEvaluationBasisFactor]

/-- A globally smooth extension of complex inversion on the signed evaluation range. -/
def signedEvaluationInverse (z : ℂ) : ℂ :=
  (Real.smoothTransition (4 * Complex.normSq z - 2) : ℂ) * z⁻¹

theorem signedEvaluationInverse_eq_inv {z : ℂ} (hz : (3 / 4 : ℝ) ≤ Complex.normSq z) :
    signedEvaluationInverse z = z⁻¹ := by
  rw [signedEvaluationInverse, Real.smoothTransition.one_of_one_le (by linarith),
    Complex.ofReal_one, one_mul]

theorem signedEvaluationInverse_eq_inv_of_one_le_norm {z : ℂ} (hz : 1 ≤ ‖z‖) :
    signedEvaluationInverse z = z⁻¹ :=
  signedEvaluationInverse_eq_inv ((by norm_num : (3 / 4 : ℝ) ≤ 1).trans
    (Complex.one_le_normSq_iff.mpr hz))

theorem eventuallyEq_signedEvaluationInverse_inv {z : ℂ} (hz : (3 / 4 : ℝ) < Complex.normSq z) :
    signedEvaluationInverse =ᶠ[𝓝 z] fun w => w⁻¹ := by
  have hc : ContinuousAt (fun _ : ℂ => (3 / 4 : ℝ)) z := continuousAt_const
  filter_upwards [hc.eventually_lt Complex.continuous_normSq.continuousAt hz] with w hw
  exact signedEvaluationInverse_eq_inv hw.le

theorem contDiff_signedEvaluationInverse {k : ℕ∞} : ContDiff ℝ k signedEvaluationInverse := by
  have hSq : ContDiff ℝ k (Complex.normSq : ℂ → ℝ) :=
    (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  have hcut : ContDiff ℝ k (fun z : ℂ => (Real.smoothTransition (4 * Complex.normSq z - 2) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (Real.smoothTransition.contDiff.comp ((contDiff_const.mul hSq).sub contDiff_const))
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst z
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [Complex.continuous_normSq.continuousAt.eventually_lt
      (f := Complex.normSq) (g := fun _ : ℂ => (1 / 2 : ℝ)) continuousAt_const
      (by simp : Complex.normSq (0 : ℂ) < 1 / 2)] with w hw
    rw [signedEvaluationInverse, Real.smoothTransition.zero_of_nonpos (by linarith),
      Complex.ofReal_zero, zero_mul]
  · exact hcut.contDiffAt.mul (contDiffAt_inv ℝ hz)

/-- The complex signed reciprocal product on the real evaluation vector. -/
def signedEvaluationComplexTest {n : ℕ} (x : SignedEvaluationRow n) : ℂ :=
  ∏ i, signedEvaluationInverse (signedEvaluationCoordinate i x)

/-- The real and imaginary tests to which the real Taylor rule applies. -/
def signedEvaluationProductTest {n : ℕ} (q : Bool) (x : SignedEvaluationRow n) : ℝ :=
  complexProjection q (signedEvaluationComplexTest x)

theorem contDiff_signedEvaluationComplexTest {n : ℕ} {k : ℕ∞} :
    ContDiff ℝ k (signedEvaluationComplexTest (n := n)) := by
  unfold signedEvaluationComplexTest
  exact contDiff_prod fun i _ => contDiff_signedEvaluationInverse.comp
    (signedEvaluationCoordinate i).contDiff

theorem contDiff_signedEvaluationProductTest {n : ℕ} {k : ℕ∞} (q : Bool) :
    ContDiff ℝ k (signedEvaluationProductTest (n := n) q) :=
  (complexProjection q).contDiff.comp contDiff_signedEvaluationComplexTest

/-- The actual finite real evaluation vector along the signed imaginary axis. -/
def signedEvaluationVector {n : ℕ} (g : E) (u : Fin n → ℝ) : SignedEvaluationRow n :=
  fun p => signedEvaluationValue g (Complex.I * (u p.1 : ℂ)) p.2

theorem continuous_signedEvaluationVector {n : ℕ} (u : Fin n → ℝ) :
    Continuous (fun g : E => signedEvaluationVector g u) :=
  continuous_pi fun p => continuous_signedEvaluationValue _ p.2

theorem signedEvaluationCoordinate_vector {n : ℕ} (g : E) (u : Fin n → ℝ) (i : Fin n) :
    signedEvaluationCoordinate i (signedEvaluationVector g u) = g.1.1 (Complex.I * (u i : ℂ)) := by
  simpa [signedEvaluationVector, signedEvaluationValue, complexProjection, mul_comm] using
    Complex.re_add_im (g.1.1 (Complex.I * (u i : ℂ)))

theorem signedEvaluationVector_normSq_gt {n : ℕ} (g : E) (u : Fin n → ℝ) (i : Fin n) :
    3 / 4 < Complex.normSq (signedEvaluationCoordinate i (signedEvaluationVector g u)) := by
  rw [signedEvaluationCoordinate_vector]
  exact (by norm_num : (3 / 4 : ℝ) < 1).trans_le (signed_eval_imaginary_normSq_ge_one g (u i))

theorem signedEvaluationComplexTest_eq_productProbe {n : ℕ} (g : E) (u : Fin n → ℝ) :
    signedEvaluationComplexTest (signedEvaluationVector g u) = signedProductProbe g u := by
  apply Finset.prod_congr rfl
  intro i _
  rw [signedEvaluationInverse_eq_inv (signedEvaluationVector_normSq_gt g u i).le,
    signedEvaluationCoordinate_vector]
  rfl

theorem signedEvaluationProductTest_eq_productProbe {n : ℕ} (g : E) (u : Fin n → ℝ) (q : Bool) :
    signedEvaluationProductTest q (signedEvaluationVector g u) =
      complexProjection q (signedProductProbe g u) := by
  rw [signedEvaluationProductTest, signedEvaluationComplexTest_eq_productProbe]

private def signedEvaluationInverseFirst (z : ℂ) : ℂ := -(z ^ 2)⁻¹

private def signedEvaluationInverseSecond (z : ℂ) : ℂ := 2 * (z ^ 3)⁻¹

private theorem hasDerivAt_signedEvaluationInverseFirst {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt signedEvaluationInverseFirst (signedEvaluationInverseSecond z) z := by
  have hpow : HasDerivAt (fun w : ℂ => w ^ 2) (2 * z) z := by
    simpa only [Nat.reduceSub, pow_one, Nat.cast_ofNat] using hasDerivAt_pow 2 z
  have hd := (hpow.inv (pow_ne_zero 2 hz)).neg
  change HasDerivAt (-(fun w : ℂ => w ^ 2)⁻¹) (2 * (z ^ 3)⁻¹) z
  convert hd using 1
  field_simp [hz]

private theorem restrictScalars_toSpanSingleton_comp {n : ℕ} (c : ℂ)
    (L : SignedEvaluationRow n →L[ℝ] ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).comp L = c • L := by
  apply ContinuousLinearMap.ext
  intro x
  change L x * c = c * L x
  exact mul_comm _ _

private theorem hasFDerivAt_signedEvaluationCoordinate_inv {n : ℕ}
    (x : SignedEvaluationRow n) (i : Fin n) (hx : signedEvaluationCoordinate i x ≠ 0) :
    HasFDerivAt (fun w => (signedEvaluationCoordinate i w)⁻¹)
      (signedEvaluationInverseFirst (signedEvaluationCoordinate i x) • signedEvaluationCoordinate i) x := by
  have h := ((hasDerivAt_inv hx).hasFDerivAt.restrictScalars ℝ).comp x
    (signedEvaluationCoordinate i).hasFDerivAt
  rw [restrictScalars_toSpanSingleton_comp] at h
  exact h

private theorem hasFDerivAt_signedEvaluationCoordinate_inverseFirst {n : ℕ}
    (x : SignedEvaluationRow n) (i : Fin n) (hx : signedEvaluationCoordinate i x ≠ 0) :
    HasFDerivAt (fun w => signedEvaluationInverseFirst (signedEvaluationCoordinate i w))
      (signedEvaluationInverseSecond (signedEvaluationCoordinate i x) • signedEvaluationCoordinate i) x := by
  have h := ((hasDerivAt_signedEvaluationInverseFirst hx).hasFDerivAt.restrictScalars ℝ).comp x
    (signedEvaluationCoordinate i).hasFDerivAt
  rw [restrictScalars_toSpanSingleton_comp] at h
  exact h

private def signedEvaluationPartialOn {n : ℕ} (s : Finset (Fin n)) (x : SignedEvaluationRow n)
    (i : Fin n) : ℂ :=
  signedEvaluationInverseFirst (signedEvaluationCoordinate i x) *
    ∏ j ∈ s.erase i, (signedEvaluationCoordinate j x)⁻¹

private def signedEvaluationSubproductGradient {n : ℕ} (s : Finset (Fin n)) (x : SignedEvaluationRow n) :
    SignedEvaluationRow n →L[ℝ] ℂ :=
  ∑ i ∈ s, signedEvaluationPartialOn s x i • signedEvaluationCoordinate i

/-- The complex-valued real gradient on the open set where the cutoff is inversion. -/
@[no_expose] def signedEvaluationComplexGradient {n : ℕ} (x : SignedEvaluationRow n) :
    SignedEvaluationRow n →L[ℝ] ℂ :=
  signedEvaluationSubproductGradient Finset.univ x

private def signedEvaluationPartialGradient {n : ℕ} (x : SignedEvaluationRow n) (i : Fin n) :
    SignedEvaluationRow n →L[ℝ] ℂ :=
  signedEvaluationInverseFirst (signedEvaluationCoordinate i x) •
      signedEvaluationSubproductGradient (Finset.univ.erase i) x +
    (∏ j ∈ Finset.univ.erase i, (signedEvaluationCoordinate j x)⁻¹) •
      (signedEvaluationInverseSecond (signedEvaluationCoordinate i x) • signedEvaluationCoordinate i)

/-- The complex-valued real Hessian on the open set where the cutoff is inversion. -/
@[no_expose] def signedEvaluationComplexHessian {n : ℕ} (x : SignedEvaluationRow n) :
    SignedEvaluationRow n →L[ℝ] (SignedEvaluationRow n →L[ℝ] ℂ) :=
  ∑ i, (signedEvaluationPartialGradient x i).smulRight (signedEvaluationCoordinate i)

private theorem signedEvaluationCoordinate_ne_zero {n : ℕ} {x : SignedEvaluationRow n} {i : Fin n}
    (hx : 3 / 4 < Complex.normSq (signedEvaluationCoordinate i x)) :
    signedEvaluationCoordinate i x ≠ 0 := by
  intro h
  rw [h, map_zero] at hx
  norm_num at hx

private theorem eventually_signedEvaluation_admissible {n : ℕ} {x : SignedEvaluationRow n}
    (hx : ∀ i, 3 / 4 < Complex.normSq (signedEvaluationCoordinate i x)) :
    ∀ᶠ w in 𝓝 x, ∀ i, 3 / 4 < Complex.normSq (signedEvaluationCoordinate i w) := by
  apply eventually_all.mpr
  intro i
  have hf : Continuous (fun w => Complex.normSq (signedEvaluationCoordinate i w)) :=
    Complex.continuous_normSq.comp (signedEvaluationCoordinate i).continuous
  exact continuousAt_const.eventually_lt hf.continuousAt (hx i)

private theorem hasFDerivAt_signedEvaluationSubproduct {n : ℕ} (s : Finset (Fin n))
    (x : SignedEvaluationRow n) (hx : ∀ i, signedEvaluationCoordinate i x ≠ 0) :
    HasFDerivAt (fun w => ∏ i ∈ s, (signedEvaluationCoordinate i w)⁻¹)
      (signedEvaluationSubproductGradient s x) x := by
  have h := HasFDerivAt.finsetProd (u := s)
    (fun i _ => hasFDerivAt_signedEvaluationCoordinate_inv x i (hx i))
  simpa only [signedEvaluationSubproductGradient, signedEvaluationPartialOn, smul_smul, mul_comm] using h

/-- The genuine first Fréchet derivative of the signed complex test. -/
theorem hasFDerivAt_signedEvaluationComplexTest {n : ℕ} (x : SignedEvaluationRow n)
    (hx : ∀ i, 3 / 4 < Complex.normSq (signedEvaluationCoordinate i x)) :
    HasFDerivAt signedEvaluationComplexTest (signedEvaluationComplexGradient x) x := by
  apply (hasFDerivAt_signedEvaluationSubproduct Finset.univ x
    (fun i => signedEvaluationCoordinate_ne_zero (hx i))).congr_of_eventuallyEq
  filter_upwards [eventually_signedEvaluation_admissible hx] with w hw
  exact Finset.prod_congr rfl (fun i _ => signedEvaluationInverse_eq_inv (hw i).le)

private theorem hasFDerivAt_signedEvaluationPartial {n : ℕ} (x : SignedEvaluationRow n)
    (hx : ∀ i, signedEvaluationCoordinate i x ≠ 0) (i : Fin n) :
    HasFDerivAt (fun w => signedEvaluationPartialOn Finset.univ w i)
      (signedEvaluationPartialGradient x i) x :=
  (hasFDerivAt_signedEvaluationCoordinate_inverseFirst x i (hx i)).mul
    (hasFDerivAt_signedEvaluationSubproduct (Finset.univ.erase i) x hx)

private theorem hasFDerivAt_signedEvaluationComplexGradient {n : ℕ} (x : SignedEvaluationRow n)
    (hx : ∀ i, signedEvaluationCoordinate i x ≠ 0) :
    HasFDerivAt signedEvaluationComplexGradient (signedEvaluationComplexHessian x) x := by
  have h := HasFDerivAt.sum (u := (Finset.univ : Finset (Fin n)))
    (fun i _ => (hasFDerivAt_signedEvaluationPartial x hx i).smul_const (signedEvaluationCoordinate i))
  have heq : signedEvaluationComplexGradient =
      ∑ i : Fin n, (fun w => signedEvaluationPartialOn Finset.univ w i • signedEvaluationCoordinate i) := by
    funext w
    simp only [signedEvaluationComplexGradient, signedEvaluationSubproductGradient, Finset.sum_apply]
  rw [heq]
  exact h

/-- The Hessian differentiates the actual Fréchet derivative on the cutoff-free range. -/
theorem hasFDerivAt_fderiv_signedEvaluationComplexTest {n : ℕ} (x : SignedEvaluationRow n)
    (hx : ∀ i, 3 / 4 < Complex.normSq (signedEvaluationCoordinate i x)) :
    HasFDerivAt (fderiv ℝ signedEvaluationComplexTest) (signedEvaluationComplexHessian x) x := by
  apply (hasFDerivAt_signedEvaluationComplexGradient x
    (fun i => signedEvaluationCoordinate_ne_zero (hx i))).congr_of_eventuallyEq
  filter_upwards [eventually_signedEvaluation_admissible hx] with w hw
  exact (hasFDerivAt_signedEvaluationComplexTest w hw).fderiv

/-- The first real jet is the projection of the complex-valued real jet. -/
theorem fderiv_signedEvaluationProductTest {n : ℕ} (q : Bool) (x : SignedEvaluationRow n)
    (hx : ∀ i, 3 / 4 < Complex.normSq (signedEvaluationCoordinate i x)) (d : SignedEvaluationRow n) :
    fderiv ℝ (signedEvaluationProductTest q) x d =
      complexProjection q (signedEvaluationComplexGradient x d) := by
  have hd := (complexProjection q).hasFDerivAt.comp x (hasFDerivAt_signedEvaluationComplexTest x hx)
  exact DFunLike.congr_fun hd.fderiv d

/-- The second real jet is the projection of the complex-valued real Hessian. -/
theorem fderiv₂_signedEvaluationProductTest {n : ℕ} (q : Bool) (x : SignedEvaluationRow n)
    (hx : ∀ i, 3 / 4 < Complex.normSq (signedEvaluationCoordinate i x))
    (d e : SignedEvaluationRow n) :
    fderiv ℝ (fderiv ℝ (signedEvaluationProductTest q)) x d e =
      complexProjection q (signedEvaluationComplexHessian x d e) := by
  let L := ContinuousLinearMap.compL ℝ (SignedEvaluationRow n) ℂ ℝ (complexProjection q)
  have h := L.hasFDerivAt.comp x (hasFDerivAt_signedEvaluationComplexGradient x
    (fun i => signedEvaluationCoordinate_ne_zero (hx i)))
  have h' : HasFDerivAt (fderiv ℝ (signedEvaluationProductTest q))
      (L.comp (signedEvaluationComplexHessian x)) x := by
    apply h.congr_of_eventuallyEq
    filter_upwards [eventually_signedEvaluation_admissible hx] with w hw
    ext d
    exact fderiv_signedEvaluationProductTest q w hw _
  exact DFunLike.congr_fun (DFunLike.congr_fun h'.fderiv d) e

/-- The complex first coefficient before inserting the real or imaginary direction. -/
def signedEvaluationFirstCoefficient {n : ℕ} (x : SignedEvaluationRow n) (i : Fin n) : ℂ :=
  -(signedEvaluationCoordinate i x ^ 2)⁻¹ * ∏ j ∈ Finset.univ.erase i, (signedEvaluationCoordinate j x)⁻¹

/-- The complex ordered second coefficient, with the diagonal inverse correction. -/
def signedEvaluationSecondCoefficient {n : ℕ} (x : SignedEvaluationRow n) (i j : Fin n) : ℂ :=
  if i = j then (2 * (signedEvaluationCoordinate i x ^ 3)⁻¹) *
    ∏ k ∈ Finset.univ.erase i, (signedEvaluationCoordinate k x)⁻¹
  else (signedEvaluationCoordinate i x ^ 2)⁻¹ * (signedEvaluationCoordinate j x ^ 2)⁻¹ *
    ∏ k ∈ (Finset.univ.erase i).erase j, (signedEvaluationCoordinate k x)⁻¹

private theorem signedEvaluationSubproductGradient_single {n : ℕ} (s : Finset (Fin n))
    (x : SignedEvaluationRow n) (i : Fin n) (q : Bool) :
    signedEvaluationSubproductGradient s x (Pi.single (i, q) 1) =
      if i ∈ s then signedEvaluationPartialOn s x i * signedEvaluationBasisFactor q else 0 := by
  simp only [signedEvaluationSubproductGradient, sum_apply, smul_apply,
    smul_eq_mul, signedEvaluationCoordinate_single, mul_ite, mul_zero, Finset.sum_ite_eq']

theorem signedEvaluationComplexGradient_single {n : ℕ} (x : SignedEvaluationRow n)
    (i : Fin n) (q : Bool) :
    signedEvaluationComplexGradient x (Pi.single (i, q) 1) =
      signedEvaluationBasisFactor q * signedEvaluationFirstCoefficient x i := by
  rw [signedEvaluationComplexGradient, signedEvaluationSubproductGradient_single,
    ite_eq_left (Finset.mem_univ i), mul_comm]
  rfl

private theorem signedEvaluationComplexHessian_single_right {n : ℕ} (x : SignedEvaluationRow n)
    (d : SignedEvaluationRow n) (j : Fin n) (q : Bool) :
    signedEvaluationComplexHessian x d (Pi.single (j, q) 1) =
      signedEvaluationPartialGradient x j d * signedEvaluationBasisFactor q := by
  simp only [signedEvaluationComplexHessian, sum_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    signedEvaluationCoordinate_single, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem signedEvaluation_erase_comm {n : ℕ} (i j : Fin n) :
    ((Finset.univ : Finset (Fin n)).erase i).erase j = (Finset.univ.erase j).erase i := by
  ext k
  simp [and_comm]

theorem signedEvaluationComplexHessian_single {n : ℕ} (x : SignedEvaluationRow n)
    (i j : Fin n) (p q : Bool) :
    signedEvaluationComplexHessian x (Pi.single (i, p) 1) (Pi.single (j, q) 1) =
      signedEvaluationBasisFactor p * signedEvaluationBasisFactor q * signedEvaluationSecondCoefficient x i j := by
  rw [signedEvaluationComplexHessian_single_right]
  by_cases h : i = j
  · subst j
    simp [signedEvaluationPartialGradient, signedEvaluationSubproductGradient_single,
      signedEvaluationSecondCoefficient, signedEvaluationInverseSecond, smul_eq_mul,
      -signedEvaluationCoordinate_apply]
    ring
  · simp [signedEvaluationPartialGradient, signedEvaluationSubproductGradient_single,
      signedEvaluationSecondCoefficient, signedEvaluationPartialOn, signedEvaluationInverseFirst,
      h, Ne.symm h, smul_eq_mul, signedEvaluation_erase_comm j i, -signedEvaluationCoordinate_apply]
    ring

/-- The actual first Taylor coefficient in a unit real coordinate direction. -/
theorem fderiv_signedEvaluationProductTest_coordinate {n : ℕ} (q : Bool)
    (x : SignedEvaluationRow n)
    (hx : ∀ i, 3 / 4 < Complex.normSq (signedEvaluationCoordinate i x))
    (i : Fin n) (p : Bool) :
    fderiv ℝ (signedEvaluationProductTest q) x (Pi.single (i, p) 1) =
      complexProjection q (signedEvaluationBasisFactor p * signedEvaluationFirstCoefficient x i) := by
  rw [fderiv_signedEvaluationProductTest q x hx, signedEvaluationComplexGradient_single]

/-- The actual ordered second Taylor coefficient in two unit real coordinate directions. -/
theorem fderiv₂_signedEvaluationProductTest_coordinate {n : ℕ} (q : Bool)
    (x : SignedEvaluationRow n)
    (hx : ∀ i, 3 / 4 < Complex.normSq (signedEvaluationCoordinate i x))
    (i j : Fin n) (p r : Bool) :
    fderiv ℝ (fderiv ℝ (signedEvaluationProductTest q)) x
      (Pi.single (i, p) 1) (Pi.single (j, r) 1) =
      complexProjection q (signedEvaluationBasisFactor p * signedEvaluationBasisFactor r *
        signedEvaluationSecondCoefficient x i j) := by
  rw [fderiv₂_signedEvaluationProductTest q x hx, signedEvaluationComplexHessian_single]

private theorem signedEvaluation_QHP_symm (g : E) (z w : ℂ) : QHP g.1 z w = QHP g.1 w z := by
  by_cases h : z = w
  · simp [h]
  · simp only [QHP, Q, covariationDensity, ite_eq_right h, ite_eq_right (Ne.symm h)]
    field_simp [sub_ne_zero.mpr h, sub_ne_zero.mpr (Ne.symm h)]
    ring

private theorem signedEvaluationSecondCoefficient_symm {n : ℕ} (x : SignedEvaluationRow n)
    (i j : Fin n) :
    signedEvaluationSecondCoefficient x i j = signedEvaluationSecondCoefficient x j i := by
  by_cases h : i = j
  · simp [h]
  · simp only [signedEvaluationSecondCoefficient, ite_eq_right h, ite_eq_right (Ne.symm h),
      signedEvaluation_erase_comm i j]
    ring

private theorem signedEvaluation_diagonal_drift {n : ℕ} (a b : ℝ) (g : E) (u : Fin n → ℝ)
    (i : Fin n) :
    let z := Complex.I * (u i : ℂ)
    signedEvaluationFirstCoefficient (signedEvaluationVector g u) i * signedDrift a b g.1.1 z +
      (1 / 2 : ℂ) * signedEvaluationSecondCoefficient (signedEvaluationVector g u) i i * QHP g.1 z z =
    ((u i : ℂ) ^ 2 * deriv (deriv (signedProbe g)) (u i) +
      (-2 : ℂ) * (a : ℂ) * (u i : ℂ) * deriv (signedProbe g) (u i) +
      (2 * Complex.I * (b : ℂ) * (u i : ℂ) - (u i : ℂ) ^ 2) * signedProbe g (u i)) *
      ∏ k ∈ Finset.univ.erase i, signedProbe g (u k) := by
  let z := Complex.I * (u i : ℂ)
  dsimp only
  have hd := signed_probe_drift_eq a b g (u i)
  dsimp only at hd
  calc
    _ = (-signedDrift a b g.1.1 z / (g.1.1 z) ^ 2 + QHP g.1 z z / (g.1.1 z) ^ 3) *
          ∏ k ∈ Finset.univ.erase i, signedProbe g (u k) := by
      simp only [signedEvaluationFirstCoefficient, signedEvaluationSecondCoefficient,
        signedEvaluationCoordinate_vector, eq_self, ite_true, signedProbe, div_eq_mul_inv, z]
      ring
    _ = _ := by
      dsimp only [z]
      rw [hd]
      ring

private theorem signedEvaluation_cross_term {n : ℕ} (g : E) (u : Fin n → ℝ)
    (hinj : Injective u) {i j : Fin n} (hij : i ≠ j) :
    signedEvaluationSecondCoefficient (signedEvaluationVector g u) i j *
      QHP g.1 (Complex.I * (u i : ℂ)) (Complex.I * (u j : ℂ)) =
      interactionWeight 2 u i j *
        (deriv (signedProbe g) (u i) * signedProbe g (u j) -
          signedProbe g (u i) * deriv (signedProbe g) (u j)) *
        ∏ k ∈ (Finset.univ.erase i).erase j, signedProbe g (u k) := by
  let zi := Complex.I * (u i : ℂ)
  let zj := Complex.I * (u j : ℂ)
  have hd := signed_probe_cross_covariation g (fun he => hij (hinj he))
  dsimp only at hd
  have hd' : -(1 : ℂ) / (g.1.1 zi) ^ 2 * (-(1 : ℂ) / (g.1.1 zj) ^ 2) * QHP g.1 zi zj =
      interactionWeight 2 u i j *
        (deriv (signedProbe g) (u i) * signedProbe g (u j) -
          signedProbe g (u i) * deriv (signedProbe g) (u j)) := hd
  calc
    _ = (-(1 : ℂ) / (g.1.1 zi) ^ 2 * (-(1 : ℂ) / (g.1.1 zj) ^ 2) * QHP g.1 zi zj) *
          ∏ k ∈ (Finset.univ.erase i).erase j, signedProbe g (u k) := by
      simp only [signedEvaluationSecondCoefficient, ite_eq_right hij,
        signedEvaluationCoordinate_vector, signedProbe, zi, zj, div_eq_mul_inv]
      ring
    _ = _ := by rw [hd']

/-- The bilinear complex contraction keeps every diagonal and mixed term of (46). -/
theorem signedEvaluation_generator_complex_eq {n : ℕ} (a b : ℝ) (g : E) (u : Fin n → ℝ)
    (hinj : Injective u) :
    (∑ i, signedEvaluationFirstCoefficient (signedEvaluationVector g u) i *
      signedDrift a b g.1.1 (Complex.I * (u i : ℂ))) +
      (1 / 2 : ℂ) * ∑ i, ∑ j, signedEvaluationSecondCoefficient (signedEvaluationVector g u) i j *
        QHP g.1 (Complex.I * (u i : ℂ)) (Complex.I * (u j : ℂ)) =
      signedProbeOperator a b g u := by
  let x := signedEvaluationVector g u
  let z (i : Fin n) := Complex.I * (u i : ℂ)
  let M (i j : Fin n) := signedEvaluationSecondCoefficient x i j * QHP g.1 (z i) (z j)
  have hM (i j : Fin n) : M i j = M j i := by
    dsimp only [M]
    rw [signedEvaluationSecondCoefficient_symm x i j, signedEvaluation_QHP_symm g (z i) (z j)]
  let D (i : Fin n) :=
    ((u i : ℂ) ^ 2 * deriv (deriv (signedProbe g)) (u i) +
      (-2 : ℂ) * (a : ℂ) * (u i : ℂ) * deriv (signedProbe g) (u i) +
      (2 * Complex.I * (b : ℂ) * (u i : ℂ) - (u i : ℂ) ^ 2) * signedProbe g (u i)) *
      ∏ k ∈ Finset.univ.erase i, signedProbe g (u k)
  change (∑ i, signedEvaluationFirstCoefficient x i * signedDrift a b g.1.1 (z i)) +
    (1 / 2 : ℂ) * (∑ i, ∑ j, M i j) = _
  rw [sum_matrix_eq_diag_add_increasingPairs M hM]
  calc
    _ = (∑ i, (signedEvaluationFirstCoefficient x i * signedDrift a b g.1.1 (z i) +
        (1 / 2 : ℂ) * M i i)) + ∑ p ∈ increasingPairs n, M p.1 p.2 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    _ = (∑ i, D i) + productCovariation 2 (signedProbe g) u := by
      congr 1
      · apply Finset.sum_congr rfl
        intro i _
        simpa only [M, D, x, z, mul_assoc] using signedEvaluation_diagonal_drift a b g u i
      · apply Finset.sum_congr rfl
        intro p hp
        exact signedEvaluation_cross_term g u hinj (ne_of_lt (Finset.mem_filter.mp hp).2)
    _ = _ := signed_product_drift_eq_generator a b g u

private theorem signedEvaluation_projectedDrift_sum (q : Bool) (c d : ℂ) :
    (∑ p : Bool, complexProjection q (signedEvaluationBasisFactor p * c) * complexProjection p d) =
      complexProjection q (c * d) := by
  cases q <;>
    simp [signedEvaluationBasisFactor, complexProjection, Complex.mul_re, Complex.mul_im]
  ring

private theorem signedEvaluation_projectedBracket_sum (q : Bool) (c : ℂ)
    (g : E) (z w : ℂ) :
    (∑ p : Bool, ∑ r : Bool,
      complexProjection q (signedEvaluationBasisFactor p * signedEvaluationBasisFactor r * c) *
        signedEvaluationBracketDensity g z w p r) =
      complexProjection q (c * QHP g.1 z w) := by
  cases q <;>
    simp [signedEvaluationBasisFactor, complexProjection, Complex.mul_re, Complex.mul_im] <;>
    ring

/-- The actual real Taylor contraction gives the selected component of (46),
using the exact real covariation densities of the evaluation martingales. -/
theorem signedEvaluation_generator_eq {n : ℕ} (a b : ℝ) (g : E) (u : Fin n → ℝ)
    (hinj : Injective u) (q : Bool) :
    (∑ p : Fin n × Bool,
      fderiv ℝ (signedEvaluationProductTest q) (signedEvaluationVector g u) (Pi.single p 1) *
        signedEvaluationDrift a b g (Complex.I * (u p.1 : ℂ)) p.2) +
      (1 / 2 : ℝ) * ∑ p : Fin n × Bool, ∑ r : Fin n × Bool,
        fderiv ℝ (fderiv ℝ (signedEvaluationProductTest q)) (signedEvaluationVector g u)
          (Pi.single p 1) (Pi.single r 1) *
        signedEvaluationBracketDensity g (Complex.I * (u p.1 : ℂ)) (Complex.I * (u r.1 : ℂ))
          p.2 r.2 =
      complexProjection q (signedProbeOperator a b g u) := by
  let x := signedEvaluationVector g u
  let z (i : Fin n) := Complex.I * (u i : ℂ)
  let L := complexProjection q
  have hd : (∑ p : Fin n × Bool,
      fderiv ℝ (signedEvaluationProductTest q) x (Pi.single p 1) *
        signedEvaluationDrift a b g (z p.1) p.2) =
        L (∑ i, signedEvaluationFirstCoefficient x i * signedDrift a b g.1.1 (z i)) := by
    simp only [Fintype.sum_prod_type, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [fderiv_signedEvaluationProductTest_coordinate q x (signedEvaluationVector_normSq_gt g u),
      signedEvaluationDrift]
    exact signedEvaluation_projectedDrift_sum q _ _
  have hQ : (∑ p : Fin n × Bool, ∑ r : Fin n × Bool,
        fderiv ℝ (fderiv ℝ (signedEvaluationProductTest q)) x (Pi.single p 1) (Pi.single r 1) *
          signedEvaluationBracketDensity g (z p.1) (z r.1) p.2 r.2) =
        L (∑ i, ∑ j, signedEvaluationSecondCoefficient x i j * QHP g.1 (z i) (z j)) := by
    simp only [Fintype.sum_prod_type, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp only [fderiv₂_signedEvaluationProductTest_coordinate q x (signedEvaluationVector_normSq_gt g u)]
    exact signedEvaluation_projectedBracket_sum q _ g _ _
  change _ + (1 / 2 : ℝ) • _ = L _
  rw [hd, hQ, ← map_smul, ← map_add, Complex.real_smul]
  simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, L, x, z] using
    congrArg (complexProjection q) (signedEvaluation_generator_complex_eq a b g u hinj)

end LaguerrePolyaEvolutions
