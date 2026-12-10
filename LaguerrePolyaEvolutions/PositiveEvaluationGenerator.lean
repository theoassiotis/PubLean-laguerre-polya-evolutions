module

public import LaguerrePolyaEvolutions.PositiveReciprocalTest
public import LaguerrePolyaEvolutions.ProbeOperatorBounds
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import LaguerreEvolution.Internal.FiniteVectorTaylor

/-! Genuine evaluation-space Taylor jets of the positive reciprocal product test, and their
contraction against the original evaluation drift and bracket in (43)–(46). -/

@[expose] public section
noncomputable section
open Filter Set
open scoped BigOperators Topology
namespace LaguerrePolyaEvolutions
open GLNSpde.Draft

/-- Coordinate projection in the genuine finite-dimensional normed space. -/
def positiveEvaluationProj {n : ℕ} (i : Fin n) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj i

/-- A first coordinate coefficient for a finite subproduct. -/
def positiveEvaluationPartialOn {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℝ) (i : Fin n) : ℝ :=
  deriv positiveEvaluationInverse (v i) * ∏ j ∈ s.erase i, positiveEvaluationInverse (v j)

/-- The derivative of a finite subproduct, as a continuous linear map. -/
def positiveEvaluationSubproductGradient {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℝ) :
    (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i ∈ s, positiveEvaluationPartialOn s v i • positiveEvaluationProj i

/-- The genuine Fréchet gradient of the complete product. -/
def positiveEvaluationGradient {n : ℕ} (v : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  positiveEvaluationSubproductGradient Finset.univ v

/-- The derivative of the `i`th first coordinate coefficient. -/
def positiveEvaluationPartialGradient {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    (Fin n → ℝ) →L[ℝ] ℝ :=
  (deriv positiveEvaluationInverse (v i)) • positiveEvaluationSubproductGradient (Finset.univ.erase i) v +
    (∏ j ∈ Finset.univ.erase i, positiveEvaluationInverse (v j)) •
      ((deriv (deriv positiveEvaluationInverse) (v i)) • positiveEvaluationProj i)

/-- The genuine Hessian, curried as a continuous bilinear map. -/
def positiveEvaluationHessian {n : ℕ} (v : Fin n → ℝ) :
    (Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ) :=
  ∑ i, (positiveEvaluationPartialGradient v i).smulRight (positiveEvaluationProj i)

lemma hasFDerivAt_positiveEvaluation_coordinate {n : ℕ} (v : Fin n → ℝ)
    (i : Fin n) :
    HasFDerivAt (fun w : Fin n → ℝ => positiveEvaluationInverse (w i))
      ((deriv positiveEvaluationInverse (v i)) • positiveEvaluationProj i) v := by
  have h : DifferentiableAt ℝ positiveEvaluationInverse (v i) :=
    (contDiff_positiveEvaluationInverse (k := 2)).differentiable (by norm_num) |>.differentiableAt
  exact h.hasDerivAt.comp_hasFDerivAt (f := fun w : Fin n → ℝ => w i) v (positiveEvaluationProj i).hasFDerivAt

lemma hasFDerivAt_positiveEvaluationSubproduct {n : ℕ} (s : Finset (Fin n))
    (v : Fin n → ℝ) :
    HasFDerivAt (fun w => ∏ i ∈ s, positiveEvaluationInverse (w i)) (positiveEvaluationSubproductGradient s v) v := by
  have h := HasFDerivAt.finsetProd (u := s)
    (fun i _ => hasFDerivAt_positiveEvaluation_coordinate v i)
  simpa only [positiveEvaluationSubproductGradient, positiveEvaluationPartialOn, smul_smul, mul_comm] using h

/-- The first Fréchet derivative of the actual real product probe. -/
theorem hasFDerivAt_positiveEvaluationProductTest {n : ℕ}
    (v : Fin n → ℝ) :
    HasFDerivAt positiveEvaluationProductTest (positiveEvaluationGradient v) v :=
  hasFDerivAt_positiveEvaluationSubproduct Finset.univ v

lemma hasFDerivAt_positiveEvaluationPartial {n : ℕ} (v : Fin n → ℝ)
    (i : Fin n) :
    HasFDerivAt (fun w => positiveEvaluationPartialOn Finset.univ w i) (positiveEvaluationPartialGradient v i) v := by
  have h : DifferentiableAt ℝ (deriv positiveEvaluationInverse) (v i) :=
    (contDiff_positiveEvaluationInverse (k := 2)).differentiable_deriv_two.differentiableAt
  exact (h.hasDerivAt.comp_hasFDerivAt (f := fun w : Fin n → ℝ => w i) v (positiveEvaluationProj i).hasFDerivAt).mul
    (hasFDerivAt_positiveEvaluationSubproduct (Finset.univ.erase i) v)

/-- The second jet differentiates the genuine first jet as a continuous-linear-map-valued map. -/
theorem hasFDerivAt_positiveEvaluationGradient {n : ℕ}
    (v : Fin n → ℝ) :
    HasFDerivAt positiveEvaluationGradient (positiveEvaluationHessian v) v := by
  have h := HasFDerivAt.sum (u := (Finset.univ : Finset (Fin n)))
    (fun i _ => (hasFDerivAt_positiveEvaluationPartial v i).smul_const (positiveEvaluationProj i))
  have heq : positiveEvaluationGradient =
      ∑ i : Fin n, (fun w => positiveEvaluationPartialOn Finset.univ w i • positiveEvaluationProj i) := by
    funext w
    simp only [positiveEvaluationGradient, positiveEvaluationSubproductGradient, Finset.sum_apply]
  rw [heq]
  exact h

lemma positiveEvaluationGradient_coordinate {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    positiveEvaluationGradient v (Pi.single i 1) =
      deriv positiveEvaluationInverse (v i) * ∏ j ∈ Finset.univ.erase i, positiveEvaluationInverse (v j) := by
  simp [positiveEvaluationGradient, positiveEvaluationSubproductGradient, positiveEvaluationPartialOn,
    positiveEvaluationProj, Pi.single_apply]

lemma positiveEvaluationHessian_diagonal {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    positiveEvaluationHessian v (Pi.single i 1) (Pi.single i 1) =
      deriv (deriv positiveEvaluationInverse) (v i) *
        ∏ j ∈ Finset.univ.erase i, positiveEvaluationInverse (v j) := by
  simp [positiveEvaluationHessian, positiveEvaluationPartialGradient, positiveEvaluationSubproductGradient,
    positiveEvaluationPartialOn, positiveEvaluationProj, Pi.single_apply, mul_comm]


lemma positiveEvaluationHessian_mixed {n : ℕ} (v : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    positiveEvaluationHessian v (Pi.single i 1) (Pi.single j 1) =
      deriv positiveEvaluationInverse (v i) * deriv positiveEvaluationInverse (v j) *
        ∏ k ∈ (Finset.univ.erase j).erase i, positiveEvaluationInverse (v k) := by
  simp [positiveEvaluationHessian, positiveEvaluationPartialGradient, positiveEvaluationSubproductGradient,
    positiveEvaluationPartialOn, positiveEvaluationProj, Pi.single_apply, hij.symm,
    mul_comm, mul_left_comm, mul_assoc]

/-- The actual first Taylor coefficient on the range where the extension is inversion. -/
theorem fderiv_positiveEvaluationProductTest_coordinate {n : ℕ} (x : Fin n → ℝ)
    (hx : ∀ i, 3 / 4 < x i) (i : Fin n) :
    fderiv ℝ positiveEvaluationProductTest x (Pi.single i 1) =
      -(x i ^ 2)⁻¹ * ∏ j ∈ Finset.univ.erase i, (x j)⁻¹ := by
  rw [(hasFDerivAt_positiveEvaluationProductTest x).fderiv, positiveEvaluationGradient_coordinate,
    (hasDerivAt_positiveEvaluationInverse (hx i)).deriv]
  congr 1
  exact Finset.prod_congr rfl (fun j _ => positiveEvaluationInverse_eq_inv (hx j).le)

/-- The actual diagonal second Taylor coefficient. -/
theorem fderiv₂_positiveEvaluationProductTest_diagonal {n : ℕ} (x : Fin n → ℝ)
    (hx : ∀ i, 3 / 4 < x i) (i : Fin n) :
    fderiv ℝ (fderiv ℝ positiveEvaluationProductTest) x (Pi.single i 1) (Pi.single i 1) =
      (2 * (x i ^ 3)⁻¹) * ∏ j ∈ Finset.univ.erase i, (x j)⁻¹ := by
  have heq : fderiv ℝ (positiveEvaluationProductTest (n := n)) = positiveEvaluationGradient :=
    funext fun y => (hasFDerivAt_positiveEvaluationProductTest y).fderiv
  rw [heq, (hasFDerivAt_positiveEvaluationGradient x).fderiv, positiveEvaluationHessian_diagonal,
    (hasDerivAt_deriv_positiveEvaluationInverse (hx i)).deriv]
  congr 1
  exact Finset.prod_congr rfl (fun j _ => positiveEvaluationInverse_eq_inv (hx j).le)

/-- The actual mixed Taylor coefficient; both inverse derivatives have negative signs. -/
theorem fderiv₂_positiveEvaluationProductTest_mixed {n : ℕ} (x : Fin n → ℝ)
    (hx : ∀ i, 3 / 4 < x i) {i j : Fin n} (hij : i ≠ j) :
    fderiv ℝ (fderiv ℝ positiveEvaluationProductTest) x (Pi.single i 1) (Pi.single j 1) =
      (x i ^ 2)⁻¹ * (x j ^ 2)⁻¹ * ∏ k ∈ (Finset.univ.erase j).erase i, (x k)⁻¹ := by
  have heq : fderiv ℝ (positiveEvaluationProductTest (n := n)) = positiveEvaluationGradient :=
    funext fun y => (hasFDerivAt_positiveEvaluationProductTest y).fderiv
  rw [heq, (hasFDerivAt_positiveEvaluationGradient x).fderiv, positiveEvaluationHessian_mixed x hij,
    (hasDerivAt_positiveEvaluationInverse (hx i)).deriv,
    (hasDerivAt_positiveEvaluationInverse (hx j)).deriv, neg_mul_neg]
  congr 1
  exact Finset.prod_congr rfl (fun k _ => positiveEvaluationInverse_eq_inv (hx k).le)

/-- Every ordered Hessian coordinate, with the diagonal separated explicitly. -/
theorem fderiv₂_positiveEvaluationProductTest_coordinate {n : ℕ} (x : Fin n → ℝ)
    (hx : ∀ i, 3 / 4 < x i) (i j : Fin n) :
    fderiv ℝ (fderiv ℝ positiveEvaluationProductTest) x (Pi.single i 1) (Pi.single j 1) =
      if i = j then (2 * (x i ^ 3)⁻¹) * ∏ k ∈ Finset.univ.erase i, (x k)⁻¹
      else (x i ^ 2)⁻¹ * (x j ^ 2)⁻¹ * ∏ k ∈ (Finset.univ.erase j).erase i, (x k)⁻¹ := by
  split_ifs with h
  · subst j; exact fderiv₂_positiveEvaluationProductTest_diagonal x hx i
  · exact fderiv₂_positiveEvaluationProductTest_mixed x hx h

/-- The finite real evaluation vector to which Taylor's theorem is applied. -/
def positiveEvaluationVector {n : ℕ} (g : EPlus) (s : Fin n → ℝ) : Fin n → ℝ :=
  fun i => (g.1.1 (-(s i : ℂ))).re

lemma positiveEvaluationVector_gt {n : ℕ} (g : EPlus) (s : Fin n → ℝ)
    (hs : ∀ i, 0 ≤ s i) (i : Fin n) : 3 / 4 < positiveEvaluationVector g s i :=
  lt_of_lt_of_le (by norm_num) (positive_eval_neg_re_ge_one g (s i) (hs i))

/-- Split a symmetric covariance contraction into its diagonal and unordered pairs. -/
lemma sum_matrix_eq_diag_add_increasingPairs {n : ℕ} (f : Fin n → Fin n → ℂ)
    (hsym : ∀ i j, f i j = f j i) :
    (∑ i, ∑ j, f i j) = (∑ i, f i i) + 2 * ∑ p ∈ increasingPairs n, f p.1 p.2 := by
  have hp (i j : Fin n) : f i j = (if i = j then f i i else 0) +
      (if i < j then f i j else 0) + (if j < i then f i j else 0) := by
    rcases lt_trichotomy i j with h | h | h
    · simp [h, ne_of_lt h, not_lt_of_gt h]
    · simp [h]
    · simp [h, ne_of_gt h, not_lt_of_gt h]
  have hl : (∑ i, ∑ j, if j < i then f i j else 0) =
      ∑ i, ∑ j, if i < j then f i j else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hsym j i]
  have hu : (∑ i, ∑ j, if i < j then f i j else 0) =
      ∑ p ∈ increasingPairs n, f p.1 p.2 := by
    simp only [increasingPairs, Finset.sum_filter, Fintype.sum_prod_type]
  conv_lhs => arg 2; ext i; arg 2; ext j; rw [hp i j]
  simp only [Finset.sum_add_distrib]
  rw [hl, hu]
  simp [Finset.sum_ite_eq, two_mul, add_assoc]

lemma positiveEvaluationVector_complex {n : ℕ} (g : EPlus) (s : Fin n → ℝ) (i : Fin n) :
    (positiveEvaluationVector g s i : ℂ) = g.1.1 (-(s i : ℂ)) := by
  simp only [positiveEvaluationVector, positive_eval_neg_real, Complex.ofReal_re]

lemma positiveEvaluation_first_complex {n : ℕ} (g : EPlus) (s : Fin n → ℝ)
    (hs : ∀ i, 0 ≤ s i) (i : Fin n) :
    (fderiv ℝ positiveEvaluationProductTest (positiveEvaluationVector g s) (Pi.single i 1) : ℂ) =
      (-(1 : ℂ) / (g.1.1 (-(s i : ℂ))) ^ 2) *
        ∏ k ∈ Finset.univ.erase i, positiveComplexProbe g (s k) := by
  rw [fderiv_positiveEvaluationProductTest_coordinate _ (positiveEvaluationVector_gt g s hs)]
  simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_inv, Complex.ofReal_pow,
    Complex.ofReal_prod, positiveEvaluationVector_complex, one_div, neg_div, positiveComplexProbe, positiveProbe_complex, reciprocal]

lemma positiveEvaluation_diagonal_complex {n : ℕ} (g : EPlus) (s : Fin n → ℝ)
    (hs : ∀ i, 0 ≤ s i) (i : Fin n) :
    (fderiv ℝ (fderiv ℝ positiveEvaluationProductTest) (positiveEvaluationVector g s)
      (Pi.single i 1) (Pi.single i 1) : ℂ) =
      (2 / (g.1.1 (-(s i : ℂ))) ^ 3) *
        ∏ k ∈ Finset.univ.erase i, positiveComplexProbe g (s k) := by
  rw [fderiv₂_positiveEvaluationProductTest_diagonal _ (positiveEvaluationVector_gt g s hs)]
  simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow,
    Complex.ofReal_prod, Complex.ofReal_ofNat, positiveEvaluationVector_complex, div_eq_mul_inv, positiveComplexProbe, positiveProbe_complex, reciprocal]

private lemma evaluation_erase_comm {n : ℕ} (i j : Fin n) :
    ((Finset.univ : Finset (Fin n)).erase i).erase j = (Finset.univ.erase j).erase i := by
  ext k
  simp [and_comm]

lemma positiveEvaluation_mixed_complex {n : ℕ} (g : EPlus) (s : Fin n → ℝ)
    (hs : ∀ i, 0 ≤ s i) {i j : Fin n} (hij : i ≠ j) :
    (fderiv ℝ (fderiv ℝ positiveEvaluationProductTest) (positiveEvaluationVector g s)
      (Pi.single i 1) (Pi.single j 1) : ℂ) =
      ((g.1.1 (-(s i : ℂ))) ^ 2)⁻¹ * ((g.1.1 (-(s j : ℂ))) ^ 2)⁻¹ *
        ∏ k ∈ (Finset.univ.erase i).erase j, positiveComplexProbe g (s k) := by
  rw [fderiv₂_positiveEvaluationProductTest_mixed _ (positiveEvaluationVector_gt g s hs) hij,
    evaluation_erase_comm]
  simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow,
    Complex.ofReal_prod, positiveEvaluationVector_complex, positiveComplexProbe, positiveProbe_complex, reciprocal]

private lemma positiveEvaluation_Q_symm (g : EPlus) (z w : ℂ) : Q g.1 z w = Q g.1 w z := by
  by_cases h : z = w
  · simp [h]
  · simp only [Q, covariationDensity, ite_eq_right h, ite_eq_right (Ne.symm h)]
    field_simp [sub_ne_zero.mpr h, sub_ne_zero.mpr (Ne.symm h)]
    ring

/-- The drift plus diagonal Itô correction is precisely (43) at one product coordinate. -/
lemma positiveEvaluation_diagonal_drift {n : ℕ} (θ : ℝ) (κ : PositiveBranch)
    (g : EPlus) (s : Fin n → ℝ) (hs : ∀ i, 0 < s i) (i : Fin n) :
    (fderiv ℝ positiveEvaluationProductTest (positiveEvaluationVector g s) (Pi.single i 1) : ℂ) *
        positiveDrift θ κ g.1.1 (-(s i : ℂ)) +
      (1 / 2 : ℂ) *
        (fderiv ℝ (fderiv ℝ positiveEvaluationProductTest) (positiveEvaluationVector g s)
          (Pi.single i 1) (Pi.single i 1) : ℂ) * Q g.1 (-(s i : ℂ)) (-(s i : ℂ)) =
    ((s i : ℂ) ^ 2 / 2 * deriv (deriv (positiveComplexProbe g)) (s i) +
      (θ : ℂ) / 2 * (s i : ℂ) * deriv (positiveComplexProbe g) (s i) +
      (-κ.kappa / 2 * (s i : ℂ)) * positiveComplexProbe g (s i)) *
      ∏ k ∈ Finset.univ.erase i, positiveComplexProbe g (s k) := by
  rw [positiveEvaluation_first_complex g s (fun j => (hs j).le),
    positiveEvaluation_diagonal_complex g s (fun j => (hs j).le),
    deriv_positiveComplexProbe_eq g (hs i), deriv₂_positiveComplexProbe_eq g (hs i)]
  have h := positive_probe_drift_eq θ κ g (hs i)
  dsimp only at h
  change _ = (_ + _ + _ * (positiveProbe g (s i) : ℂ)) * _
  calc
    _ = (-positiveDrift θ κ g.1.1 (-(s i : ℂ)) / (g.1.1 (-(s i : ℂ))) ^ 2 +
        Q g.1 (-(s i : ℂ)) (-(s i : ℂ)) / (g.1.1 (-(s i : ℂ))) ^ 3) *
          ∏ k ∈ Finset.univ.erase i, positiveComplexProbe g (s k) := by ring
    _ = _ := by rw [h]; ring

/-- The mixed Hessian term is exactly the pairwise bracket contribution (45). -/
lemma positiveEvaluation_cross_term {n : ℕ} (g : EPlus) (s : Fin n → ℝ)
    (hs : ∀ i, 0 < s i) (hinj : Function.Injective s) {i j : Fin n} (hij : i ≠ j) :
    (fderiv ℝ (fderiv ℝ positiveEvaluationProductTest) (positiveEvaluationVector g s)
      (Pi.single i 1) (Pi.single j 1) : ℂ) * Q g.1 (-(s i : ℂ)) (-(s j : ℂ)) =
      interactionWeight 1 s i j *
        (deriv (positiveComplexProbe g) (s i) * positiveComplexProbe g (s j) -
          positiveComplexProbe g (s i) * deriv (positiveComplexProbe g) (s j)) *
        ∏ k ∈ (Finset.univ.erase i).erase j, positiveComplexProbe g (s k) := by
  rw [positiveEvaluation_mixed_complex g s (fun k => (hs k).le) hij,
    deriv_positiveComplexProbe_eq g (hs i), deriv_positiveComplexProbe_eq g (hs j)]
  have h := positive_probe_cross_covariation g (hs i) (hs j) (fun he => hij (hinj he))
  dsimp only at h
  change _ = interactionWeight 1 s i j *
    (((deriv (positiveProbe g) (s i) : ℝ) : ℂ) * (positiveProbe g (s j) : ℂ) -
      (positiveProbe g (s i) : ℂ) * ((deriv (positiveProbe g) (s j) : ℝ) : ℂ)) * _
  calc
    _ = (-(1 : ℂ) / (g.1.1 (-(s i : ℂ))) ^ 2 *
      (-(1 : ℂ) / (g.1.1 (-(s j : ℂ))) ^ 2) *
      Q g.1 (-(s i : ℂ)) (-(s j : ℂ))) *
      ∏ k ∈ (Finset.univ.erase i).erase j, positiveComplexProbe g (s k) := by ring
    _ = _ := by rw [h]; simp only [interactionWeight, one_mul]

/-- Complex form of the exact finite Taylor contraction; taking real parts recovers
all the real evaluation characteristics without an extra reality hypothesis. -/
theorem positiveEvaluation_generator_complex_eq {n : ℕ} (θ : ℝ) (κ : PositiveBranch)
    (g : EPlus) (s : Fin n → ℝ) (hs : ∀ i, 0 < s i) (hinj : Function.Injective s) :
    (∑ i, (fderiv ℝ positiveEvaluationProductTest (positiveEvaluationVector g s) (Pi.single i 1) : ℂ) *
      positiveDrift θ κ g.1.1 (-(s i : ℂ))) +
      (1 / 2 : ℂ) * ∑ i, ∑ j,
        (fderiv ℝ (fderiv ℝ positiveEvaluationProductTest) (positiveEvaluationVector g s)
          (Pi.single i 1) (Pi.single j 1) : ℂ) * Q g.1 (-(s i : ℂ)) (-(s j : ℂ)) =
      positiveProbeOperator θ κ.kappa.re g s := by
  let x := positiveEvaluationVector g s
  let M (i j : Fin n) : ℂ :=
    (fderiv ℝ (fderiv ℝ positiveEvaluationProductTest) x (Pi.single i 1) (Pi.single j 1) : ℂ) *
      Q g.1 (-(s i : ℂ)) (-(s j : ℂ))
  have hMsym (i j : Fin n) : M i j = M j i := by
    dsimp only [M]
    rw [positiveEvaluation_Q_symm g (-(s j : ℂ)) (-(s i : ℂ))]
    by_cases hij : i = j
    · subst j; rfl
    · rw [fderiv₂_positiveEvaluationProductTest_mixed x (positiveEvaluationVector_gt g s (fun k => (hs k).le)) hij,
        fderiv₂_positiveEvaluationProductTest_mixed x (positiveEvaluationVector_gt g s (fun k => (hs k).le)) (Ne.symm hij),
        evaluation_erase_comm]
      push_cast
      ring
  have hmatrix := sum_matrix_eq_diag_add_increasingPairs M hMsym
  let D (i : Fin n) : ℂ :=
    ((s i : ℂ) ^ 2 / 2 * deriv (deriv (positiveComplexProbe g)) (s i) +
      (θ : ℂ) / 2 * (s i : ℂ) * deriv (positiveComplexProbe g) (s i) +
      (-κ.kappa / 2 * (s i : ℂ)) * positiveComplexProbe g (s i)) *
      ∏ k ∈ Finset.univ.erase i, positiveComplexProbe g (s k)
  change _ + (1 / 2 : ℂ) * (∑ i, ∑ j, M i j) = _
  rw [hmatrix]
  calc
    _ = (∑ i, ((fderiv ℝ positiveEvaluationProductTest x (Pi.single i 1) : ℂ) *
          positiveDrift θ κ g.1.1 (-(s i : ℂ)) + (1 / 2 : ℂ) * M i i)) +
        ∑ p ∈ increasingPairs n, M p.1 p.2 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    _ = (∑ i, D i) + productCovariation 1 (positiveComplexProbe g) s := by
      congr 1
      · apply Finset.sum_congr rfl
        intro i _
        simpa only [M, D, x, mul_assoc] using positiveEvaluation_diagonal_drift θ κ g s hs i
      · apply Finset.sum_congr rfl
        intro p hp
        exact positiveEvaluation_cross_term g s hs hinj (ne_of_lt (Finset.mem_filter.mp hp).2)
    _ = _ := positive_product_drift_eq_generator θ κ g s

/-- The exact real evaluation generator of (43)–(46), with every ordered bracket pair. -/
theorem positiveEvaluation_generator_eq {n : ℕ} (θ : ℝ) (κ : PositiveBranch)
    (g : EPlus) (s : Fin n → ℝ) (hs : ∀ i, 0 < s i) (hinj : Function.Injective s) :
    (∑ i, fderiv ℝ positiveEvaluationProductTest (positiveEvaluationVector g s) (Pi.single i 1) *
      (positiveDrift θ κ g.1.1 (-(s i : ℂ))).re) +
      (1 / 2 : ℝ) * ∑ i, ∑ j,
        fderiv ℝ (fderiv ℝ positiveEvaluationProductTest) (positiveEvaluationVector g s)
          (Pi.single i 1) (Pi.single j 1) * (Q g.1 (-(s i : ℂ)) (-(s j : ℂ))).re =
      (positiveProbeOperator θ κ.kappa.re g s).re := by
  have h := congrArg Complex.re (positiveEvaluation_generator_complex_eq θ κ g s hs hinj)
  have hc : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [hc] at h
  simpa only [Complex.add_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, mul_zero, sub_zero] using h

/-- The source finite-vector Taylor estimate applies to this genuine smooth test;
its quadratic control uses all real coordinate increments and no representation assumption. -/
theorem positiveEvaluationProductTest_taylor_uniform_bound {n : ℕ}
    (K : Set (Fin n → ℝ)) (hK : IsCompact K) (hconv : Convex ℝ K)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (u : ℕ → Fin n → ℝ) (N : ℕ), (∀ k ≤ N, u k ∈ K) →
      (∀ k < N, dist (u k) (u (k + 1)) < δ) →
        ‖LaguerreGeneral.Internal.vectorTaylorSum positiveEvaluationProductTest u N‖ ≤
          ε * ∑ k ∈ Finset.range N, ∑ i, (u (k + 1) i - u k i) ^ 2 :=
  LaguerreGeneral.Internal.finite_vector_taylor_uniform_bound positiveEvaluationProductTest
    (contDiff_positiveEvaluationProductTest (k := 2)) K hK hconv ε hε

end LaguerrePolyaEvolutions
