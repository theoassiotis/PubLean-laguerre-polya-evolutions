module

public import OrbitalBeta.Foundations.MultilinearDiagonalPolynomial
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! A concrete, not necessarily symmetric, continuous multilinear lift of a
complex homogeneous polynomial. Each exponent is represented by its finite
coordinate slots. The operator norm has no polarization factorial loss. -/
@[expose] public section
noncomputable section
open MvPolynomial
open scoped BigOperators Classical
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ]

/-- Product of one chosen coordinate in each multilinear slot. -/
def coordinateProductMultilinear {n : ℕ} (w : Fin n → σ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => σ → ℂ) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compContinuousLinearMap
    (fun k => ContinuousLinearMap.proj (R := ℂ) (w k))

omit [Fintype σ] in
@[simp] theorem coordinateProductMultilinear_apply {n : ℕ} (w : Fin n → σ)
    (v : Fin n → σ → ℂ) :
    coordinateProductMultilinear w v = ∏ k, v k (w k) := by
  simp [coordinateProductMultilinear]

theorem norm_coordinateProductMultilinear_le {n : ℕ} (w : Fin n → σ) :
    ‖coordinateProductMultilinear w‖ ≤ 1 := by
  apply ContinuousMultilinearMap.opNorm_le_bound zero_le_one
  intro v
  simp only [coordinateProductMultilinear_apply, norm_prod, one_mul]
  gcongr with k
  exact norm_le_pi_norm (v k) (w k)

/-- The slots of an exponent include each variable exactly its multiplicity. -/
def exponentSlotEquiv (d : σ →₀ ℕ) (n : ℕ) (hd : d.degree = n) :
    Fin n ≃ (i : σ) × Fin (d i) :=
  Fintype.equivOfCardEq (by simpa [Fintype.card_sigma, Finsupp.degree_eq_sum] using hd.symm)

def exponentWord (d : σ →₀ ℕ) (n : ℕ) (hd : d.degree = n) : Fin n → σ :=
  fun k => (exponentSlotEquiv d n hd k).1

theorem prod_exponentWord (d : σ →₀ ℕ) (n : ℕ) (hd : d.degree = n) (z : σ → ℂ) :
    (∏ k : Fin n, z (exponentWord d n hd k)) = d.prod (fun i m => z i ^ m) := by
  classical
  change (∏ k : Fin n, z ((exponentSlotEquiv d n hd k).1)) = _
  have he := Equiv.prod_comp (exponentSlotEquiv d n hd) (fun s : (i : σ) × Fin (d i) => z s.1)
  rw [he]
  rw [Fintype.prod_sigma]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (Finsupp.prod_fintype _ _ (fun _ => pow_zero _)).symm

/-- The actual unit-coefficient monomial lift. -/
def monomialMultilinear (d : σ →₀ ℕ) (n : ℕ) (hd : d.degree = n) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => σ → ℂ) ℂ :=
  coordinateProductMultilinear (exponentWord d n hd)

theorem monomialMultilinear_diagonal (d : σ →₀ ℕ) (n : ℕ) (hd : d.degree = n)
    (z : σ → ℂ) :
    monomialMultilinear d n hd (fun _ => z) = eval z (monomial d (1 : ℂ)) := by
  rw [monomialMultilinear, coordinateProductMultilinear_apply, prod_exponentWord, eval_monomial, one_mul]

theorem norm_monomialMultilinear_le (d : σ →₀ ℕ) (n : ℕ) (hd : d.degree = n) :
    ‖monomialMultilinear d n hd‖ ≤ 1 := norm_coordinateProductMultilinear_le _

/-- Sum the actual coefficient-scaled monomial lifts in degree n. -/
def homogeneousPolynomialMultilinear (p : MvPolynomial σ ℂ) (n : ℕ)
    (hp : p.IsHomogeneous n) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => σ → ℂ) ℂ := by
  classical
  exact ∑ d ∈ p.support.attach,
    p.coeff d.val • monomialMultilinear d.val n (by
      rw [Finsupp.degree_apply]
      exact (hp.degree_eq_sum_deg_support d.property).symm)

/-- Exact polynomial diagonal of the constructed coefficient sum. -/
theorem homogeneousPolynomialMultilinear_diagonal (p : MvPolynomial σ ℂ) (n : ℕ)
    (hp : p.IsHomogeneous n) (z : σ → ℂ) :
    homogeneousPolynomialMultilinear p n hp (fun _ => z) = eval z p := by
  classical
  conv_rhs => rw [p.as_sum]
  simp only [homogeneousPolynomialMultilinear, sum_apply,
    smul_apply, smul_eq_mul, monomialMultilinear_diagonal,
    eval_monomial, one_mul, map_sum]
  exact Finset.sum_attach p.support (fun d : σ →₀ ℕ => p.coeff d * d.prod (fun i m => z i ^ m))

/-- No factorial amplification: the norm is bounded by the coefficient ℓ1 sum. -/
theorem norm_homogeneousPolynomialMultilinear_le (p : MvPolynomial σ ℂ) (n : ℕ)
    (hp : p.IsHomogeneous n) :
    ‖homogeneousPolynomialMultilinear p n hp‖ ≤ ∑ d ∈ p.support, ‖p.coeff d‖ := by
  classical
  unfold homogeneousPolynomialMultilinear
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ d ∈ p.support.attach, ‖p.coeff d.val‖ := by
      apply Finset.sum_le_sum
      intro d hd
      rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_monomialMultilinear_le _ _ _)
    _ = _ := by
          exact Finset.sum_attach p.support (fun d : σ →₀ ℕ => ‖p.coeff d‖)

/-- A concrete existence theorem retaining both the exact diagonal and norm. -/
theorem exists_multilinear_homogeneous_polynomial (p : MvPolynomial σ ℂ) (n : ℕ)
    (hp : p.IsHomogeneous n) :
    ∃ T : ContinuousMultilinearMap ℂ (fun _ : Fin n => σ → ℂ) ℂ,
      (∀ z, T (fun _ => z) = eval z p) ∧ ‖T‖ ≤ ∑ d ∈ p.support, ‖p.coeff d‖ :=
  ⟨homogeneousPolynomialMultilinear p n hp,
    homogeneousPolynomialMultilinear_diagonal p n hp,
    norm_homogeneousPolynomialMultilinear_le p n hp⟩

end OrbitalBeta.Foundations
