module

public import OrbitalBeta.Foundations.DunklComplexification
public import OrbitalBeta.Foundations.SymmetricDunklTaylorPolynomial
public import OrbitalBeta.Foundations.SymmetricDunklComplexCharacterization

/-! The actual real symmetric homogeneous Dunkl Taylor coefficient, after
coefficient complexification, satisfies ALL matching complex symmetric
test pairings. A complex-linear averaged-monomial span argument supplies
the extension; no real/imaginary decomposition or analytic jet premise is
silently assumed. -/
@[expose] public section
noncomputable section
open MvPolynomial
open scoped BigOperators
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem complexifyPolynomial_symmetricPolynomialAverage (p : MvPolynomial σ ℝ) :
    complexifyPolynomial (symmetricPolynomialAverage p) =
      symmetricComplexPolynomialAverage (complexifyPolynomial p) := by
  unfold complexifyPolynomial symmetricPolynomialAverage symmetricComplexPolynomialAverage
  simp only [MvPolynomial.smul_eq_C_mul, map_mul, map_C, map_sum, map_rename,
    map_inv₀, map_natCast]

theorem symmetricComplexPolynomialAverage_add (p q : MvPolynomial σ ℂ) :
    symmetricComplexPolynomialAverage (p+q) =
      symmetricComplexPolynomialAverage p+symmetricComplexPolynomialAverage q := by
  simp only [symmetricComplexPolynomialAverage, map_add, Finset.sum_add_distrib, smul_add]

theorem symmetricComplexPolynomialAverage_smul (c : ℂ) (p : MvPolynomial σ ℂ) :
    symmetricComplexPolynomialAverage (c • p) = c • symmetricComplexPolynomialAverage p := by
  simp only [symmetricComplexPolynomialAverage, map_smul, ← Finset.smul_sum]
  exact smul_comm _ _ _

theorem symmetricComplexPolynomialAverage_eq_self (p : MvPolynomial σ ℂ)
    (hp : p.IsSymmetric) : symmetricComplexPolynomialAverage p = p := by
  unfold symmetricComplexPolynomialAverage
  have he (e : Equiv.Perm σ) : rename e p = p := hp e
  simp_rw [he]
  simp only [Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ symmetricComplexPolynomialAverage_card_ne_zero, one_smul]

/-- Complexified real homogeneous symmetric polynomials span the complex
homogeneous symmetric test space. The proof averages unit monomials and
then extends by complex linearity in their coefficients. -/
theorem complexLinearMap_eq_zero_on_symmetric_of_real_tests
    (L : MvPolynomial σ ℂ →ₗ[ℂ] ℂ) (n : ℕ)
    (hL : ∀ r : MvPolynomial σ ℝ, r.IsHomogeneous n → r.IsSymmetric →
      L (complexifyPolynomial r) = 0)
    (p : MvPolynomial σ ℂ) (hp : p.IsHomogeneous n) (hps : p.IsSymmetric) : L p = 0 := by
  have hmono (d : σ →₀ ℕ) (hd : d.degree = n) :
      L (symmetricComplexPolynomialAverage (monomial d 1)) = 0 := by
    have hrh := symmetricPolynomialAverage_isHomogeneous
      (monomial d (1 : ℝ)) n (isHomogeneous_monomial (1 : ℝ) hd)
    have hrs := symmetricPolynomialAverage_isSymmetric (monomial d (1 : ℝ))
    have h := hL _ hrh hrs
    rw [complexifyPolynomial_symmetricPolynomialAverage] at h
    simpa only [complexifyPolynomial, map_monomial, map_one] using h
  have havg : ∀ q : MvPolynomial σ ℂ, q.IsHomogeneous n →
      L (symmetricComplexPolynomialAverage q) = 0 := by
    intro q hq
    induction hq using IsWeightedHomogeneous.induction_on with
    | zero => simp [symmetricComplexPolynomialAverage]
    | add q r hq hr ihq ihr =>
      rw [symmetricComplexPolynomialAverage_add, map_add, ihq, ihr, add_zero]
    | monomial d c hd =>
      have hd' : d.degree = n := by
        simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using hd
      have hm : (monomial d c : MvPolynomial σ ℂ) = c • monomial d 1 := by
        simp only [smul_monomial, smul_eq_mul, mul_one]
      rw [hm, symmetricComplexPolynomialAverage_smul, map_smul, hmono d hd', smul_zero]
  rw [← symmetricComplexPolynomialAverage_eq_self p hps]
  exact havg p hp

theorem complexify_symmetricDunklHomogeneousTaylor_isHomogeneous
    (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℝ) (n : ℕ) :
    (complexifyPolynomial (symmetricDunklHomogeneousTaylor κ hκ a n)).IsHomogeneous n :=
  (symmetricDunklHomogeneousTaylor_isHomogeneous κ hκ a n).map Complex.ofRealHom

theorem complexify_symmetricDunklHomogeneousTaylor_isSymmetric
    (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℝ) (n : ℕ) :
    (complexifyPolynomial (symmetricDunklHomogeneousTaylor κ hκ a n)).IsSymmetric :=
  (symmetricDunklHomogeneousTaylor_isSymmetric κ hκ a n).map Complex.ofRealHom

/-- The ACTUAL complexified real averaged coefficient satisfies every
matching homogeneous symmetric COMPLEX test pairing. -/
theorem dunklPairing_complexify_symmetricDunklHomogeneousTaylor
    (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℝ) (n : ℕ) (p : MvPolynomial σ ℂ)
    (hp : p.IsHomogeneous n) (hps : p.IsSymmetric) :
    dunklPairing (κ : ℂ) p
      (complexifyPolynomial (symmetricDunklHomogeneousTaylor κ hκ a n)) =
        eval (fun i => (a i : ℂ)) p := by
  let Q := complexifyPolynomial (symmetricDunklHomogeneousTaylor κ hκ a n)
  let aC : σ → ℂ := fun i => (a i : ℂ)
  let L : MvPolynomial σ ℂ →ₗ[ℂ] ℂ :=
    (dunklPairingLinear (κ : ℂ)).flip Q-(aeval aC).toLinearMap
  have hz : L p = 0 := by
    apply complexLinearMap_eq_zero_on_symmetric_of_real_tests L n _ p hp hps
    intro r hr hrs
    change dunklPairing (κ : ℂ) (complexifyPolynomial r)
      (complexifyPolynomial (symmetricDunklHomogeneousTaylor κ hκ a n))-
        eval (fun i => (a i : ℂ)) (complexifyPolynomial r) = 0
    apply sub_eq_zero.mpr
    rw [← complexifyPolynomial_dunklPairing,
      dunklPairing_symmetricDunklHomogeneousTaylor κ hκ a n r hr hrs]
    exact MvPolynomial.map_eval Complex.ofRealHom a r
  exact sub_eq_zero.mp hz

/-- The same complex test data uniquely identify the ACTUAL complexified
real averaged coefficient, with no real-coefficient assumption on f. -/
theorem complexify_symmetricDunklHomogeneousTaylor_unique
    (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℝ) (n : ℕ) (f : MvPolynomial σ ℂ)
    (hf : f.IsHomogeneous n) (hfs : f.IsSymmetric)
    (hpair : ∀ p : MvPolynomial σ ℂ, p.IsHomogeneous n → p.IsSymmetric →
      dunklPairing (κ : ℂ) p f = eval (fun i => (a i : ℂ)) p) :
    f = complexifyPolynomial (symmetricDunklHomogeneousTaylor κ hκ a n) := by
  apply eq_of_symmetric_complex_dunklPairing κ hκ n f _ hf hfs
    (complexify_symmetricDunklHomogeneousTaylor_isHomogeneous κ hκ a n)
    (complexify_symmetricDunklHomogeneousTaylor_isSymmetric κ hκ a n)
  intro p hp hps
  exact (hpair p hp hps).trans
    (dunklPairing_complexify_symmetricDunklHomogeneousTaylor κ hκ a n p hp hps).symm

theorem existsUnique_complexified_symmetricDunklHomogeneousTaylor
    (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℝ) (n : ℕ) :
    ∃! f : MvPolynomial σ ℂ, f.IsHomogeneous n ∧ f.IsSymmetric ∧
      ∀ p : MvPolynomial σ ℂ, p.IsHomogeneous n → p.IsSymmetric →
        dunklPairing (κ : ℂ) p f = eval (fun i => (a i : ℂ)) p := by
  refine ⟨complexifyPolynomial (symmetricDunklHomogeneousTaylor κ hκ a n),
    ⟨complexify_symmetricDunklHomogeneousTaylor_isHomogeneous κ hκ a n,
      complexify_symmetricDunklHomogeneousTaylor_isSymmetric κ hκ a n,
      dunklPairing_complexify_symmetricDunklHomogeneousTaylor κ hκ a n⟩, ?_⟩
  intro f hf
  exact complexify_symmetricDunklHomogeneousTaylor_unique κ hκ a n f hf.1 hf.2.1 hf.2.2

/-- Coefficientwise formal uniqueness for any complex polynomial sequence
satisfying the displayed test data. No analytic-function-to-jet bridge is
asserted or assumed implicitly. -/
theorem complex_symmetricDunklTaylor_sequence_unique
    (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℝ) (f : ℕ → MvPolynomial σ ℂ)
    (hf : ∀ n, (f n).IsHomogeneous n) (hfs : ∀ n, (f n).IsSymmetric)
    (hpair : ∀ n (p : MvPolynomial σ ℂ), p.IsHomogeneous n → p.IsSymmetric →
      dunklPairing (κ : ℂ) p (f n) = eval (fun i => (a i : ℂ)) p) :
    ∀ n, f n = complexifyPolynomial (symmetricDunklHomogeneousTaylor κ hκ a n) :=
  fun n => complexify_symmetricDunklHomogeneousTaylor_unique κ hκ a n (f n) (hf n) (hfs n) (hpair n)

end OrbitalBeta.Foundations
