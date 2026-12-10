module

public import OrbitalBeta.Foundations.DunklPairing
public import Mathlib.Analysis.Complex.Basic

/-! Coefficient-map compatibility of the canonical divided differences,
actual polynomial Dunkl operators, their constructed polynomial action,
and their coefficient pairing. Complexification is the actual coefficient
map from real to complex polynomials, with no analytic hypothesis. -/
@[expose] public section
noncomputable section
open MvPolynomial
open scoped BigOperators
namespace OrbitalBeta.Foundations

section AlgebraMap
variable {R S σ : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    [Fintype σ] [DecidableEq σ]

omit [Fintype σ] in
/-- The uniquely constructed polynomial divided difference is natural
under coefficient maps between coefficient domains. -/
theorem map_swapDividedDifference (φ : R →+* S) (i j : σ) (p : MvPolynomial σ R) :
    MvPolynomial.map φ (swapDividedDifference i j p) =
      swapDividedDifference i j (MvPolynomial.map φ p) := by
  by_cases hij : i = j
  · subst j
    simp
  · apply swapDividedDifference_unique hij
    have h := congrArg (MvPolynomial.map φ) (mul_swapDividedDifference i j p)
    simpa only [map_mul, map_sub, map_X, map_rename] using h

/-- Coefficient maps intertwine the actual Dunkl operators, with the
coupling mapped by the same ring homomorphism. -/
theorem map_dunklPolynomial (φ : R →+* S) (κ : R) (i : σ) (p : MvPolynomial σ R) :
    MvPolynomial.map φ (dunklPolynomial κ i p) =
      dunklPolynomial (φ κ) i (MvPolynomial.map φ p) := by
  simp only [dunklPolynomial_apply, map_add, map_mul, map_C, map_sum,
    pderiv_map, map_swapDividedDifference]

/-- Both the operator polynomial and its argument are mapped: this is
the actual action compatibility across coefficient fields. -/
theorem map_dunklAction_apply (φ : R →+* S) (κ : R) (p q : MvPolynomial σ R) :
    MvPolynomial.map φ (dunklAction κ p q) =
      dunklAction (φ κ) (MvPolynomial.map φ p) (MvPolynomial.map φ q) := by
  induction p using MvPolynomial.induction_on generalizing q with
  | C c =>
    simp only [map_C, dunklAction_C, Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply, Module.End.one_apply, MvPolynomial.smul_eq_C_mul,
      map_mul, map_C]
  | add p r hp hr =>
    simp only [map_add, LinearMap.add_apply, hp, hr]
  | mul_X p i hp =>
    rw [dunklAction_mul_apply, dunklAction_X, hp, map_dunklPolynomial,
      map_mul, map_X, dunklAction_mul_apply, dunklAction_X]

/-- The actual contravariant pairing is natural under coefficient maps. -/
theorem map_dunklPairing (φ : R →+* S) (κ : R) (p q : MvPolynomial σ R) :
    φ (dunklPairing κ p q) =
      dunklPairing (φ κ) (MvPolynomial.map φ p) (MvPolynomial.map φ q) := by
  unfold dunklPairing
  rw [← MvPolynomial.coeff_map (f := φ) (dunklAction κ p q) 0, map_dunklAction_apply]

end AlgebraMap

/-- The actual real-to-complex coefficient map. -/
def complexifyPolynomial {σ : Type*} (p : MvPolynomial σ ℝ) : MvPolynomial σ ℂ :=
  MvPolynomial.map Complex.ofRealHom p

section RealComplex
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

omit [Fintype σ] in
theorem complexifyPolynomial_swapDividedDifference (i j : σ) (p : MvPolynomial σ ℝ) :
    complexifyPolynomial (swapDividedDifference i j p) =
      swapDividedDifference i j (complexifyPolynomial p) :=
  map_swapDividedDifference Complex.ofRealHom i j p

omit [Fintype σ] [DecidableEq σ] in
theorem complexifyPolynomial_pderiv (i : σ) (p : MvPolynomial σ ℝ) :
    complexifyPolynomial (pderiv i p) = pderiv i (complexifyPolynomial p) :=
  pderiv_map.symm

theorem complexifyPolynomial_dunklPolynomial (κ : ℝ) (i : σ) (p : MvPolynomial σ ℝ) :
    complexifyPolynomial (dunklPolynomial κ i p) =
      dunklPolynomial (κ : ℂ) i (complexifyPolynomial p) :=
  map_dunklPolynomial Complex.ofRealHom κ i p

theorem complexifyPolynomial_dunklAction (κ : ℝ) (p q : MvPolynomial σ ℝ) :
    complexifyPolynomial (dunklAction κ p q) =
      dunklAction (κ : ℂ) (complexifyPolynomial p) (complexifyPolynomial q) :=
  map_dunklAction_apply Complex.ofRealHom κ p q

theorem complexifyPolynomial_dunklPairing (κ : ℝ) (p q : MvPolynomial σ ℝ) :
    ((dunklPairing κ p q : ℝ) : ℂ) =
      dunklPairing (κ : ℂ) (complexifyPolynomial p) (complexifyPolynomial q) :=
  map_dunklPairing Complex.ofRealHom κ p q

end RealComplex
end OrbitalBeta.Foundations
