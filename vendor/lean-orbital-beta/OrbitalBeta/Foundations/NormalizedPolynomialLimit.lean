module

public import OrbitalBeta.Foundations.OVElementary
public import OrbitalBeta.Foundations.InfinityCanonical
public import OrbitalBeta.Boundary.InfinityClassification
public import Mathlib.Algebra.Polynomial.Reverse

/-!
Coefficient convergence of normalized root polynomials. These statements do not
assert locally uniform convergence of entire functions.
-/
@[expose] public section
noncomputable section
open Filter
open scoped BigOperators Topology
namespace OrbitalBeta.Foundations
open Draft

/-- The canonical coefficient sequence, in the sign convention of Theorem 1.13. -/
def canonicalCoefficient (ω : Omega) (p : ℕ) : ℝ :=
  (-1 : ℝ)^p * canonicalElementary ω p

/-- The finite normalized root product at level n+1. -/
def normalizedRootPolynomial (a : Draft.Array) (n : ℕ) : Polynomial ℝ :=
  ∏ j : Fin (n + 1),
    (1 - Polynomial.C ((a n).val j / (n + 1 : ℕ)) * Polynomial.X)

private theorem reflect_prod_X_sub_C {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    Polynomial.reflect s.card (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))) =
      ∏ i ∈ s, (1 - Polynomial.C (f i) * Polynomial.X) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.card_insert_of_notMem hi, Finset.prod_insert hi, Finset.prod_insert hi,
        show s.card + 1 = 1 + s.card by omega]
      rw [Polynomial.reflect_mul _ _ (by simp) (by simp)]
      rw [ih]
      simp [Polynomial.reflect_sub, Polynomial.reflect_C]

private theorem coeff_prod_normalized (N p : ℕ) (f : Fin N → ℝ) (hp : p ≤ N) :
    (∏ i : Fin N, (1 - Polynomial.C (f i) * Polynomial.X)).coeff p =
      (-1 : ℝ)^p * MvPolynomial.aeval f (MvPolynomial.esymm (Fin N) ℝ p) := by
  have hprod := reflect_prod_X_sub_C (Finset.univ : Finset (Fin N)) f
  simp only [Finset.card_univ, Fintype.card_fin] at hprod
  rw [← hprod, Polynomial.coeff_reflect, Polynomial.revAt_le hp]
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm]
  have hV := Multiset.prod_X_sub_C_coeff (Finset.univ.val.map f)
    (k := N - p) (by simp)
  simpa only [Multiset.card_map, ← Finset.card_def, Finset.card_univ, Fintype.card_fin, Nat.sub_sub_self hp,
    Finset.prod, Multiset.map_map, Function.comp_def] using hV

/-- Exact finite-level coefficient identity, valid as soon as the level is at least the index. -/
theorem normalizedRootPolynomial_coeff (a : Draft.Array) (n p : ℕ) (hp : p ≤ n + 1) :
    (normalizedRootPolynomial a n).coeff p = (-1 : ℝ)^p * normalizedElementary a n p :=
  coeff_prod_normalized (n + 1) p (fun j => (a n).val j / (n + 1 : ℕ)) hp

/-- O-V convergence gives coefficient convergence of the normalized root products. -/
theorem tendsto_normalizedRootPolynomial_coeff {a : Draft.Array} {ω : Omega}
    (hω : OVLimit a ω) (p : ℕ) :
    Tendsto (fun n => (normalizedRootPolynomial a n).coeff p) atTop
      (𝓝 (canonicalCoefficient ω p)) := by
  have h := (tendsto_normalizedElementary_of_ovLimit hω p).const_mul ((-1 : ℝ)^p)
  apply h.congr'
  filter_upwards [eventually_ge_atTop p] with n hn
  exact (normalizedRootPolynomial_coeff a n p (by omega)).symm

/-- The canonical coefficients agree with those of the actual infinity array. -/
theorem canonicalCoefficient_eq_derivativeCoefficients_infinityArray (ω : Omega) :
    canonicalCoefficient ω = derivativeCoefficients (infinityArray ω) := by
  funext p
  rw [canonicalCoefficient,
    canonicalElementary_eq_derivativeCoefficients (infinityArray ω) (infinityArray_consistent ω)
      (infinityArray_ovLimit ω) p, ← mul_assoc, ← mul_pow]
  simp

 
theorem tendsto_finiteGeneratingCoefficient_canonicalCoefficient (ω : Omega) (p : ℕ) :
    Tendsto (fun m => finiteGeneratingCoefficient ω m p) atTop (𝓝 (canonicalCoefficient ω p)) := by
  rw [canonicalCoefficient_eq_derivativeCoefficients_infinityArray]
  exact tendsto_finiteGeneratingCoefficient_of_derivative_consistent (infinityArray ω)
    (infinityArray_consistent ω) (infinityArray_ovLimit ω) p

@[simp] theorem canonicalCoefficient_zero (ω : Omega) : canonicalCoefficient ω 0 = 1 := by
  simp [canonicalCoefficient]

theorem canonicalCoefficient_one (ω : Omega) : canonicalCoefficient ω 1 = -ω.gamma1 :=
  tendsto_nhds_unique (tendsto_finiteGeneratingCoefficient_canonicalCoefficient ω 1)
    (tendsto_finiteGeneratingCoefficient_one ω)

theorem canonicalCoefficient_two (ω : Omega) :
    canonicalCoefficient ω 2 = (ω.gamma1^2 - ω.delta) / 2 :=
  tendsto_nhds_unique (tendsto_finiteGeneratingCoefficient_canonicalCoefficient ω 2)
    (tendsto_finiteGeneratingCoefficient_two ω)

end OrbitalBeta.Foundations
