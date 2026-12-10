module

public import LaguerreGeneral.Internal.ResidueElementary
public import LaguerreGeneral.Internal.SymmetricCoordinates
public import LaguerreGeneral.Internal.PolynomialExpectation
import Mathlib.Tactic

@[expose] public section

open scoped BigOperators
open MvPolynomial

namespace LaguerreGeneral.Internal

/-- Upper-node elementary polynomials with one omitted variable, over any coefficient ring. -/
noncomputable def omittedElementaryPolynomial (R : Type*) [CommSemiring R]
    (n k : ℕ) (j : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) R :=
  ∑ s ∈ (Finset.univ.erase j).powersetCard k, ∏ i ∈ s, MvPolynomial.X i

/-- An elementary lower-root coordinate as a polynomial in upper nodes, whose
coefficients are polynomials in all n+1 residue weights. -/
noncomputable def weightedElementaryPolynomial (n k : ℕ) :
    MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) ℝ) :=
  ∑ j, MvPolynomial.C (MvPolynomial.X j) *
    omittedElementaryPolynomial (MvPolynomial (Fin (n + 1)) ℝ) n k j

lemma omittedElementaryPolynomial_isHomogeneous (R : Type*) [CommSemiring R]
    (n k : ℕ) (j : Fin (n + 1)) :
    (omittedElementaryPolynomial R n k j).IsHomogeneous k := by
  classical
  unfold omittedElementaryPolynomial
  apply MvPolynomial.IsHomogeneous.sum
  intro s hs
  have hcard := (Finset.mem_powersetCard.mp hs).2
  simpa only [Finset.sum_const, smul_eq_mul, mul_one, hcard] using
    MvPolynomial.IsHomogeneous.prod s (fun i : Fin (n + 1) => MvPolynomial.X (R := R) i)
      (fun _ => 1) (fun i _ => MvPolynomial.isHomogeneous_X R i)

lemma weightedElementaryPolynomial_isHomogeneous (n k : ℕ) :
    (weightedElementaryPolynomial n k).IsHomogeneous k := by
  apply MvPolynomial.IsHomogeneous.sum
  intro j _
  exact (omittedElementaryPolynomial_isHomogeneous _ n k j).C_mul _

/-- Substitute the weight-linear characteristic coefficients into elementary coordinates. -/
noncomputable def rootPolynomialLift (n : ℕ) :
    MvPolynomial (Fin n) ℝ →ₐ[ℝ]
      MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) ℝ) :=
  MvPolynomial.aeval (fun i : Fin n => weightedElementaryPolynomial n (i.val + 1))

lemma rootPolynomialLift_monomial_isHomogeneous (n : ℕ) (d : Fin n →₀ ℕ) (c : ℝ) :
    (rootPolynomialLift n (MvPolynomial.monomial d c)).IsHomogeneous
      (Finsupp.weight (fun i : Fin n => i.val + 1) d) := by
  rw [rootPolynomialLift, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_apply]
  apply MvPolynomial.IsHomogeneous.C_mul
  change (∏ i ∈ d.support, weightedElementaryPolynomial n (i.val + 1) ^ d i).IsHomogeneous _
  have h := MvPolynomial.IsHomogeneous.prod d.support
    (fun i : Fin n => weightedElementaryPolynomial n (i.val + 1) ^ d i)
    (fun i => (i.val + 1) * d i)
    (fun i _ => (weightedElementaryPolynomial_isHomogeneous n (i.val + 1)).pow (d i))
  simpa only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, mul_comm] using h

lemma rootPolynomialLift_totalDegree_le (n : ℕ) (r : MvPolynomial (Fin n) ℝ) :
    (rootPolynomialLift n r).totalDegree ≤ r.weightedTotalDegree (fun i : Fin n => i.val + 1) := by
  conv_lhs => rw [r.as_sum, map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro d hd
  exact (rootPolynomialLift_monomial_isHomogeneous n d (r.coeff d)).totalDegree_le.trans
    (MvPolynomial.le_weightedTotalDegree _ hd)

lemma eval₂_omittedElementaryPolynomial (n k : ℕ) (j : Fin (n + 1))
    (x w : Fin (n + 1) → ℝ) :
    MvPolynomial.eval₂ (MvPolynomial.eval w) x
      (omittedElementaryPolynomial (MvPolynomial (Fin (n + 1)) ℝ) n k j) =
      omittedElementary n k x j := by
  simp only [omittedElementaryPolynomial, omittedElementary, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_prod,
    MvPolynomial.eval₂_X]

lemma eval₂_weightedElementaryPolynomial (n k : ℕ) (x w : Fin (n + 1) → ℝ) :
    MvPolynomial.eval₂ (MvPolynomial.eval w) x (weightedElementaryPolynomial n k) =
      ∑ j, w j * omittedElementary n k x j := by
  simp only [weightedElementaryPolynomial, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
    MvPolynomial.eval_X, eval₂_omittedElementaryPolynomial]

/-- The lifted polynomial evaluates to the original symmetric polynomial at
actual residue coordinates, using only the proved Vieta coefficient identity. -/
lemma eval₂_rootPolynomialLift_residue (n : ℕ) (r : MvPolynomial (Fin n) ℝ)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x) (y : Fin n → ℝ) :
    MvPolynomial.eval₂ (MvPolynomial.eval (residueWeightExpr n x y)) x (rootPolynomialLift n r) =
      MvPolynomial.eval y (elementarySubstitution n r) := by
  have hhom : (MvPolynomial.eval₂Hom (MvPolynomial.eval (residueWeightExpr n x y)) x).comp
      (rootPolynomialLift n).toRingHom =
      (MvPolynomial.eval y).comp (elementarySubstitution n).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change MvPolynomial.eval₂ (MvPolynomial.eval (residueWeightExpr n x y)) x
          (rootPolynomialLift n (MvPolynomial.C c)) =
        MvPolynomial.eval y (elementarySubstitution n (MvPolynomial.C c))
      simp only [MvPolynomial.algHom_C, MvPolynomial.algebraMap_apply,
        MvPolynomial.algebraMap_eq, MvPolynomial.eval₂_C, MvPolynomial.eval_C]
    · intro i
      change MvPolynomial.eval₂ (MvPolynomial.eval (residueWeightExpr n x y)) x
          (rootPolynomialLift n (MvPolynomial.X i)) =
        MvPolynomial.eval y (elementarySubstitution n (MvPolynomial.X i))
      simp only [rootPolynomialLift, elementarySubstitution, MvPolynomial.aeval_X]
      rw [eval₂_weightedElementaryPolynomial, elementary_eq_residue_sum n x hx y
        (i.val + 1) (Nat.succ_le_of_lt i.isLt)]
  exact congrArg (fun f : MvPolynomial (Fin n) ℝ →+* ℝ => f r) hhom

end LaguerreGeneral.Internal
