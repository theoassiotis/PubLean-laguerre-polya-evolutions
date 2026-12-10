module

public import LaguerreGeneral.Internal.PolynomialPairCorrection
public import LaguerreGeneral.Internal.FirstOrderChainRule
public import LaguerreGeneral.Internal.RootPolynomialSubstitution
public import LaguerreGeneral.Internal.ElementaryDrift
public import LaguerreGeneral.Internal.ElementaryCovariance
import Mathlib.Tactic

public section

open scoped BigOperators
open MvPolynomial

namespace LaguerreGeneral.Internal

/-- The complete pointwise source correction for an arbitrary elementary-coordinate
polynomial, at actual residue weights and injective lower nodes. -/
lemma rootPolynomial_pair_correction_one (n : ℕ) (θ : ℝ) (r : MvPolynomial (Fin n) ℝ)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x) (y : Fin n → ℝ) (hy : Function.Injective y) :
    b2Expr (n + 1) θ (fun t => MvPolynomial.eval₂ (MvPolynomial.eval (residueWeightExpr n x y)) t
        (rootPolynomialLift n r)) x -
      b2Expr n θ (fun t => MvPolynomial.eval t (elementarySubstitution n r)) y -
      θ * b1Expr (n + 1) (fun t => MvPolynomial.eval₂ (MvPolynomial.eval (residueWeightExpr n x y)) t
        (rootPolynomialLift n r)) x =
      -(∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (x i + x j) / (x i - x j) ^ 2 * MvPolynomial.eval (residueWeightExpr n x y)
          (dirichletPairSecondOrderPolynomial n θ i j
            (MvPolynomial.eval (fun a => MvPolynomial.C (x a)) (rootPolynomialLift n r)))) := by
  let w := residueWeightExpr n x y
  let A : Fin n → MvPolynomial (Fin (n + 1)) ℝ := fun k =>
    MvPolynomial.map (MvPolynomial.eval w) (weightedElementaryPolynomial n (k.val + 1))
  let B : Fin n → MvPolynomial (Fin n) ℝ := fun k => MvPolynomial.esymm (Fin n) ℝ (k.val + 1)
  let W : Fin n → MvPolynomial (Fin (n + 1)) ℝ := fun k =>
    specializedWeightedElementary n (k.val + 1) x
  let S := Finset.univ.filter (fun α : Fin (n + 1) × Fin (n + 1) => α.1 < α.2)
  let c : (Fin (n + 1) × Fin (n + 1)) → ℝ := fun α => (x α.1 + x α.2) / (x α.1 - x α.2) ^ 2
  have hv (k : Fin n) : MvPolynomial.eval x (A k) = MvPolynomial.eval y (B k) := by
    simpa only [A, B, w, MvPolynomial.eval₂_eq_eval_map] using
      weightedElementary_residue_coordinates n x hx y k
  have hw (k : Fin n) : MvPolynomial.eval w (W k) = MvPolynomial.eval y (B k) := by
    rw [show W k = specializedWeightedElementary n (k.val + 1) x from rfl,
      eval_specializedWeightedElementary, MvPolynomial.eval₂_eq_eval_map]
    exact hv k
  have hd (k : Fin n) :
      polynomialDiagonalValue (n + 1) x
          (fun i => 2 * θ * ∑ j ∈ Finset.univ.erase i, x i / (x i - x j)) (A k) x -
        polynomialDiagonalValue n y
          (fun i => 2 * θ * ∑ j ∈ Finset.univ.erase i, y i / (y i - y j)) (B k) y -
        polynomialDiagonalValue (n + 1) (fun _ => 0) (fun _ => θ * 1) (A k) x =
      -(∑ α ∈ S, c α * MvPolynomial.eval w (dirichletPairSecondOrderPolynomial n θ α.1 α.2 (W k))) := by
    simpa only [polynomialDiagonalValue_b2, polynomialDiagonalValue_firstOrder_smul,
      polynomialDiagonalValue_b1, polynomialDiagonalValue_constant_drift, mul_one, A, B, W, S, c, w, sum_strict_pairs_uncurry,
      MvPolynomial.eval₂_eq_eval_map] using
        elementary_drift_residue_one n (k.val + 1) (Nat.succ_le_of_lt k.isLt) θ x hx y hy
  have hc (k l : Fin n) :
      (∑ i : Fin n, y i * MvPolynomial.eval y (MvPolynomial.pderiv i (B k)) *
        MvPolynomial.eval y (MvPolynomial.pderiv i (B l))) =
      (∑ i : Fin (n + 1), x i * MvPolynomial.eval x (MvPolynomial.pderiv i (A k)) *
        MvPolynomial.eval x (MvPolynomial.pderiv i (A l))) +
      ∑ α ∈ S, c α * (w α.1 * w α.2 *
        MvPolynomial.eval w (weightPairDerivative n α.1 α.2 (W k)) *
          MvPolynomial.eval w (weightPairDerivative n α.1 α.2 (W l))) := by
    have hc0 := elementary_covariance_residue_one n x hx y k l
    simp only [MvPolynomial.eval₂_eq_eval_map, pow_one] at hc0
    dsimp only [A, B, S, c, W, w]
    simp only [MvPolynomial.pderiv_map]
    rw [hc0, sum_strict_pairs_uncurry]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have h := polynomialDiagonal_pair_correction n (n + 1) n θ S c
    x
    (fun i => 2 * θ * ∑ j ∈ Finset.univ.erase i, x i / (x i - x j)) (fun _ => θ * 1)
    y
    (fun i => 2 * θ * ∑ j ∈ Finset.univ.erase i, y i / (y i - y j))
    A B W x y w hv hw hd hc r
  simp only [polynomialDiagonalValue_b2, polynomialDiagonalValue_firstOrder_smul,
    polynomialDiagonalValue_b1] at h
  dsimp only [A, B, W, S, c] at h
  rw [← map_rootPolynomialLift_substitution, ← elementarySubstitution_eq_substitution,
    ← specialize_rootPolynomialLift_substitution] at h
  simpa only [sum_strict_pairs_uncurry, MvPolynomial.eval₂_eq_eval_map, w] using h

/-- The complete pointwise source correction for an arbitrary elementary-coordinate
polynomial, at actual residue weights and injective lower nodes. -/
lemma rootPolynomial_pair_correction_two (n : ℕ) (θ : ℝ) (r : MvPolynomial (Fin n) ℝ)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x) (y : Fin n → ℝ) (hy : Function.Injective y) :
    jackDifferentialExpr (n + 1) θ (fun t => MvPolynomial.eval₂ (MvPolynomial.eval (residueWeightExpr n x y)) t
        (rootPolynomialLift n r)) x -
      jackDifferentialExpr n θ (fun t => MvPolynomial.eval t (elementarySubstitution n r)) y -
      2 * θ * b3Expr (n + 1) (fun t => MvPolynomial.eval₂ (MvPolynomial.eval (residueWeightExpr n x y)) t
        (rootPolynomialLift n r)) x =
      -(∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (2 * x i * x j) / (x i - x j) ^ 2 * MvPolynomial.eval (residueWeightExpr n x y)
          (dirichletPairSecondOrderPolynomial n θ i j
            (MvPolynomial.eval (fun a => MvPolynomial.C (x a)) (rootPolynomialLift n r)))) := by
  let w := residueWeightExpr n x y
  let A : Fin n → MvPolynomial (Fin (n + 1)) ℝ := fun k =>
    MvPolynomial.map (MvPolynomial.eval w) (weightedElementaryPolynomial n (k.val + 1))
  let B : Fin n → MvPolynomial (Fin n) ℝ := fun k => MvPolynomial.esymm (Fin n) ℝ (k.val + 1)
  let W : Fin n → MvPolynomial (Fin (n + 1)) ℝ := fun k =>
    specializedWeightedElementary n (k.val + 1) x
  let S := Finset.univ.filter (fun α : Fin (n + 1) × Fin (n + 1) => α.1 < α.2)
  let c : (Fin (n + 1) × Fin (n + 1)) → ℝ := fun α => (2 * x α.1 * x α.2) / (x α.1 - x α.2) ^ 2
  have hv (k : Fin n) : MvPolynomial.eval x (A k) = MvPolynomial.eval y (B k) := by
    simpa only [A, B, w, MvPolynomial.eval₂_eq_eval_map] using
      weightedElementary_residue_coordinates n x hx y k
  have hw (k : Fin n) : MvPolynomial.eval w (W k) = MvPolynomial.eval y (B k) := by
    rw [show W k = specializedWeightedElementary n (k.val + 1) x from rfl,
      eval_specializedWeightedElementary, MvPolynomial.eval₂_eq_eval_map]
    exact hv k
  have hd (k : Fin n) :
      polynomialDiagonalValue (n + 1) (fun i => x i ^ 2)
          (fun i => 2 * θ * ∑ j ∈ Finset.univ.erase i, x i ^ 2 / (x i - x j)) (A k) x -
        polynomialDiagonalValue n (fun i => y i ^ 2)
          (fun i => 2 * θ * ∑ j ∈ Finset.univ.erase i, y i ^ 2 / (y i - y j)) (B k) y -
        polynomialDiagonalValue (n + 1) (fun _ => 0) (fun i => 2 * θ * x i) (A k) x =
      -(∑ α ∈ S, c α * MvPolynomial.eval w (dirichletPairSecondOrderPolynomial n θ α.1 α.2 (W k))) := by
    simpa only [polynomialDiagonalValue_jack, polynomialDiagonalValue_firstOrder_smul,
      polynomialDiagonalValue_b3, mul_one, A, B, W, S, c, w, sum_strict_pairs_uncurry,
      MvPolynomial.eval₂_eq_eval_map] using
        elementary_drift_residue_two n (k.val + 1) (Nat.succ_le_of_lt k.isLt) θ x hx y hy
  have hc (k l : Fin n) :
      (∑ i : Fin n, y i ^ 2 * MvPolynomial.eval y (MvPolynomial.pderiv i (B k)) *
        MvPolynomial.eval y (MvPolynomial.pderiv i (B l))) =
      (∑ i : Fin (n + 1), x i ^ 2 * MvPolynomial.eval x (MvPolynomial.pderiv i (A k)) *
        MvPolynomial.eval x (MvPolynomial.pderiv i (A l))) +
      ∑ α ∈ S, c α * (w α.1 * w α.2 *
        MvPolynomial.eval w (weightPairDerivative n α.1 α.2 (W k)) *
          MvPolynomial.eval w (weightPairDerivative n α.1 α.2 (W l))) := by
    have hc0 := elementary_covariance_residue_two n x hx y k l
    simp only [MvPolynomial.eval₂_eq_eval_map] at hc0
    dsimp only [A, B, S, c, W, w]
    simp only [MvPolynomial.pderiv_map]
    rw [hc0, sum_strict_pairs_uncurry]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have h := polynomialDiagonal_pair_correction n (n + 1) n θ S c
    (fun i => x i ^ 2)
    (fun i => 2 * θ * ∑ j ∈ Finset.univ.erase i, x i ^ 2 / (x i - x j)) (fun i => 2 * θ * x i)
    (fun i => y i ^ 2)
    (fun i => 2 * θ * ∑ j ∈ Finset.univ.erase i, y i ^ 2 / (y i - y j))
    A B W x y w hv hw hd hc r
  simp only [polynomialDiagonalValue_jack, polynomialDiagonalValue_firstOrder_smul,
    polynomialDiagonalValue_b3] at h
  dsimp only [A, B, W, S, c] at h
  rw [← map_rootPolynomialLift_substitution, ← elementarySubstitution_eq_substitution,
    ← specialize_rootPolynomialLift_substitution] at h
  simpa only [sum_strict_pairs_uncurry, MvPolynomial.eval₂_eq_eval_map, w] using h

end LaguerreGeneral.Internal
