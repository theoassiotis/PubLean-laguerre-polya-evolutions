module

public import LaguerreGeneral.Internal.WeightedElementaryPairCalculus
public import LaguerreGeneral.Internal.PolynomialChainRule
import Mathlib.Tactic

public section

open scoped BigOperators
open MvPolynomial

namespace LaguerreGeneral.Internal

lemma eval₂_rootPolynomialLift (n : ℕ) (r : MvPolynomial (Fin n) ℝ)
    (x w : Fin (n + 1) → ℝ) :
    MvPolynomial.eval₂ (MvPolynomial.eval w) x (rootPolynomialLift n r) =
      MvPolynomial.eval (fun k : Fin n => MvPolynomial.eval₂ (MvPolynomial.eval w) x
        (weightedElementaryPolynomial n (k.val + 1))) r := by
  induction r using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.algHom_C, MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_eq, MvPolynomial.eval₂_C, MvPolynomial.eval_C]
  | add p q hp hq => simp only [map_add, MvPolynomial.eval₂_add, hp, hq]
  | mul_X p k hp =>
    rw [map_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval_mul, hp]
    congr 1
    simp only [rootPolynomialLift, MvPolynomial.aeval_X, MvPolynomial.eval_X]

lemma specialize_rootPolynomialLift_substitution (n : ℕ) (r : MvPolynomial (Fin n) ℝ)
    (x : Fin (n + 1) → ℝ) :
    MvPolynomial.eval (fun i => MvPolynomial.C (x i)) (rootPolynomialLift n r) =
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp (RingHom.id ℝ))
        (fun k : Fin n => specializedWeightedElementary n (k.val + 1) x) r := by
  apply MvPolynomial.funext
  intro w
  rw [eval_specialize_upper, eval_eval₂_substitution, eval₂_rootPolynomialLift]
  simp only [eval_specializedWeightedElementary]

lemma eval_elementarySubstitution (n : ℕ) (r : MvPolynomial (Fin n) ℝ) (y : Fin n → ℝ) :
    MvPolynomial.eval y (elementarySubstitution n r) =
      MvPolynomial.eval (fun k : Fin n => MvPolynomial.eval y
        (MvPolynomial.esymm (Fin n) ℝ (k.val + 1))) r := by
  induction r using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp =>
    rw [map_mul, MvPolynomial.eval_mul, MvPolynomial.eval_mul, hp]
    congr 1
    simp only [elementarySubstitution, MvPolynomial.aeval_X, MvPolynomial.eval_X]

lemma weightedElementary_residue_coordinates (n : ℕ) (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (y : Fin n → ℝ) (k : Fin n) :
    MvPolynomial.eval₂ (MvPolynomial.eval (residueWeightExpr n x y)) x
        (weightedElementaryPolynomial n (k.val + 1)) =
      MvPolynomial.eval y (MvPolynomial.esymm (Fin n) ℝ (k.val + 1)) := by
  rw [eval₂_weightedElementaryPolynomial, elementary_eq_residue_sum n x hx y
    (k.val + 1) (Nat.succ_le_of_lt k.isLt)]

lemma map_rootPolynomialLift_substitution (n : ℕ) (r : MvPolynomial (Fin n) ℝ)
    (w : Fin (n + 1) → ℝ) :
    MvPolynomial.map (MvPolynomial.eval w) (rootPolynomialLift n r) =
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp (RingHom.id ℝ))
        (fun k : Fin n => MvPolynomial.map (MvPolynomial.eval w)
          (weightedElementaryPolynomial n (k.val + 1))) r := by
  apply MvPolynomial.funext
  intro x
  rw [← MvPolynomial.eval₂_eq_eval_map, eval₂_rootPolynomialLift, eval_eval₂_substitution]
  simp only [MvPolynomial.eval₂_eq_eval_map]

lemma elementarySubstitution_eq_substitution (n : ℕ) (r : MvPolynomial (Fin n) ℝ) :
    elementarySubstitution n r = MvPolynomial.eval₂Hom (MvPolynomial.C.comp (RingHom.id ℝ))
      (fun k : Fin n => MvPolynomial.esymm (Fin n) ℝ (k.val + 1)) r := by
  apply MvPolynomial.funext
  intro y
  rw [eval_elementarySubstitution, eval_eval₂_substitution]

end LaguerreGeneral.Internal
