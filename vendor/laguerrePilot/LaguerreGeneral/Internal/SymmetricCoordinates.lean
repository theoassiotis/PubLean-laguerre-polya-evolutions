module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section

open scoped BigOperators
open MvPolynomial

namespace LaguerreGeneral.Internal

lemma esymm_isHomogeneous (σ R : Type*) [Fintype σ] [CommSemiring R] (k : ℕ) :
    (MvPolynomial.esymm σ R k).IsHomogeneous k := by
  classical
  unfold MvPolynomial.esymm
  apply MvPolynomial.IsHomogeneous.sum
  intro s hs
  have hcard := (Finset.mem_powersetCard.mp hs).2
  simpa only [Finset.sum_const, smul_eq_mul, mul_one, hcard] using
    MvPolynomial.IsHomogeneous.prod s (fun i : σ => MvPolynomial.X (R := R) i)
      (fun _ => 1) (fun i _ => MvPolynomial.isHomogeneous_X R i)

/-- Substitution of the elementary symmetric generators, with weight i+1. -/
noncomputable def elementarySubstitution (n : ℕ) :
    MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) ℝ (i.val + 1))

lemma elementarySubstitution_injective (n : ℕ) : Function.Injective (elementarySubstitution n) := by
  intro p q h
  apply MvPolynomial.esymmAlgHom_fin_injective ℝ (n := n) (m := n) le_rfl
  apply Subtype.ext
  simpa only [MvPolynomial.esymmAlgHom_apply, elementarySubstitution] using h

lemma elementarySubstitution_monomial_isHomogeneous (n : ℕ) (d : Fin n →₀ ℕ) (c : ℝ) :
    (elementarySubstitution n (MvPolynomial.monomial d c)).IsHomogeneous
      (Finsupp.weight (fun i : Fin n => i.val + 1) d) := by
  rw [elementarySubstitution, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  apply MvPolynomial.IsHomogeneous.C_mul
  change (∏ i ∈ d.support, MvPolynomial.esymm (Fin n) ℝ (i.val + 1) ^ d i).IsHomogeneous _
  have h := MvPolynomial.IsHomogeneous.prod d.support
    (fun i : Fin n => MvPolynomial.esymm (Fin n) ℝ (i.val + 1) ^ d i)
    (fun i => (i.val + 1) * d i)
    (fun i _ => (esymm_isHomogeneous (Fin n) ℝ (i.val + 1)).pow (d i))
  simpa only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, mul_comm] using h

/-- Elementary substitution respects the weighted homogeneous decomposition. -/
lemma homogeneousComponent_elementarySubstitution (n k : ℕ) (r : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.homogeneousComponent k (elementarySubstitution n r) =
      elementarySubstitution n
        (MvPolynomial.weightedHomogeneousComponent (fun i : Fin n => i.val + 1) k r) := by
  rw [MvPolynomial.weightedHomogeneousComponent_apply, map_sum, Finset.sum_filter]
  conv_lhs => rw [r.as_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [MvPolynomial.homogeneousComponent_of_mem
    (elementarySubstitution_monomial_isHomogeneous n d (r.coeff d))]
  by_cases h : Finsupp.weight (fun i : Fin n => i.val + 1) d = k
  · simp only [h, ite_true]
  · simp only [h, Ne.symm h, ite_false]

/-- No weighted degree is lost by expressing a symmetric polynomial in the
algebraically independent elementary generators. -/
lemma weightedTotalDegree_le_elementarySubstitution (n : ℕ) (r : MvPolynomial (Fin n) ℝ) :
    r.weightedTotalDegree (fun i : Fin n => i.val + 1) ≤
      (elementarySubstitution n r).totalDegree := by
  unfold MvPolynomial.weightedTotalDegree
  apply Finset.sup_le
  intro d hd
  by_contra h
  have hlt : (elementarySubstitution n r).totalDegree <
      Finsupp.weight (fun i : Fin n => i.val + 1) d := lt_of_not_ge h
  have hzero := MvPolynomial.homogeneousComponent_eq_zero _ _ hlt
  rw [homogeneousComponent_elementarySubstitution] at hzero
  have hz : MvPolynomial.weightedHomogeneousComponent (fun i : Fin n => i.val + 1)
      (Finsupp.weight (fun i : Fin n => i.val + 1) d) r = 0 := by
    apply elementarySubstitution_injective n
    simpa only [map_zero] using hzero
  have hc := congrArg (fun p : MvPolynomial (Fin n) ℝ => p.coeff d) hz
  simp only [MvPolynomial.coeff_weightedHomogeneousComponent, ite_true,
    AddMonoidAlgebra.coeff_zero] at hc
  exact (MvPolynomial.mem_support_iff.mp hd) hc



lemma exists_elementary_coordinates (n : ℕ) (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) :
    ∃ r : MvPolynomial (Fin n) ℝ, elementarySubstitution n r = p ∧
      r.weightedTotalDegree (fun i : Fin n => i.val + 1) ≤ p.totalDegree := by
  obtain ⟨r, hr⟩ := (MvPolynomial.esymmAlgHom_fin_bijective ℝ n).2 ⟨p, hp⟩
  have heq : elementarySubstitution n r = p := by
    have h := congrArg Subtype.val hr
    simpa only [MvPolynomial.esymmAlgHom_apply, elementarySubstitution] using h
  exact ⟨r, heq, heq ▸ weightedTotalDegree_le_elementarySubstitution n r⟩

end LaguerreGeneral.Internal
