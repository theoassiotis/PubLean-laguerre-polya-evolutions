module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-! Every symmetric polynomial over a characteristic-zero field is a
polynomial in the positive power sums. Power zero is deliberately excluded:
it is the rank-dependent constant, and does not commute with zero extension. -/
@[expose] public section
noncomputable section
open MvPolynomial
open scoped BigOperators
namespace OrbitalBeta.Foundations
variable {σ R : Type*} [Fintype σ] [Field R] [CharZero R]

theorem esymm_mem_adjoin_positive_psum (k : ℕ) :
    esymm σ R k ∈ Algebra.adjoin R (Set.range (fun n : ℕ => psum σ R (n+1))) := by
  classical
  let S := Algebra.adjoin R (Set.range (fun n : ℕ => psum σ R (n+1)))
  change esymm σ R k ∈ S
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k = 0
    · subst k; simpa only [esymm_zero] using S.one_mem
    have hsum : (∑ a ∈ Finset.antidiagonal k with a.1 < k,
        (-1 : MvPolynomial σ R)^a.1 * esymm σ R a.1 * psum σ R a.2) ∈ S := by
      apply S.sum_mem
      intro a ha
      obtain ⟨ha, hak⟩ := Finset.mem_filter.mp ha
      have hpos : 0 < a.2 := by
        have hab := Finset.mem_antidiagonal.mp ha
        omega
      have hpow : psum σ R a.2 ∈ S := by
        apply Algebra.subset_adjoin
        exact ⟨a.2-1, by dsimp only; rw [Nat.sub_add_cancel (Nat.one_le_of_lt hpos)]⟩
      exact S.mul_mem (S.mul_mem (S.pow_mem (S.neg_mem S.one_mem) _) (ih a.1 hak)) hpow
    have hm : (k : R) • esymm σ R k ∈ S := by
      have h := S.mul_mem (S.pow_mem (S.neg_mem S.one_mem) (k+1)) hsum
      rw [← mul_esymm_eq_sum σ R k] at h
      simpa only [MvPolynomial.smul_eq_C_mul, map_natCast] using h
    have h := S.smul_mem hm ((k : R)⁻¹)
    have hkR : (k : R) ≠ 0 := Nat.cast_ne_zero.mpr hk
    simpa only [smul_smul, inv_mul_cancel₀ hkR, one_smul] using h

theorem isSymmetric_mem_adjoin_positive_psum (p : MvPolynomial σ R)
    (hp : p.IsSymmetric) :
    p ∈ Algebra.adjoin R (Set.range (fun n : ℕ => psum σ R (n+1))) := by
  classical
  let S := Algebra.adjoin R (Set.range (fun n : ℕ => psum σ R (n+1)))
  obtain ⟨q, hq⟩ := esymmAlgHom_surjective (σ := σ) (R := R) (le_refl (Fintype.card σ)) ⟨p,hp⟩
  have he : (esymmAlgHom σ R (Fintype.card σ) q).val = p := congrArg Subtype.val hq
  rw [esymmAlgHom_apply] at he
  rw [← he]
  clear hq he hp p
  induction q using MvPolynomial.induction_on with
  | C c => simpa only [aeval_C] using S.algebraMap_mem c
  | add q r hq hr => simpa only [map_add] using S.add_mem hq hr
  | mul_X q i hq =>
    simpa only [map_mul, aeval_X] using
      S.mul_mem hq (esymm_mem_adjoin_positive_psum (σ := σ) (R := R) (i.val+1))

theorem adjoin_positive_psum_eq_symmetricSubalgebra :
    Algebra.adjoin R (Set.range (fun n : ℕ => psum σ R (n+1))) =
      symmetricSubalgebra σ R := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro p ⟨n,rfl⟩
    exact psum_isSymmetric σ R (n+1)
  · intro p hp
    exact isSymmetric_mem_adjoin_positive_psum p hp

theorem exists_polynomial_positive_psum (p : MvPolynomial σ R) (hp : p.IsSymmetric) :
    ∃ q : MvPolynomial ℕ R, aeval (fun n : ℕ => psum σ R (n+1)) q = p := by
  have h := isSymmetric_mem_adjoin_positive_psum p hp
  rw [Algebra.adjoin_range_eq_range_aeval] at h
  exact h

end OrbitalBeta.Foundations
