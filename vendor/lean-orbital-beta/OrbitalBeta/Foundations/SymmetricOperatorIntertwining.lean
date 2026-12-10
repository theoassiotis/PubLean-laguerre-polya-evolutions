module

public import OrbitalBeta.Foundations.SymmetricPowerSumGeneration
public import Mathlib.Algebra.Module.LinearMap.End

/-! Intertwining of algebra actions is closed under generated subalgebras.
For the native symmetric polynomial algebra over a characteristic-zero field,
positive power-sum intertwining therefore implies ALL polynomial intertwining.
The actions are on the displayed modules, not on arbitrary raw functions. -/
@[expose] public section
noncomputable section
open MvPolynomial
namespace OrbitalBeta.Foundations

section General
variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The actual source-algebra elements whose two actions intertwine through Φ. -/
def operatorIntertwiningSubalgebra (Φ : N →ₗ[R] M)
    (A : S →ₐ[R] Module.End R M) (B : S →ₐ[R] Module.End R N) : Subalgebra R S where
  carrier := {p | (A p).comp Φ = Φ.comp (B p)}
  zero_mem' := by simp
  one_mem' := by
    apply LinearMap.ext
    intro x
    change A 1 (Φ x) = Φ (B 1 x)
    simp
  add_mem' {p q} hp hq := by
    apply LinearMap.ext
    intro x
    have hP : A p (Φ x) = Φ (B p x) := congrArg (fun F : N →ₗ[R] M => F x) hp
    have hQ : A q (Φ x) = Φ (B q x) := congrArg (fun F : N →ₗ[R] M => F x) hq
    change A (p+q) (Φ x) = Φ (B (p+q) x)
    simp only [map_add, LinearMap.add_apply]
    rw [hP,hQ]
  mul_mem' {p q} hp hq := by
    apply LinearMap.ext
    intro x
    have hQ : A q (Φ x) = Φ (B q x) := congrArg (fun F : N →ₗ[R] M => F x) hq
    have hP : A p (Φ (B q x)) = Φ (B p (B q x)) :=
      congrArg (fun F : N →ₗ[R] M => F (B q x)) hp
    change A (p*q) (Φ x) = Φ (B (p*q) x)
    rw [map_mul,map_mul]
    change A p (A q (Φ x)) = Φ (B p (B q x))
    exact (congrArg (A p) hQ).trans hP
  algebraMap_mem' c := by
    apply LinearMap.ext
    intro x
    change A (algebraMap R S c) (Φ x) = Φ (B (algebraMap R S c) x)
    rw [A.commutes c,B.commutes c]
    simp only [Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply]
    exact (Φ.map_smul c x).symm

@[simp] theorem mem_operatorIntertwiningSubalgebra (Φ : N →ₗ[R] M)
    (A : S →ₐ[R] Module.End R M) (B : S →ₐ[R] Module.End R N) (p : S) :
    p ∈ operatorIntertwiningSubalgebra Φ A B ↔ (A p).comp Φ = Φ.comp (B p) := Iff.rfl

/-- Intertwining on generators extends over their actual generated algebra. -/
theorem operatorIntertwining_of_adjoin_eq_top (Φ : N →ₗ[R] M)
    (A : S →ₐ[R] Module.End R M) (B : S →ₐ[R] Module.End R N)
    (G : Set S) (hG : Algebra.adjoin R G = ⊤)
    (hinter : ∀ p ∈ G, (A p).comp Φ = Φ.comp (B p)) :
    ∀ p : S, (A p).comp Φ = Φ.comp (B p) := by
  have hle : Algebra.adjoin R G ≤ operatorIntertwiningSubalgebra Φ A B :=
    Algebra.adjoin_le hinter
  intro p
  exact hle (by rw [hG]; trivial)

end General

section Symmetric
variable {σ R : Type*} [Fintype σ] [Field R] [CharZero R]

/-- The positive power sums generate the native symmetric algebra as an
algebra OVER ITSELF as carrier, not just as an ambient polynomial subset. -/
theorem adjoin_positive_psum_eq_top_in_symmetricSubalgebra :
    Algebra.adjoin R (Set.range (fun k : ℕ =>
      (⟨psum σ R (k+1),psum_isSymmetric σ R (k+1)⟩ : symmetricSubalgebra σ R))) = ⊤ := by
  let S := Algebra.adjoin R (Set.range (fun k : ℕ =>
    (⟨psum σ R (k+1),psum_isSymmetric σ R (k+1)⟩ : symmetricSubalgebra σ R)))
  change S = ⊤
  apply le_antisymm le_top
  intro p _
  have hgen : Set.range (fun k : ℕ => psum σ R (k+1)) ⊆
      S.map (symmetricSubalgebra σ R).val := by
    rintro q ⟨k,rfl⟩
    apply Subalgebra.mem_map.mpr
    refine ⟨⟨psum σ R (k+1),psum_isSymmetric σ R (k+1)⟩,?_,rfl⟩
    exact Algebra.subset_adjoin (Set.mem_range_self k)
  have hle : symmetricSubalgebra σ R ≤ S.map (symmetricSubalgebra σ R).val := by
    calc
      symmetricSubalgebra σ R = Algebra.adjoin R
        (Set.range (fun k : ℕ => psum σ R (k+1))) :=
          (adjoin_positive_psum_eq_symmetricSubalgebra (σ := σ) (R := R)).symm
      _ ≤ S.map (symmetricSubalgebra σ R).val := Algebra.adjoin_le hgen
  obtain ⟨q,hq,hqp⟩ := Subalgebra.mem_map.mp (hle p.property)
  have hqp' : q = p := Subtype.ext hqp
  exact hqp' ▸ hq

/-- ALL native symmetric polynomials intertwine once every POSITIVE power sum
does. No zero-power/rank-matching hypothesis is present. -/
theorem symmetricOperatorIntertwining_of_positive_powerSums
    {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (Φ : N →ₗ[R] M)
    (A : symmetricSubalgebra σ R →ₐ[R] Module.End R M)
    (B : symmetricSubalgebra σ R →ₐ[R] Module.End R N)
    (hpositive : ∀ k : ℕ,
      (A ⟨psum σ R (k+1),psum_isSymmetric σ R (k+1)⟩).comp Φ =
        Φ.comp (B ⟨psum σ R (k+1),psum_isSymmetric σ R (k+1)⟩)) :
    ∀ p : symmetricSubalgebra σ R, (A p).comp Φ = Φ.comp (B p) := by
  apply operatorIntertwining_of_adjoin_eq_top Φ A B _
    (adjoin_positive_psum_eq_top_in_symmetricSubalgebra (σ := σ) (R := R))
  rintro p ⟨k,rfl⟩
  exact hpositive k

end Symmetric
end OrbitalBeta.Foundations
