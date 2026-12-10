module

public import OrbitalBeta.Foundations.DunklComplexPairing
public import OrbitalBeta.Foundations.DunklPairingSymmetry
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Existence and uniqueness of complex homogeneous symmetric coefficients
from their SAME complex symmetric-test pairings, at real nonnegative
coupling. Spectral parameters may be complex in this finite formal result;
no analytic growth or entire-kernel construction is asserted. -/
@[expose] public section
noncomputable section
open MvPolynomial
open scoped BigOperators
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

lemma symmetricComplexPolynomialAverage_card_ne_zero :
    (Fintype.card (Equiv.Perm σ) : ℂ) ≠ 0 := by
  exact_mod_cast Fintype.card_ne_zero

def symmetricComplexPolynomialAverage (p : MvPolynomial σ ℂ) : MvPolynomial σ ℂ :=
  (Fintype.card (Equiv.Perm σ) : ℂ)⁻¹ • ∑ e : Equiv.Perm σ, rename e p

theorem symmetricComplexPolynomialAverage_isSymmetric (p : MvPolynomial σ ℂ) :
    (symmetricComplexPolynomialAverage p).IsSymmetric := by
  intro r
  simp only [symmetricComplexPolynomialAverage, map_smul, map_sum, rename_rename]
  congr 1
  simpa only [Equiv.coe_mulLeft, Equiv.Perm.coe_mul] using
    Equiv.sum_comp (Equiv.mulLeft r) (fun e : Equiv.Perm σ => rename e p)

theorem symmetricComplexPolynomialAverage_isHomogeneous (p : MvPolynomial σ ℂ)
    (n : ℕ) (hp : p.IsHomogeneous n) :
    (symmetricComplexPolynomialAverage p).IsHomogeneous n := by
  have hs : (∑ e : Equiv.Perm σ, rename e p).IsHomogeneous n := by
    apply IsHomogeneous.sum
    intro e _
    exact hp.rename_isHomogeneous
  simpa only [symmetricComplexPolynomialAverage, MvPolynomial.smul_eq_C_mul] using
    hs.C_mul (Fintype.card (Equiv.Perm σ) : ℂ)⁻¹

theorem dunklPairing_symmetricComplexPolynomialAverage_left (κ : ℝ)
    (p f : MvPolynomial σ ℂ) (hf : f.IsSymmetric) :
    dunklPairing (κ : ℂ) (symmetricComplexPolynomialAverage p) f =
      dunklPairing (κ : ℂ) p f := by
  have he (e : Equiv.Perm σ) :
      dunklPairing (κ : ℂ) (rename e p) f = dunklPairing (κ : ℂ) p f := by
    simpa only [hf e] using dunklPairing_rename (κ : ℂ) e p f
  rw [symmetricComplexPolynomialAverage, dunklPairing_smul_left, dunklPairing_sum_left]
  simp_rw [he]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ symmetricComplexPolynomialAverage_card_ne_zero, one_mul]

theorem dunklPairing_symmetricComplexPolynomialAverage_right (κ : ℝ)
    (p q : MvPolynomial σ ℂ) (hp : p.IsSymmetric) :
    dunklPairing (κ : ℂ) p (symmetricComplexPolynomialAverage q) =
      dunklPairing (κ : ℂ) p q := by
  calc
    _ = dunklPairing (κ : ℂ) (symmetricComplexPolynomialAverage q) p := dunklPairing_symm _ _ _
    _ = dunklPairing (κ : ℂ) q p :=
      dunklPairing_symmetricComplexPolynomialAverage_left κ q p hp
    _ = _ := dunklPairing_symm _ _ _

/-- Every complex linear functional on the actual finite homogeneous
space has a unique representer under the actual complex pairing. -/
theorem existsUnique_dunklPairing_complex_homogeneous_representer
    (κ : ℝ) (hκ : 0 ≤ κ) (n : ℕ)
    (L : Module.Dual ℂ (homogeneousSubmodule σ ℂ n)) :
    ∃! q : homogeneousSubmodule σ ℂ n,
      ∀ p : homogeneousSubmodule σ ℂ n, dunklPairing (κ : ℂ) p.val q.val = L p := by
  let : Module.Finite ℂ (homogeneousSubmodule σ ℂ n) :=
    Module.Finite.of_fg (homogeneousSubmodule_fg σ ℂ n)
  let B := dunklPairingOnHomogeneous (σ := σ) (κ : ℂ) n
  have hB := dunklPairingOnHomogeneous_complex_nondegenerate (σ := σ) κ hκ n
  have hinj : Function.Injective B.flip := by
    apply (injective_iff_map_eq_zero B.flip).mpr
    intro q hq
    apply hB.2
    intro p
    exact congrArg (fun f : Module.Dual ℂ (homogeneousSubmodule σ ℂ n) => f p) hq
  have hsurj : Function.Surjective B.flip :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Subspace.dual_finrank_eq])).mp hinj
  obtain ⟨q, hq⟩ := hsurj L
  refine ⟨q, fun p => ?_, fun r hr => ?_⟩
  · exact congrArg (fun f : Module.Dual ℂ (homogeneousSubmodule σ ℂ n) => f p) hq
  · apply hinj
    apply LinearMap.ext
    intro p
    exact (hr p).trans
      (congrArg (fun f : Module.Dual ℂ (homogeneousSubmodule σ ℂ n) => f p) hq).symm

theorem exists_complex_homogeneous_evaluation_representer
    (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℂ) (n : ℕ) :
    ∃ q : MvPolynomial σ ℂ, q.IsHomogeneous n ∧
      ∀ p : MvPolynomial σ ℂ, p.IsHomogeneous n →
        dunklPairing (κ : ℂ) p q = eval a p := by
  let L : Module.Dual ℂ (homogeneousSubmodule σ ℂ n) :=
    (aeval a).toLinearMap.comp (homogeneousSubmodule σ ℂ n).subtype
  obtain ⟨q, hq, _⟩ := existsUnique_dunklPairing_complex_homogeneous_representer κ hκ n L
  exact ⟨q.val, q.property, fun p hp => hq ⟨p,hp⟩⟩

/-- Equality on the SAME homogeneous symmetric complex test space
determines homogeneous symmetric complex polynomials. -/
theorem eq_of_symmetric_complex_dunklPairing (κ : ℝ) (hκ : 0 ≤ κ) (n : ℕ)
    (f g : MvPolynomial σ ℂ) (hf : f.IsHomogeneous n) (hfs : f.IsSymmetric)
    (hg : g.IsHomogeneous n) (hgs : g.IsSymmetric)
    (hpair : ∀ p : MvPolynomial σ ℂ, p.IsHomogeneous n → p.IsSymmetric →
      dunklPairing (κ : ℂ) p f = dunklPairing (κ : ℂ) p g) : f = g := by
  have hz : (⟨f-g, hf.sub hg⟩ : homogeneousSubmodule σ ℂ n) = 0 := by
    apply (dunklPairingOnHomogeneous_complex_nondegenerate (σ := σ) κ hκ n).2
    intro p
    change dunklPairing (κ : ℂ) p.val (f-g) = 0
    rw [← dunklPairing_symmetricComplexPolynomialAverage_left κ p.val (f-g) (hfs.sub hgs),
      dunklPairing_sub_right]
    exact sub_eq_zero.mpr (hpair _
      (symmetricComplexPolynomialAverage_isHomogeneous p.val n p.property)
      (symmetricComplexPolynomialAverage_isSymmetric p.val))
  exact sub_eq_zero.mp (congrArg (fun q : homogeneousSubmodule σ ℂ n => q.val) hz)

/-- Finite formal existence and uniqueness with arbitrary complex
spectral parameters. The witness is an actual permutation average of a
proved perfect-pairing representer. No global kernel is chosen here. -/
theorem existsUnique_symmetricComplexDunklHomogeneousTaylor
    (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℂ) (n : ℕ) :
    ∃! f : MvPolynomial σ ℂ, f.IsHomogeneous n ∧ f.IsSymmetric ∧
      ∀ p : MvPolynomial σ ℂ, p.IsHomogeneous n → p.IsSymmetric →
        dunklPairing (κ : ℂ) p f = eval a p := by
  obtain ⟨q,hq,hqp⟩ := exists_complex_homogeneous_evaluation_representer κ hκ a n
  have hf := symmetricComplexPolynomialAverage_isHomogeneous q n hq
  have hfs := symmetricComplexPolynomialAverage_isSymmetric q
  have hfp : ∀ p : MvPolynomial σ ℂ, p.IsHomogeneous n → p.IsSymmetric →
      dunklPairing (κ : ℂ) p (symmetricComplexPolynomialAverage q) = eval a p := by
    intro p hp hps
    rw [dunklPairing_symmetricComplexPolynomialAverage_right κ p q hps]
    exact hqp p hp
  refine ⟨symmetricComplexPolynomialAverage q, ⟨hf,hfs,hfp⟩, ?_⟩
  intro f h
  apply eq_of_symmetric_complex_dunklPairing κ hκ n f _ h.1 h.2.1 hf hfs
  intro p hp hps
  exact (h.2.2 p hp hps).trans (hfp p hp hps).symm

end OrbitalBeta.Foundations
