module

public import OrbitalBeta.Foundations.DunklComplexSpectralKernel
public import OrbitalBeta.Foundations.DunklPairingSymmetry

/-! Actual permutation covariance and complex self-duality of the constructed
complex-spectrum coefficients and their entire kernel. The coupling is real
and nonnegative throughout. Permutation orientation agrees with the existing
real-spectrum kernel: variable e corresponds to spectral e.symm. -/
@[expose] public section
noncomputable section
open MvPolynomial
open scoped Topology
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- Variable renaming transports the actual complex-spectral coefficient
by the inverse permutation of its spectral parameter. -/
theorem dunklComplexSpectralTaylor_rename (κ : ℝ) (hκ : 0 ≤ κ)
    (e : Equiv.Perm σ) (a : σ → ℂ) (n : ℕ) :
    rename e (dunklComplexSpectralTaylor κ hκ a n) =
      dunklComplexSpectralTaylor κ hκ (a ∘ e.symm) n := by
  apply (existsUnique_dunklComplexSpectralTaylor κ hκ (a ∘ e.symm) n).unique
  · refine ⟨(dunklComplexSpectralTaylor_isHomogeneous κ hκ a n).rename_isHomogeneous, ?_⟩
    intro p hp
    calc
      _ = dunklPairing (κ : ℂ) (rename e.symm p) (dunklComplexSpectralTaylor κ hκ a n) := by
        have h := dunklPairing_rename (κ : ℂ) e (rename e.symm p)
          (dunklComplexSpectralTaylor κ hκ a n)
        rw [rename_rename, e.self_comp_symm, rename_id_apply] at h
        exact h
      _ = eval a (rename e.symm p) :=
        dunklPairing_dunklComplexSpectralTaylor κ hκ a n _ hp.rename_isHomogeneous
      _ = _ := eval_rename e.symm a p
  · exact ⟨dunklComplexSpectralTaylor_isHomogeneous κ hκ (a ∘ e.symm) n,
      dunklPairing_dunklComplexSpectralTaylor κ hκ (a ∘ e.symm) n⟩

/-- The actual finite coefficient evaluation is symmetric in its two
COMPLEX arguments. The contravariant pairing is bilinear, not Hermitian. -/
theorem dunklComplexSpectralTaylor_eval_swap (κ : ℝ) (hκ : 0 ≤ κ)
    (a b : σ → ℂ) (n : ℕ) :
    eval b (dunklComplexSpectralTaylor κ hκ a n) =
      eval a (dunklComplexSpectralTaylor κ hκ b n) := by
  calc
    _ = dunklPairing (κ : ℂ) (dunklComplexSpectralTaylor κ hκ a n)
        (dunklComplexSpectralTaylor κ hκ b n) :=
      (dunklPairing_dunklComplexSpectralTaylor κ hκ b n _
        (dunklComplexSpectralTaylor_isHomogeneous κ hκ a n)).symm
    _ = dunklPairing (κ : ℂ) (dunklComplexSpectralTaylor κ hκ b n)
        (dunklComplexSpectralTaylor κ hκ a n) := dunklPairing_symm (κ : ℂ) _ _
    _ = _ := dunklPairing_dunklComplexSpectralTaylor κ hκ a n _
      (dunklComplexSpectralTaylor_isHomogeneous κ hκ b n)

/-- Actual variable/inverse-spectral permutation covariance for the entire
kernel. Both spectral and evaluation coordinates are arbitrary complex values. -/
theorem dunklComplexSpectralKernel_permutation (κ : ℝ) (hκ : 0 ≤ κ)
    (e : Equiv.Perm σ) (a z : σ → ℂ) :
    dunklComplexSpectralKernel κ hκ (a ∘ e.symm) z =
      dunklComplexSpectralKernel κ hκ a (z ∘ e) := by
  have hs := hasSum_eval_dunklComplexSpectralTaylor κ hκ (a ∘ e.symm) z
  have ht := hasSum_eval_dunklComplexSpectralTaylor κ hκ a (z ∘ e)
  have hterms : (fun n => eval z (dunklComplexSpectralTaylor κ hκ (a ∘ e.symm) n)) =
      fun n => eval (z ∘ e) (dunklComplexSpectralTaylor κ hκ a n) := by
    funext n
    rw [← dunklComplexSpectralTaylor_rename κ hκ e a n, eval_rename]
  rw [hterms] at hs
  exact hs.unique ht

/-- Simultaneous inverse permutations preserve the actual complex kernel. -/
theorem dunklComplexSpectralKernel_permutation_both (κ : ℝ) (hκ : 0 ≤ κ)
    (e : Equiv.Perm σ) (a z : σ → ℂ) :
    dunklComplexSpectralKernel κ hκ (a ∘ e.symm) (z ∘ e.symm) =
      dunklComplexSpectralKernel κ hκ a z := by
  rw [dunklComplexSpectralKernel_permutation]
  congr 1
  funext i
  simp

/-- The actual entire kernel is self-dual on the FULL complex spectral and
argument spaces. This follows from its actual convergent coefficient sums. -/
theorem dunklComplexSpectralKernel_eval_swap (κ : ℝ) (hκ : 0 ≤ κ) (a b : σ → ℂ) :
    dunklComplexSpectralKernel κ hκ a b = dunklComplexSpectralKernel κ hκ b a := by
  have hs := hasSum_eval_dunklComplexSpectralTaylor κ hκ a b
  have ht := hasSum_eval_dunklComplexSpectralTaylor κ hκ b a
  have hterms : (fun n => eval b (dunklComplexSpectralTaylor κ hκ a n)) =
      fun n => eval a (dunklComplexSpectralTaylor κ hκ b n) :=
    funext fun n => dunklComplexSpectralTaylor_eval_swap κ hκ a b n
  rw [hterms] at hs
  exact hs.unique ht

end OrbitalBeta.Foundations
