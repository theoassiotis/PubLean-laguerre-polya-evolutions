module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Basic.Real.Basic

/-! Positive-index intertwining induction from actual commutator identities.
No zero-index intertwining is assumed or concluded; the two modules may have
different ranks. No actual link provider is asserted by this abstract lemma. -/
@[expose] public section
noncomputable section
namespace OrbitalBeta.Foundations
variable {M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]

/-- A positive commutator coefficient can be cancelled over the real scalar
field, propagating intertwining from k to k+1. -/
theorem intertwining_succ_of_powerSum_commutators
    (Φ : N →ₗ[ℝ] M) (A : ℕ → Module.End ℝ M) (B : ℕ → Module.End ℝ N)
    (L : Module.End ℝ M) (R : Module.End ℝ N) (k : ℕ) (hk : 0 < k)
    (hA : (A k).comp L-L.comp (A k) = (k : ℝ) • A (k+1))
    (hB : (B k).comp R-R.comp (B k) = (k : ℝ) • B (k+1))
    (hinter : (A k).comp Φ = Φ.comp (B k))
    (hLR : L.comp Φ = Φ.comp R) :
    (A (k+1)).comp Φ = Φ.comp (B (k+1)) := by
  apply LinearMap.ext
  intro q
  change A (k+1) (Φ q) = Φ (B (k+1) q)
  have hAk : A k (L (Φ q))-L (A k (Φ q)) = (k : ℝ) • A (k+1) (Φ q) :=
    congrArg (fun F : Module.End ℝ M => F (Φ q)) hA
  have hBk : B k (R q)-R (B k q) = (k : ℝ) • B (k+1) q :=
    congrArg (fun F : Module.End ℝ N => F q) hB
  have hI (x : N) : A k (Φ x) = Φ (B k x) :=
    congrArg (fun F : N →ₗ[ℝ] M => F x) hinter
  have hL (x : N) : L (Φ x) = Φ (R x) :=
    congrArg (fun F : N →ₗ[ℝ] M => F x) hLR
  have hs : (k : ℝ) • A (k+1) (Φ q) = (k : ℝ) • Φ (B (k+1) q) := by
    calc
      _ = A k (L (Φ q))-L (A k (Φ q)) := hAk.symm
      _ = Φ (B k (R q)-R (B k q)) := by rw [hL,hI,hI,hL,map_sub]
      _ = Φ ((k : ℝ) • B (k+1) q) := congrArg Φ hBk
      _ = _ := Φ.map_smul _ _
  have hkR : (k : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hk)
  have hcancel := congrArg (fun x : M => (k : ℝ)⁻¹ • x) hs
  simpa only [smul_smul, inv_mul_cancel₀ hkR, one_smul] using hcancel

/-- Intertwining of A1 and L implies intertwining of ALL positive A_k under
the displayed commutator recursions. The k0 relation is deliberately absent. -/
theorem intertwining_all_positive_of_powerSum_commutators
    (Φ : N →ₗ[ℝ] M) (A : ℕ → Module.End ℝ M) (B : ℕ → Module.End ℝ N)
    (L : Module.End ℝ M) (R : Module.End ℝ N)
    (hA : ∀ k : ℕ, 0 < k → (A k).comp L-L.comp (A k) = (k : ℝ) • A (k+1))
    (hB : ∀ k : ℕ, 0 < k → (B k).comp R-R.comp (B k) = (k : ℝ) • B (k+1))
    (h1 : (A 1).comp Φ = Φ.comp (B 1))
    (hLR : L.comp Φ = Φ.comp R) :
    ∀ k : ℕ, 0 < k → (A k).comp Φ = Φ.comp (B k) := by
  have hs : ∀ n : ℕ, (A (n+1)).comp Φ = Φ.comp (B (n+1)) := by
    intro n
    induction n with
    | zero => exact h1
    | succ n ih =>
      exact intertwining_succ_of_powerSum_commutators Φ A B L R (n+1) (Nat.succ_pos n)
        (hA (n+1) (Nat.succ_pos n)) (hB (n+1) (Nat.succ_pos n)) ih hLR
  intro k hk
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [hn]
  exact hs n

end OrbitalBeta.Foundations
