module

public import OrbitalBeta.Foundations.DunklComplexKernel
public import OrbitalBeta.Foundations.DunklGradedPairing
public import OrbitalBeta.Foundations.DunklDegree

/-! Nondegeneracy of the actual complex-bilinear polynomial Dunkl pairing
at REAL NONNEGATIVE coupling. The parameter is always an explicit real
number cast to complex; arbitrary complex coupling is not covered. -/
@[expose] public section
noncomputable section
open MvPolynomial
open scoped BigOperators
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- Complex tests up to the degree of q detect q at every real
nonnegative coupling, by strict degree lowering and the proved complex
common-kernel theorem. -/
theorem dunklPairing_complex_right_nondegenerate_of_totalDegree_le
    (κ : ℝ) (hκ : 0 ≤ κ) (q : MvPolynomial σ ℂ)
    (hpair : ∀ p : MvPolynomial σ ℂ, p.totalDegree ≤ q.totalDegree →
      dunklPairing (κ : ℂ) p q = 0) : q = 0 := by
  suffices h : ∀ n : ℕ, ∀ q : MvPolynomial σ ℂ, q.totalDegree = n →
      (∀ p : MvPolynomial σ ℂ, p.totalDegree ≤ q.totalDegree →
        dunklPairing (κ : ℂ) p q = 0) → q = 0 from h q.totalDegree q rfl hpair
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro q hdegree hp
    apply dunklPolynomial_complex_commonKernel_zero κ hκ q
    · intro i
      by_cases hz : dunklPolynomial (κ : ℂ) i q = 0
      · exact hz
      have hd := totalDegree_dunklPolynomial_lt_of_ne_zero (κ : ℂ) i q hz
      apply ih (dunklPolynomial (κ : ℂ) i q).totalDegree (by omega) _ rfl
      intro p hpd
      have htest : (X i*p).totalDegree ≤ q.totalDegree := by
        have hmul := totalDegree_mul (X i : MvPolynomial σ ℂ) p
        rw [totalDegree_X] at hmul
        omega
      exact (dunklPairing_X_mul_left (κ : ℂ) i p q).symm.trans (hp (X i*p) htest)
    · simpa only [dunklPairing_one_left] using hp 1 (by simp)

theorem dunklPairing_complex_right_nondegenerate (κ : ℝ) (hκ : 0 ≤ κ)
    (q : MvPolynomial σ ℂ) (hpair : ∀ p, dunklPairing (κ : ℂ) p q = 0) : q = 0 :=
  dunklPairing_complex_right_nondegenerate_of_totalDegree_le κ hκ q (fun p _ => hpair p)

/-- The existing actual degree-filtration pairing, now over complex
coefficients, is nondegenerate on both sides at real nonnegative coupling. -/
theorem dunklPairingOnDegree_complex_nondegenerate (κ : ℝ) (hκ : 0 ≤ κ) (n : ℕ) :
    (dunklPairingOnDegree (σ := σ) (κ : ℂ) n).Nondegenerate := by
  apply LinearMap.BilinForm.Nondegenerate.ofSeparatingRight
  intro q hq
  apply Subtype.ext
  change (q : MvPolynomial σ ℂ) = 0
  apply dunklPairing_complex_right_nondegenerate_of_totalDegree_le κ hκ
  intro p hp
  have hqdeg : (q : MvPolynomial σ ℂ).totalDegree ≤ n :=
    (mem_restrictTotalDegree σ n _).mp q.property
  exact hq ⟨p, (mem_restrictTotalDegree σ n p).mpr (hp.trans hqdeg)⟩

theorem dunklPairing_complex_left_nondegenerate (κ : ℝ) (hκ : 0 ≤ κ)
    (p : MvPolynomial σ ℂ) (hpair : ∀ q, dunklPairing (κ : ℂ) p q = 0) : p = 0 := by
  have hp : p ∈ MvPolynomial.restrictTotalDegree σ ℂ p.totalDegree :=
    (mem_restrictTotalDegree σ p.totalDegree p).mpr le_rfl
  have hz := (dunklPairingOnDegree_complex_nondegenerate (σ := σ) κ hκ p.totalDegree).1
    ⟨p,hp⟩ (fun q => hpair q.val)
  exact congrArg (fun q : MvPolynomial.restrictTotalDegree σ ℂ p.totalDegree => q.val) hz

theorem dunklPairingLinear_complex_nondegenerate (κ : ℝ) (hκ : 0 ≤ κ) :
    (dunklPairingLinear (σ := σ) (κ : ℂ)).Nondegenerate :=
  ⟨dunklPairing_complex_left_nondegenerate κ hκ, dunklPairing_complex_right_nondegenerate κ hκ⟩

/-- Exact homogeneous complex coefficient spaces have nondegenerate
actual pairings on both sides. Unequal-degree orthogonality supplies the
reduction to the already proved full complex pairing. -/
theorem dunklPairingOnHomogeneous_complex_nondegenerate (κ : ℝ) (hκ : 0 ≤ κ) (n : ℕ) :
    (dunklPairingOnHomogeneous (σ := σ) (κ : ℂ) n).Nondegenerate := by
  constructor
  · intro p hp
    change ∀ q : homogeneousSubmodule σ ℂ n, dunklPairing (κ : ℂ) p.val q.val = 0 at hp
    apply Subtype.ext
    change (p : MvPolynomial σ ℂ) = 0
    apply dunklPairing_complex_left_nondegenerate κ hκ
    intro q
    rw [← sum_homogeneousComponent q, dunklPairing_sum_right]
    apply Finset.sum_eq_zero
    intro m _
    by_cases hmn : m = n
    · subst m
      exact hp ⟨homogeneousComponent n q, homogeneousComponent_isHomogeneous n q⟩
    · exact dunklPairing_eq_zero_of_isHomogeneous_of_ne (R := ℂ) (σ := σ) (κ : ℂ) n m p.val
        (homogeneousComponent m q) p.property
        (homogeneousComponent_isHomogeneous m q) (Ne.symm hmn)
  · intro q hq
    change ∀ p : homogeneousSubmodule σ ℂ n, dunklPairing (κ : ℂ) p.val q.val = 0 at hq
    apply Subtype.ext
    change (q : MvPolynomial σ ℂ) = 0
    apply dunklPairing_complex_right_nondegenerate κ hκ
    intro p
    rw [← sum_homogeneousComponent p, dunklPairing_sum_left]
    apply Finset.sum_eq_zero
    intro m _
    by_cases hmn : m = n
    · subst m
      exact hq ⟨homogeneousComponent n p, homogeneousComponent_isHomogeneous n p⟩
    · exact dunklPairing_eq_zero_of_isHomogeneous_of_ne (R := ℂ) (σ := σ) (κ : ℂ) m n
        (homogeneousComponent m p) q.val
        (homogeneousComponent_isHomogeneous m p) q.property hmn

end OrbitalBeta.Foundations
