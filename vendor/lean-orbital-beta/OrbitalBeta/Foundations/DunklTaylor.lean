module

public import OrbitalBeta.Foundations.DunklPairing
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Actual uniquely constructed finite-degree Dunkl Taylor polynomials.
The coefficients represent evaluation under the checked nondegenerate
pairing. No convergence or analytic Bessel existence is asserted here. -/
@[expose] public section
noncomputable section
open MvPolynomial
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem existsUnique_dunklPairing_representer (κ : ℝ) (hκ : 0 ≤ κ) (n : ℕ)
    (L : Module.Dual ℝ (restrictTotalDegree σ ℝ n)) :
    ∃! q : restrictTotalDegree σ ℝ n,
      ∀ p : restrictTotalDegree σ ℝ n, dunklPairing κ p.val q.val = L p := by
  let B := dunklPairingOnDegree (σ := σ) κ n
  have hB := dunklPairingOnDegree_nondegenerate (σ := σ) κ hκ n
  have hinj : Function.Injective B.flip := by
    apply (injective_iff_map_eq_zero B.flip).mpr
    intro q hq
    apply hB.2
    intro p
    exact congrArg (fun f : Module.Dual ℝ (restrictTotalDegree σ ℝ n) => f p)
      hq
  have hsurj : Function.Surjective B.flip :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Subspace.dual_finrank_eq])).mp hinj
  obtain ⟨q, hq⟩ := hsurj L
  refine ⟨q, fun p => ?_, fun r hr => ?_⟩
  · exact congrArg (fun f : Module.Dual ℝ (restrictTotalDegree σ ℝ n) => f p) hq
  · apply hinj
    apply LinearMap.ext
    intro p
    exact (hr p).trans
      (congrArg (fun f : Module.Dual ℝ (restrictTotalDegree σ ℝ n) => f p) hq).symm

theorem existsUnique_dunklTaylorPolynomial (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) (n : ℕ) :
    ∃! q : MvPolynomial σ ℝ, q.totalDegree ≤ n ∧
      ∀ p : MvPolynomial σ ℝ, p.totalDegree ≤ n → dunklPairing κ p q = eval a p := by
  let L : Module.Dual ℝ (restrictTotalDegree σ ℝ n) :=
    (aeval a).toLinearMap.comp (restrictTotalDegree σ ℝ n).subtype
  obtain ⟨q, hq, hu⟩ := existsUnique_dunklPairing_representer κ hκ n L
  refine ⟨q.val, ⟨(mem_restrictTotalDegree σ n q.val).mp q.property, ?_⟩, ?_⟩
  · intro p hp
    exact hq ⟨p, (mem_restrictTotalDegree σ n p).mpr hp⟩
  · intro r hr
    have heq := hu ⟨r, (mem_restrictTotalDegree σ n r).mpr hr.1⟩
      (fun p => hr.2 p.val ((mem_restrictTotalDegree σ n p.val).mp p.property))
    exact congrArg Subtype.val heq

def dunklTaylorPolynomial (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℝ) (n : ℕ) :
    MvPolynomial σ ℝ := (existsUnique_dunklTaylorPolynomial κ hκ a n).choose

theorem dunklTaylorPolynomial_totalDegree_le (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) (n : ℕ) : (dunklTaylorPolynomial κ hκ a n).totalDegree ≤ n :=
  (existsUnique_dunklTaylorPolynomial κ hκ a n).choose_spec.1.1

theorem dunklPairing_dunklTaylorPolynomial (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) (n : ℕ) (p : MvPolynomial σ ℝ) (hp : p.totalDegree ≤ n) :
    dunklPairing κ p (dunklTaylorPolynomial κ hκ a n) = eval a p :=
  (existsUnique_dunklTaylorPolynomial κ hκ a n).choose_spec.1.2 p hp

@[simp] theorem dunklTaylorPolynomial_coeff_zero (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) (n : ℕ) : (dunklTaylorPolynomial κ hκ a n).coeff 0 = 1 := by
  simpa only [dunklPairing_one_left, map_one] using
    dunklPairing_dunklTaylorPolynomial κ hκ a n 1 (by simp)

@[simp] theorem dunklTaylorPolynomial_zero (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) : dunklTaylorPolynomial κ hκ a 0 = 1 := by
  have hd := dunklTaylorPolynomial_totalDegree_le κ hκ a 0
  have heq := totalDegree_eq_zero_iff_eq_C.mp (by omega :
    (dunklTaylorPolynomial κ hκ a 0).totalDegree = 0)
  simpa only [dunklTaylorPolynomial_coeff_zero, C_1] using heq

/-- The exact truncated joint-eigenfunction recurrence. Both sides are
actual finite polynomials and every representing coefficient is constructed. -/
theorem dunklPolynomial_dunklTaylorPolynomial (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) (n : ℕ) (i : σ) :
    dunklPolynomial κ i (dunklTaylorPolynomial κ hκ a (n+1)) =
      a i • dunklTaylorPolynomial κ hκ a n := by
  let q := dunklTaylorPolynomial κ hκ a (n+1)
  let r := dunklTaylorPolynomial κ hκ a n
  have hq := dunklTaylorPolynomial_totalDegree_le κ hκ a (n+1)
  have hr := dunklTaylorPolynomial_totalDegree_le κ hκ a n
  have hd : (dunklPolynomial κ i q).totalDegree ≤ n := by
    by_cases hz : dunklPolynomial κ i q = 0
    · simp [hz]
    · have hlt := totalDegree_dunklPolynomial_lt_of_ne_zero κ i q hz
      change q.totalDegree ≤ n+1 at hq
      omega
  apply sub_eq_zero.mp
  apply dunklPairing_right_nondegenerate_of_totalDegree_le κ hκ
  intro p hp
  have hdiff : (dunklPolynomial κ i q - a i • r).totalDegree ≤ n :=
    (totalDegree_sub _ _).trans (max_le hd ((totalDegree_smul_le _ _).trans hr))
  have hpn : p.totalDegree ≤ n := hp.trans hdiff
  have hxp : (X i*p).totalDegree ≤ n+1 := by
    have hm := totalDegree_mul (X i : MvPolynomial σ ℝ) p
    rw [totalDegree_X] at hm
    omega
  change (dunklPairingLinear κ p) (dunklPolynomial κ i q-a i • r) = 0
  rw [map_sub]
  change dunklPairing κ p (dunklPolynomial κ i q)-dunklPairing κ p (a i • r) = 0
  rw [← dunklPairing_X_mul_left, dunklPairing_smul_right,
    dunklPairing_dunklTaylorPolynomial κ hκ a (n+1) (X i*p) hxp,
    dunklPairing_dunklTaylorPolynomial κ hκ a n p hpn,
    map_mul, eval_X, sub_self]

end OrbitalBeta.Foundations
