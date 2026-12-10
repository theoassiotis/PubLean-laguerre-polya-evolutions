module

public import OrbitalBeta.Foundations.DunklHomogeneous
public import OrbitalBeta.Foundations.DunklPairing

/-! Exact homogeneous-degree behavior of polynomial evaluation in actual Dunkl
operators, and orthogonality of unequal homogeneous degrees for its pairing. -/
@[expose] public section
noncomputable section
open MvPolynomial
open scoped BigOperators
namespace OrbitalBeta.Foundations
variable {R σ : Type*} [CommRing R] [IsDomain R] [Fintype σ] [DecidableEq σ]

/-- A monomial in Dunkl operators lowers exact degree by its exponent degree,
and kills a homogeneous polynomial if its operator degree is larger. -/
theorem dunklAction_monomial_homogeneous (κ : R) (d : σ →₀ ℕ) (c : R)
    (n : ℕ) (q : MvPolynomial σ R) (hq : q.IsHomogeneous n) :
    (dunklAction κ (monomial d c) q).IsHomogeneous (n-d.degree) ∧
      (n < d.degree → dunklAction κ (monomial d c) q = 0) := by
  suffices H : ∀ m : ℕ, ∀ d : σ →₀ ℕ, d.degree = m → ∀ c n q,
      q.IsHomogeneous n →
        (dunklAction κ (monomial d c) q).IsHomogeneous (n-m) ∧
          (n < m → dunklAction κ (monomial d c) q = 0) from
    H d.degree d rfl c n q hq
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro d hd c n q hq
    by_cases hd0 : d = 0
    · subst d
      have hm : m = 0 := by simpa using hd.symm
      subst m
      constructor
      · simpa only [monomial_zero', dunklAction_C, Algebra.algebraMap_eq_smul_one,
          LinearMap.smul_apply, Module.End.one_apply, map_zero, Nat.sub_zero,
          MvPolynomial.smul_eq_C_mul] using hq.C_mul c
      · omega
    · have hex : ∃ i, d i ≠ 0 := by
        by_contra h
        apply hd0
        ext i
        simpa using not_exists.mp h i
      obtain ⟨i, hi⟩ := hex
      let e := d-Finsupp.single i 1
      have he : Finsupp.single i 1+e = d := by
        simpa only [e, add_comm] using Finsupp.sub_add_single_one_cancel hi
      have hdeg : e.degree+1 = m := by
        have ht := congrArg (fun x : σ →₀ ℕ => x.degree) he
        simpa only [map_add, Finsupp.degree_single, hd, Nat.add_comm] using ht
      obtain ⟨hr, hz⟩ := ih e.degree (by omega) e rfl c n q hq
      have ha : dunklAction κ (monomial d c) q =
          dunklPolynomial κ i (dunklAction κ (monomial e c) q) := by
        rw [← he, monomial_single_add, pow_one, dunklAction_mul_apply, dunklAction_X]
      rw [ha]
      constructor
      · have ht := dunklPolynomial_isHomogeneous_pred κ i (n-e.degree)
          (dunklAction κ (monomial e c) q) hr
        convert ht using 1; omega
      · intro hnm
        by_cases hne : n < e.degree
        · rw [hz hne, map_zero]
        · have hne' : n-e.degree = 0 := by omega
          rw [hne'] at hr
          exact dunklPolynomial_eq_zero_of_isHomogeneous_zero κ i _ hr

/-- Evaluation of a homogeneous polynomial in Dunkl operators lowers exact degree,
with zero output when the operator degree exceeds the input degree. -/
theorem dunklAction_homogeneous (κ : R) (m n : ℕ) (p q : MvPolynomial σ R)
    (hp : p.IsHomogeneous m) (hq : q.IsHomogeneous n) :
    (dunklAction κ p q).IsHomogeneous (n-m) ∧ (n < m → dunklAction κ p q = 0) := by
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero =>
      simp only [map_zero, LinearMap.zero_apply]
      exact ⟨isHomogeneous_zero σ R _, by simp⟩
  | add p r hp hr ihp ihr =>
      simp only [map_add, LinearMap.add_apply]
      exact ⟨ihp.1.add ihr.1, fun hnm => by rw [ihp.2 hnm, ihr.2 hnm, add_zero]⟩
  | monomial d c hd =>
      have hd' : d.degree = m := by
        simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using hd
      simpa only [hd'] using dunklAction_monomial_homogeneous κ d c n q hq

/-- Distinct exact homogeneous degrees are orthogonal for the actual Dunkl pairing. -/
theorem dunklPairing_eq_zero_of_isHomogeneous_of_ne (κ : R) (m n : ℕ)
    (p q : MvPolynomial σ R) (hp : p.IsHomogeneous m) (hq : q.IsHomogeneous n)
    (hmn : m ≠ n) : dunklPairing κ p q = 0 := by
  obtain ⟨hh, hz⟩ := dunklAction_homogeneous κ m n p q hp hq
  unfold dunklPairing
  by_cases hnm : n < m
  · rw [hz hnm]; simp
  · exact hh.coeff_eq_zero (by simp only [map_zero]; omega)

lemma dunklPairing_sum_left (κ : R) {ι : Type*} (s : Finset ι)
    (p : ι → MvPolynomial σ R) (q : MvPolynomial σ R) :
    dunklPairing κ (∑ i ∈ s, p i) q = ∑ i ∈ s, dunklPairing κ (p i) q := by
  change (dunklPairingLinear κ (∑ i ∈ s, p i)) q = _
  rw [map_sum, LinearMap.sum_apply]
  rfl

lemma dunklPairing_sum_right (κ : R) {ι : Type*} (s : Finset ι)
    (p : MvPolynomial σ R) (q : ι → MvPolynomial σ R) :
    dunklPairing κ p (∑ i ∈ s, q i) = ∑ i ∈ s, dunklPairing κ p (q i) := by
  change (dunklPairingLinear κ p) (∑ i ∈ s, q i) = _
  exact map_sum (dunklPairingLinear κ p) q s

/-- The actual pairing restricted to the exact homogeneous subspace. -/
def dunklPairingOnHomogeneous (κ : R) (n : ℕ) :
    LinearMap.BilinForm R (homogeneousSubmodule σ R n) :=
  LinearMap.BilinForm.restrict (dunklPairingLinear κ) (homogeneousSubmodule σ R n)

/-- On exact homogeneous real polynomials the actual pairing is nondegenerate
on both sides. Orthogonality reduces each radical to the full polynomial radical. -/
theorem dunklPairingOnHomogeneous_nondegenerate (κ : ℝ) (hκ : 0 ≤ κ) (n : ℕ) :
    (dunklPairingOnHomogeneous (σ := σ) κ n).Nondegenerate := by
  constructor
  · intro p hp
    change ∀ q : homogeneousSubmodule σ ℝ n, dunklPairing κ p.val q.val = 0 at hp
    apply Subtype.ext
    change (p : MvPolynomial σ ℝ) = 0
    apply dunklPairing_left_nondegenerate κ hκ
    intro q
    rw [← sum_homogeneousComponent q, dunklPairing_sum_right]
    apply Finset.sum_eq_zero
    intro m _
    by_cases hmn : m = n
    · subst m
      exact hp ⟨homogeneousComponent n q, homogeneousComponent_isHomogeneous n q⟩
    · exact dunklPairing_eq_zero_of_isHomogeneous_of_ne (R := ℝ) (σ := σ) κ n m p.val
        (homogeneousComponent m q) p.property
        (homogeneousComponent_isHomogeneous m q) (Ne.symm hmn)
  · intro q hq
    change ∀ p : homogeneousSubmodule σ ℝ n, dunklPairing κ p.val q.val = 0 at hq
    apply Subtype.ext
    change (q : MvPolynomial σ ℝ) = 0
    apply dunklPairing_right_nondegenerate κ hκ
    intro p
    rw [← sum_homogeneousComponent p, dunklPairing_sum_left]
    apply Finset.sum_eq_zero
    intro m _
    by_cases hmn : m = n
    · subst m
      exact hq ⟨homogeneousComponent n p, homogeneousComponent_isHomogeneous n p⟩
    · exact dunklPairing_eq_zero_of_isHomogeneous_of_ne (R := ℝ) (σ := σ) κ m n
        (homogeneousComponent m p) q.val
        (homogeneousComponent_isHomogeneous m p) q.property hmn

end OrbitalBeta.Foundations
