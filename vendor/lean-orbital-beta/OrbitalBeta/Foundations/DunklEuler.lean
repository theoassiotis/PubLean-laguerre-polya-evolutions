module

public import OrbitalBeta.Foundations.DunklPolynomial
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.Data.Finset.Max

/-! The polynomial Euler identity for Dunkl operators and the common kernel for
nonnegative real parameters. The common-kernel argument uses a maximal absolute
coefficient, with no analytic eigensystem or inner-product assumption. -/
@[expose] public section
noncomputable section
open MvPolynomial
open scoped BigOperators
namespace OrbitalBeta.Foundations
variable {R σ : Type*} [CommRing R] [IsDomain R] [Fintype σ] [DecidableEq σ]

/-- The ordinary Euler polynomial, with each variable of weight one. -/
def polynomialEuler (p : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ i : σ, X i*pderiv i p

/-- Doubled Euler identity; ordered pairs avoid choosing an order on the variables. -/
theorem dunklPolynomial_euler (κ : R) (p : MvPolynomial σ R) :
    2*(∑ i : σ, X i*dunklPolynomial κ i p) =
      2*polynomialEuler p+C κ*(∑ i : σ,∑ j : σ, (p - rename (Equiv.swap i j) p)) := by
  have hs : (∑ i : σ,∑ j : σ,X j*swapDividedDifference i j p) =
      -(∑ i : σ,∑ j : σ,X i*swapDividedDifference i j p) := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ j : σ,∑ i : σ, -(X j*swapDividedDifference j i p) := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        rw [swapDividedDifference_antisymm j i p]
        ring
      _ = _ := by simp only [Finset.sum_neg_distrib]
  have ht : (∑ i : σ,∑ j : σ, (p - rename (Equiv.swap i j) p)) =
      2*(∑ i : σ,∑ j : σ,X i*swapDividedDifference i j p) := by
    simp_rw [← mul_swapDividedDifference, sub_mul, Finset.sum_sub_distrib]
    rw [hs]
    ring
  simp_rw [dunklPolynomial_apply, mul_add, Finset.sum_add_distrib]
  rw [ht]
  unfold polynomialEuler
  simp_rw [mul_left_comm (X _) (C κ), ← Finset.mul_sum]
  ring

omit [IsDomain R] in
lemma coeff_polynomialEuler (p : MvPolynomial σ R) (d : σ →₀ ℕ) :
    (polynomialEuler p).coeff d = (∑ i : σ, (d i : R))*p.coeff d := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
      unfold polynomialEuler
      simp_rw [X_mul_pderiv_monomial, ← Finset.sum_smul]
      rw [coeff_smul]
      by_cases hmd : m = d
      · subst m
        simp [nsmul_eq_mul]
      · simp [coeff_monomial, hmd]
  | add p q hp hq =>
      simp only [polynomialEuler, map_add, mul_add, Finset.sum_add_distrib,
        AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hp hq ⊢
      rw [hp, hq]

omit [IsDomain R] [Fintype σ] in
lemma coeff_rename_swap (i j : σ) (p : MvPolynomial σ R) (d : σ →₀ ℕ) :
    (rename (Equiv.swap i j) p).coeff d = p.coeff (d.mapDomain (Equiv.swap i j)) := by
  have hd : (d.mapDomain (Equiv.swap i j)).mapDomain (Equiv.swap i j) = d := by
    rw [← Finsupp.mapDomain_comp]
    have hf : (Equiv.swap i j : σ → σ) ∘ Equiv.swap i j = id := by
      funext k
      exact Equiv.swap_apply_self i j k
    rw [hf, Finsupp.mapDomain_id]
  simpa only [hd] using coeff_rename_mapDomain (Equiv.swap i j)
    (Equiv.swap i j).injective p (d.mapDomain (Equiv.swap i j))

lemma coeff_dunklEuler_eq_zero (κ : R) (p : MvPolynomial σ R)
    (hp : ∀ i, dunklPolynomial κ i p = 0) (d : σ →₀ ℕ) :
    0 = 2*((∑ i : σ, (d i : R))*p.coeff d)+
      κ*(∑ i : σ,∑ j : σ, (p.coeff d-(rename (Equiv.swap i j) p).coeff d)) := by
  have h := congrArg (fun q : MvPolynomial σ R => q.coeff d) (dunklPolynomial_euler κ p)
  simpa only [two_mul, hp, mul_zero, Finset.sum_const_zero,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply, coeff_C_mul, coeff_polynomialEuler, coeff_sum,
    AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply] using h

section Real
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

omit [Fintype σ] in
lemma exists_max_abs_coeff (p : MvPolynomial σ ℝ) (hp : p ≠ 0) :
    ∃ d : σ →₀ ℕ, p.coeff d ≠ 0 ∧ ∀ e, |p.coeff e| ≤ |p.coeff d| := by
  obtain ⟨d, hd, hmax⟩ := Finset.exists_max_image p.support (fun d => |p.coeff d|)
    (support_nonempty.mpr hp)
  refine ⟨d, mem_support_iff.mp hd, fun e => ?_⟩
  by_cases he : e ∈ p.support
  · exact hmax e he
  · rw [notMem_support_iff.mp he, abs_zero]
    exact abs_nonneg _

/-- A real common-kernel polynomial with zero constant coefficient is zero. -/
theorem dunklPolynomial_commonKernel_zero (κ : ℝ) (hκ : 0 ≤ κ)
    (p : MvPolynomial σ ℝ) (hD : ∀ i, dunklPolynomial κ i p = 0)
    (h0 : p.coeff 0 = 0) : p = 0 := by
  by_contra hp
  obtain ⟨d, hd, hmax⟩ := exists_max_abs_coeff p hp
  have hd0 : d ≠ 0 := by intro h; subst d; exact hd h0
  have hdegree : 0 < ∑ i : σ, (d i : ℝ) := by
    have hex : ∃ i, d i ≠ 0 := by
      by_contra h
      apply hd0
      ext i
      simpa using not_exists.mp h i
    obtain ⟨i, hi⟩ := hex
    apply Finset.sum_pos'
    · intro j _; exact Nat.cast_nonneg _
    · exact ⟨i, Finset.mem_univ i, by exact_mod_cast Nat.pos_of_ne_zero hi⟩
  have hs (i j : σ) : 0 ≤ p.coeff d*(p.coeff d-(rename (Equiv.swap i j) p).coeff d) := by
    rw [coeff_rename_swap]
    have hb := hmax (d.mapDomain (Equiv.swap i j))
    have hh : p.coeff d*p.coeff (d.mapDomain (Equiv.swap i j)) ≤ p.coeff d*p.coeff d := calc
      _ ≤ |p.coeff d*p.coeff (d.mapDomain (Equiv.swap i j))| := le_abs_self _
      _ = |p.coeff d| *|p.coeff (d.mapDomain (Equiv.swap i j))| := abs_mul _ _
      _ ≤ |p.coeff d| *|p.coeff d| := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
      _ = _ := by rw [← sq, sq_abs, sq]
    nlinarith
  have hsum : 0 ≤ p.coeff d*(∑ i : σ,∑ j : σ,
      (p.coeff d-(rename (Equiv.swap i j) p).coeff d)) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hs i j
  have he := coeff_dunklEuler_eq_zero κ p hD d
  have he' := congrArg (fun x : ℝ => p.coeff d*x) he
  have hc : 0 < p.coeff d*p.coeff d := mul_self_pos.mpr hd
  have hm := mul_pos hdegree hc
  have hk := mul_nonneg hκ hsum
  nlinarith

/-- Constants are the entire common kernel at nonnegative real parameters. -/
theorem dunklPolynomial_commonKernel (κ : ℝ) (hκ : 0 ≤ κ)
    (p : MvPolynomial σ ℝ) (hD : ∀ i, dunklPolynomial κ i p = 0) :
    p = C (p.coeff 0) := by
  have hz := dunklPolynomial_commonKernel_zero κ hκ (p-C (p.coeff 0))
    (fun i => by simp [map_sub, hD i]) (by simp)
  exact sub_eq_zero.mp hz

/-- Dunkl derivatives together with the constant coefficient determine a polynomial. -/
theorem dunklPolynomial_eq_of_derivatives_eq (κ : ℝ) (hκ : 0 ≤ κ)
    (p q : MvPolynomial σ ℝ) (hD : ∀ i, dunklPolynomial κ i p = dunklPolynomial κ i q)
    (h0 : p.coeff 0 = q.coeff 0) : p = q := by
  apply sub_eq_zero.mp
  apply dunklPolynomial_commonKernel_zero κ hκ
  · intro i; simp only [map_sub, hD i, sub_self]
  · simp [h0]

end Real
end OrbitalBeta.Foundations
