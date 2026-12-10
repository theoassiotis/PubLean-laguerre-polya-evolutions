module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! Explicit evaluation bounds for real homogeneous multivariate polynomials
on complex polydiscs. These use only coefficient bounds and finite support;
no Dunkl kernel, Bessel representation or probabilistic input is assumed. -/
@[expose] public section
noncomputable section
open MvPolynomial
open scoped BigOperators
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ]

omit [Fintype σ] in
lemma homogeneous_support_degree (p : MvPolynomial σ ℝ) {n : ℕ}
    (hp : p.IsHomogeneous n) {d : σ →₀ ℕ} (hd : d ∈ p.support) : d.degree = n := by
  rw [Finsupp.degree_apply]
  exact (hp.degree_eq_sum_deg_support hd).symm

/-- Supported exponent vectors inject into the coordinate box {0,...,n}^σ. -/
theorem card_support_homogeneous_le (p : MvPolynomial σ ℝ) {n : ℕ}
    (hp : p.IsHomogeneous n) : p.support.card ≤ (n+1) ^ Fintype.card σ := by
  classical
  let f : {d // d ∈ p.support} → (σ → Fin (n+1)) := fun d i =>
    ⟨d.val i, Nat.lt_succ_of_le (by
      rw [← homogeneous_support_degree p hp d.property]
      exact Finsupp.le_degree i d.val)⟩
  have hf : Function.Injective f := by
    intro d e h
    apply Subtype.ext
    ext i
    exact congrArg Fin.val (congrFun h i)
  have hcard := Fintype.card_le_of_injective f hf
  simpa [Fintype.card_pi] using hcard

/-- A coarser degree-exponential support bound, including degree zero. -/
theorem card_support_homogeneous_le_geometric (p : MvPolynomial σ ℝ) {n : ℕ}
    (hp : p.IsHomogeneous n) : p.support.card ≤ (2 ^ Fintype.card σ) ^ n := by
  calc
    _ ≤ (n+1) ^ Fintype.card σ := card_support_homogeneous_le p hp
    _ ≤ (2^n) ^ Fintype.card σ :=
      Nat.pow_le_pow_left (Nat.succ_le_of_lt n.lt_two_pow_self) _
    _ = _ := by rw [← pow_mul, ← pow_mul, Nat.mul_comm n]

lemma norm_complex_monomial_le {n : ℕ} (d : σ →₀ ℕ) (hd : d.degree = n)
    (c B R : ℝ) (hB : 0 ≤ B) (_hR : 0 ≤ R) (hc : |c| ≤ B)
    (z : σ → ℂ) (hz : ∀ i, ‖z i‖ ≤ R) :
    ‖(algebraMap ℝ ℂ c) * ∏ i, z i ^ d i‖ ≤ B * R^n := by
  classical
  have hp : (∏ i, ‖z i‖ ^ d i) ≤ ∏ i, R ^ d i := by
    apply Finset.prod_le_prod₀
    · intro i _
      exact pow_nonneg (norm_nonneg _) _
    · intro i _
      exact pow_le_pow_left₀ (norm_nonneg _) (hz i) _
  calc
    _ = |c| * ∏ i, ‖z i‖ ^ d i := by simp [norm_prod, norm_pow]
    _ ≤ B * ∏ i, R ^ d i := mul_le_mul hc hp (Finset.prod_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _) hB
    _ = B * R^n := by rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, hd]

/-- First, the sharp-in-support triangle bound. No cardinal estimate has yet
been used. -/
theorem norm_eval₂_complex_le_card_mul (p : MvPolynomial σ ℝ) {n : ℕ}
    (hp : p.IsHomogeneous n) (B R : ℝ) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hcoeff : ∀ d, |p.coeff d| ≤ B) (z : σ → ℂ) (hz : ∀ i, ‖z i‖ ≤ R) :
    ‖MvPolynomial.eval₂ (algebraMap ℝ ℂ) z p‖ ≤ (p.support.card : ℝ) * B * R^n := by
  classical
  rw [MvPolynomial.eval₂_eq']
  calc
    _ ≤ ∑ d ∈ p.support, ‖(algebraMap ℝ ℂ (p.coeff d)) * ∏ i, z i ^ d i‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ p.support, B * R^n := by
      apply Finset.sum_le_sum
      intro d hd
      exact norm_complex_monomial_le d (homogeneous_support_degree p hp hd)
        (p.coeff d) B R hB hR (hcoeff d) z hz
    _ = _ := by simp [mul_assoc]

/-- A degree-n homogeneous polynomial with coefficients bounded by B is
bounded on the complex radius-R polydisc by (n+1)^card(σ)*B*R^n. -/
theorem norm_eval₂_complex_homogeneous_le (p : MvPolynomial σ ℝ) {n : ℕ}
    (hp : p.IsHomogeneous n) (B R : ℝ) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hcoeff : ∀ d, |p.coeff d| ≤ B) (z : σ → ℂ) (hz : ∀ i, ‖z i‖ ≤ R) :
    ‖MvPolynomial.eval₂ (algebraMap ℝ ℂ) z p‖ ≤
      ((n+1 : ℕ) : ℝ) ^ Fintype.card σ * B * R^n := by
  have hc : (p.support.card : ℝ) ≤ ((n+1 : ℕ) : ℝ) ^ Fintype.card σ := by
    exact_mod_cast card_support_homogeneous_le p hp
  exact (norm_eval₂_complex_le_card_mul p hp B R hB hR hcoeff z hz).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hB) (pow_nonneg hR _))

/-- The polynomial support factor can be absorbed into a geometric radius.
This formulation is directly suited to factorial coefficient majorants. -/
theorem norm_eval₂_complex_homogeneous_le_geometric (p : MvPolynomial σ ℝ) {n : ℕ}
    (hp : p.IsHomogeneous n) (B R : ℝ) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hcoeff : ∀ d, |p.coeff d| ≤ B) (z : σ → ℂ) (hz : ∀ i, ‖z i‖ ≤ R) :
    ‖MvPolynomial.eval₂ (algebraMap ℝ ℂ) z p‖ ≤
      B * (((2 : ℝ) ^ Fintype.card σ) * R)^n := by
  have hc : (p.support.card : ℝ) ≤ ((2 : ℝ) ^ Fintype.card σ)^n := by
    exact_mod_cast card_support_homogeneous_le_geometric p hp
  calc
    _ ≤ (p.support.card : ℝ) * B * R^n := norm_eval₂_complex_le_card_mul p hp B R hB hR hcoeff z hz
    _ ≤ ((2 : ℝ) ^ Fintype.card σ)^n * B * R^n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hB) (pow_nonneg hR _)
    _ = _ := by rw [mul_pow]; ring

/-- The same coordinate-box argument bounds any polynomial of total degree at most n. -/
theorem card_support_le_of_totalDegree_le (p : MvPolynomial σ ℝ) {n : ℕ}
    (hdeg : p.totalDegree ≤ n) : p.support.card ≤ (n+1)^Fintype.card σ := by
  classical
  have hd (d : σ →₀ ℕ) (h : d ∈ p.support) : d.degree ≤ n :=
    (MvPolynomial.le_totalDegree h).trans hdeg
  let f : {d // d ∈ p.support} → (σ → Fin (n+1)) := fun d i =>
    ⟨d.val i, Nat.lt_succ_of_le ((Finsupp.le_degree i d.val).trans (hd d.val d.property))⟩
  have hf : Function.Injective f := by
    intro d e h
    apply Subtype.ext
    ext i
    exact congrArg Fin.val (congrFun h i)
  simpa [Fintype.card_pi] using Fintype.card_le_of_injective f hf

/-- For R>=1 the same estimate applies to arbitrary degree<=n polynomials,
so in particular it applies to ordinary partial derivatives. -/
theorem norm_eval₂_complex_le_of_totalDegree_le (p : MvPolynomial σ ℝ) {n : ℕ}
    (hdeg : p.totalDegree ≤ n) (B R : ℝ) (hB : 0 ≤ B) (hR : 1 ≤ R)
    (hcoeff : ∀ d, |p.coeff d| ≤ B) (z : σ → ℂ) (hz : ∀ i, ‖z i‖ ≤ R) :
    ‖MvPolynomial.eval₂ (algebraMap ℝ ℂ) z p‖ ≤
      ((n+1 : ℕ) : ℝ)^Fintype.card σ * B * R^n := by
  classical
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hcard : (p.support.card : ℝ) ≤ ((n+1 : ℕ) : ℝ)^Fintype.card σ := by
    exact_mod_cast card_support_le_of_totalDegree_le p hdeg
  rw [MvPolynomial.eval₂_eq']
  calc
    _ ≤ ∑ d ∈ p.support, ‖(algebraMap ℝ ℂ (p.coeff d)) * ∏ i, z i ^ d i‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ p.support, B * R^n := by
      apply Finset.sum_le_sum
      intro d hd
      have hdn : d.degree ≤ n := (MvPolynomial.le_totalDegree hd).trans hdeg
      exact (norm_complex_monomial_le d rfl (p.coeff d) B R hB hR0 (hcoeff d) z hz).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR hdn) hB)
    _ = (p.support.card : ℝ)*B*R^n := by simp [mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard hB) (pow_nonneg hR0 _)

/-- Real-coefficient polynomial evaluation is holomorphic in all complex
coordinates together. -/
theorem analyticOnNhd_eval₂_complex (p : MvPolynomial σ ℝ) :
    AnalyticOnNhd ℂ (fun z : σ → ℂ => MvPolynomial.eval₂ (algebraMap ℝ ℂ) z p) Set.univ := by
  simpa only [MvPolynomial.eval₂_eq_eval_map] using
    (AnalyticOnNhd.eval_mvPolynomial (𝕜 := ℂ) (MvPolynomial.map (algebraMap ℝ ℂ) p))

theorem differentiable_eval₂_complex (p : MvPolynomial σ ℝ) :
    Differentiable ℂ (fun z : σ → ℂ => MvPolynomial.eval₂ (algebraMap ℝ ℂ) z p) :=
  fun z => (analyticOnNhd_eval₂_complex p z (Set.mem_univ z)).differentiableAt

end OrbitalBeta.Foundations
