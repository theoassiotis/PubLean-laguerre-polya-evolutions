module

public import OrbitalBeta.Foundations.DunklTaylorBounds
public import OrbitalBeta.Foundations.PolynomialEvaluationBounds
public import OrbitalBeta.Foundations.PolynomialDifferential
public import Mathlib.Analysis.SpecificLimits.Normed

/-! Ordinary partial-derivative coefficient bounds and factorial
majorants for the actual complex differentials of Dunkl Taylor terms. -/
@[expose] public section
noncomputable section
open MvPolynomial
open scoped BigOperators
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

omit [Fintype σ] in
theorem totalDegree_pderiv_le_of_totalDegree_le (p : MvPolynomial σ ℝ)
    (n : ℕ) (hdeg : p.totalDegree ≤ n) (i : σ) :
    (pderiv i p).totalDegree ≤ n := by
  by_cases hz : pderiv i p = 0
  · simp [hz]
  · exact (totalDegree_pderiv_lt_of_ne_zero i p hz).le.trans hdeg

omit [Fintype σ] [DecidableEq σ] in
/-- An ordinary partial derivative multiplies a uniform coefficient
bound by at most the original polynomial's total-degree bound. -/
theorem abs_coeff_pderiv_le_of_totalDegree_le (p : MvPolynomial σ ℝ)
    (n : ℕ) (hdeg : p.totalDegree ≤ n) (B : ℝ) (hB : 0 ≤ B)
    (hcoeff : ∀ d, |p.coeff d| ≤ B) (i : σ) (d : σ →₀ ℕ) :
    |(pderiv i p).coeff d| ≤ (n : ℝ)*B := by
  rw [coeff_pderiv]
  by_cases hz : p.coeff (d+Finsupp.single i 1) = 0
  · simp only [hz, zero_mul, abs_zero]
    exact mul_nonneg (Nat.cast_nonneg _) hB
  have hle : d i+1 ≤ n := by
    have hi := Finsupp.le_degree i (d+Finsupp.single i 1)
    have hd := (MvPolynomial.le_totalDegree (mem_support_iff.mpr hz)).trans hdeg
    change (d+Finsupp.single i 1).degree ≤ n at hd
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hi
    omega
  have hcast : (d i : ℝ)+1 ≤ (n : ℝ) := by exact_mod_cast hle
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (d i : ℝ)+1)]
  exact (mul_le_mul (hcoeff _) hcast (by positivity) hB).trans_eq (mul_comm _ _)

/-- The polynomial cardinality/derivative factor is absorbed in a
geometric radius, uniformly including degree zero. -/
theorem degree_card_factor_le_geometric (N n : ℕ) :
    ((n+1 : ℕ) : ℝ)^N*(n : ℝ) ≤ ((2 : ℝ)^(N+1))^n := by
  have hbase : n+1 ≤ 2^n := Nat.succ_le_of_lt n.lt_two_pow_self
  have hnat : (n+1)^N*n ≤ (2^(N+1))^n := by
    calc
      (n+1)^N*n ≤ (2^n)^N*(2^n) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hbase N) ((Nat.le_succ n).trans hbase)
      _ = (2^(N+1))^n := by
        simp only [← pow_mul, ← pow_add]
        congr 1
        ring
  exact_mod_cast hnat

/-- Uniform degree/coefficient bounds control the actual complex
Jacobian on a radius-R polydisc, for R at least one. -/
theorem norm_complexPolynomialDifferential_le_of_coeff_bound
    (p : MvPolynomial σ ℝ) (n : ℕ) (hdeg : p.totalDegree ≤ n)
    (B R : ℝ) (hB : 0 ≤ B) (hR : 1 ≤ R)
    (hcoeff : ∀ d, |p.coeff d| ≤ B) (z : σ → ℂ) (hz : ∀ i, ‖z i‖ ≤ R) :
    ‖complexPolynomialDifferential p z‖ ≤
      (Fintype.card σ : ℝ)*(((n+1 : ℕ) : ℝ)^Fintype.card σ*(n : ℝ))*B*R^n := by
  calc
    ‖complexPolynomialDifferential p z‖ ≤ ∑ i : σ, ‖aeval z (pderiv i p)‖ :=
      norm_complexPolynomialDifferential_le p z
    _ ≤ ∑ _i : σ, ((n+1 : ℕ) : ℝ)^Fintype.card σ*((n : ℝ)*B)*R^n := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [MvPolynomial.aeval_def] using
        norm_eval₂_complex_le_of_totalDegree_le (pderiv i p)
          (totalDegree_pderiv_le_of_totalDegree_le p n hdeg i)
          ((n : ℝ)*B) R (mul_nonneg (Nat.cast_nonneg _) hB) hR
          (abs_coeff_pderiv_le_of_totalDegree_le p n hdeg B hB hcoeff i) z hz
    _ = (Fintype.card σ : ℝ)*(((n+1 : ℕ) : ℝ)^Fintype.card σ*(n : ℝ))*B*R^n := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

/-- A summable factorial majorant for the actual complex differential of
each uniquely constructed homogeneous Dunkl Taylor term. It is independent
of the nonnegative coupling and requires no analytic eigensystem premise. -/
theorem norm_complexPolynomialDifferential_dunklHomogeneousTaylor_le
    (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℝ) (n : ℕ)
    (R : ℝ) (hR : 1 ≤ R) (z : σ → ℂ) (hz : ∀ i, ‖z i‖ ≤ R) :
    ‖complexPolynomialDifferential (dunklHomogeneousTaylor κ hκ a n) z‖ ≤
      (Fintype.card σ : ℝ)*
        (((2 : ℝ)^(Fintype.card σ+1)*spectralSize a*R)^n)/(n.factorial : ℝ) := by
  have hB : 0 ≤ spectralSize a^n/(n.factorial : ℝ) :=
    div_nonneg (pow_nonneg (spectralSize_nonneg a) _) (by positivity)
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  calc
    ‖complexPolynomialDifferential (dunklHomogeneousTaylor κ hκ a n) z‖ ≤
        (Fintype.card σ : ℝ)*(((n+1 : ℕ) : ℝ)^Fintype.card σ*(n : ℝ))*
          (spectralSize a^n/(n.factorial : ℝ))*R^n :=
      norm_complexPolynomialDifferential_le_of_coeff_bound _ n
        (dunklHomogeneousTaylor_isHomogeneous κ hκ a n).totalDegree_le
        _ R hB hR (abs_coeff_dunklHomogeneousTaylor_le κ hκ a n) z hz
    _ ≤ (Fintype.card σ : ℝ)*(((2 : ℝ)^(Fintype.card σ+1))^n)*
        (spectralSize a^n/(n.factorial : ℝ))*R^n := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hR0 _)
      apply mul_le_mul_of_nonneg_right _ hB
      exact mul_le_mul_of_nonneg_left (degree_card_factor_le_geometric (Fintype.card σ) n)
        (Nat.cast_nonneg _)
    _ = (Fintype.card σ : ℝ)*
        (((2 : ℝ)^(Fintype.card σ+1)*spectralSize a*R)^n)/(n.factorial : ℝ) := by
      simp only [mul_pow, div_eq_mul_inv]
      ring

omit [DecidableEq σ] in
theorem summable_dunklTaylorDifferential_majorant (a : σ → ℝ) (R : ℝ) :
    Summable (fun n : ℕ => (Fintype.card σ : ℝ)*
      (((2 : ℝ)^(Fintype.card σ+1)*spectralSize a*R)^n)/(n.factorial : ℝ)) := by
  simpa only [mul_div_assoc] using
    (Real.summable_pow_div_factorial
      ((2 : ℝ)^(Fintype.card σ+1)*spectralSize a*R)).mul_left (Fintype.card σ : ℝ)

end OrbitalBeta.Foundations
