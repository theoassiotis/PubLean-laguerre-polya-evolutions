module

public import InverseWishart.LaguerreMehlerHeine
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! Differential equation and initial-value bounds from the Laguerre coefficients. -/

@[expose] public section

open scoped Polynomial
open Finset Polynomial

namespace InverseWishart

private noncomputable def scaledCoefficient (ν : ℝ) (n k : ℕ) : ℝ :=
  (n.choose k : ℝ) * (-1)^k / ((n : ℝ)^k * Real.Gamma ((k : ℝ) + ν + 1))

/-- The regular Mehler–Heine polynomial as an element of the polynomial ring. -/
@[no_expose] noncomputable def regularLaguerrePolynomial (ν : ℝ) (n : ℕ) : ℝ[X] :=
  ∑ k ∈ range (n + 1), monomial k (scaledCoefficient ν n k)

private theorem coeff_regularLaguerrePolynomial (ν : ℝ) (n k : ℕ) :
    (regularLaguerrePolynomial ν n).coeff k = scaledCoefficient ν n k := by
  rw [regularLaguerrePolynomial, Polynomial.finsetSum_coeff]
  by_cases h : k ≤ n
  · rw [sum_eq_single k]
    · simp
    · intro j _ hj
      exact Polynomial.coeff_monomial_of_ne _ (Ne.symm hj)
    · exact fun hk => (hk (Finset.mem_range.mpr (Nat.lt_succ_of_le h))).elim
  · rw [scaledCoefficient, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h), Nat.cast_zero,
      zero_mul, zero_div]
    apply sum_eq_zero
    intro j hj
    exact Polynomial.coeff_monomial_of_ne _ (by
      have := Finset.mem_range.mp hj
      omega)

theorem eval_regularLaguerrePolynomial (ν : ℝ) (hν : -1 < ν) (n : ℕ) (z : ℝ) :
    (regularLaguerrePolynomial ν n).eval z = laguerreMehlerHeinePolynomial ν n z := by
  have hΓ : Real.Gamma ((n : ℝ) + ν + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
  rw [regularLaguerrePolynomial, Polynomial.eval_finsetSum, laguerreMehlerHeinePolynomial,
    monicLaguerre_eq_choose_sum ν hν, mul_div_cancel_left₀ _
      (mul_ne_zero (pow_ne_zero _ (by norm_num)) hΓ)]
  apply sum_congr rfl
  intro k _
  rw [Polynomial.eval_monomial, scaledCoefficient, div_pow]
  ring

private theorem scaledCoefficient_successor (ν : ℝ) (hν : -1 < ν) {n : ℕ}
    (hn : 0 < n) (k : ℕ) :
    scaledCoefficient ν n (k + 1) * ((k : ℝ) + 1) * ((k : ℝ) + ν + 1) =
      ((k : ℝ) / (n : ℝ) - 1) * scaledCoefficient ν n k := by
  by_cases hk : k ≤ n
  · have hN : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
    have hg : 0 < (k : ℝ) + ν + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hΓ := (Real.Gamma_pos_of_pos hg).ne'
    have hchoose : ((n.choose (k + 1) : ℕ) : ℝ) * ((k : ℝ) + 1) =
        (n.choose k : ℝ) * ((n : ℝ) - (k : ℝ)) := by
      have h := congrArg (fun j : ℕ => (j : ℝ)) (Nat.choose_succ_right_eq n k)
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hk] using h
    calc
      _ = -((n.choose (k + 1) : ℝ) * ((k : ℝ) + 1)) * (-1)^k /
          ((n : ℝ)^k * (n : ℝ) * Real.Gamma ((k : ℝ) + ν + 1)) := by
        simp only [scaledCoefficient, Nat.cast_add, Nat.cast_one, pow_succ]
        rw [show (k : ℝ) + 1 + ν + 1 = ((k : ℝ) + ν + 1) + 1 by ring,
          Real.Gamma_add_one hg.ne']
        field_simp [hN, hΓ, hg.ne']
      _ = _ := by
        rw [hchoose, scaledCoefficient]
        field_simp [hN, hΓ]
        ring
  · have hk' : n < k := Nat.lt_of_not_ge hk
    simp [scaledCoefficient, Nat.choose_eq_zero_of_lt hk',
      Nat.choose_eq_zero_of_lt (hk'.trans (Nat.lt_succ_self k))]

/-- The Laguerre ODE in the scaled coordinate z=nx. -/
theorem regularLaguerrePolynomial_ode (ν : ℝ) (hν : -1 < ν) {n : ℕ} (hn : 0 < n) (z : ℝ) :
    let p := regularLaguerrePolynomial ν n
    z * p.derivative.derivative.eval z +
      (ν + 1 - z / (n : ℝ)) * p.derivative.eval z + p.eval z = 0 := by
  let p := regularLaguerrePolynomial ν n
  have hc (j : ℕ) : p.coeff j = scaledCoefficient ν n j := coeff_regularLaguerrePolynomial ν n j
  have hpoly : X * p.derivative.derivative + (C (ν + 1) - C ((n : ℝ)⁻¹) * X) * p.derivative + p = 0 := by
    rw [sub_mul, mul_assoc (C ((n : ℝ)⁻¹))]
    apply Polynomial.ext
    intro k
    cases k with
    | zero =>
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul_zero, mul_zero, sub_zero,
        Polynomial.coeff_derivative, Nat.cast_zero, zero_add, mul_one,
        Polynomial.coeff_zero, hc]
      have h := scaledCoefficient_successor ν hν hn 0
      norm_num at h ⊢
      linear_combination h
    | succ k =>
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul, Polynomial.coeff_derivative, Polynomial.coeff_zero, hc]
      push_cast
      have h := scaledCoefficient_successor ν hν hn (k + 1)
      push_cast at h
      simp only [div_eq_mul_inv] at h
      linear_combination h
  have he := congrArg (Polynomial.eval z) hpoly
  simpa only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_zero, div_eq_mul_inv, mul_comm ((n : ℝ)⁻¹) z] using he

private theorem abs_eval_le_of_coeff (p : ℝ[X]) {D : ℝ} (hD : 0 ≤ D)
    (hp : ∀ k : ℕ, |p.coeff k| ≤ D / (k.factorial : ℝ)) (z : ℝ) :
    |p.eval z| ≤ D * Real.exp |z| := by
  rw [Polynomial.eval_eq_sum_range]
  calc
    _ ≤ ∑ k ∈ range (p.natDegree + 1), |p.coeff k * z^k| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ range (p.natDegree + 1), (D / (k.factorial : ℝ)) * |z|^k := by
      apply sum_le_sum
      intro k _
      rw [abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_right (hp k) (by positivity)
    _ = D * ∑ k ∈ range (p.natDegree + 1), |z|^k / (k.factorial : ℝ) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (abs_nonneg _) _) hD

/-- Both the polynomial and its scaled derivative are bounded uniformly in the degree
on bounded sets. The same exponential majorant controls the two coefficient series. -/
theorem regularLaguerrePolynomial_eval_derivative_bound (ν : ℝ) (hν : -1 < ν) :
    ∃ D : ℝ, 0 < D ∧ ∀ (n : ℕ), 0 < n → ∀ z : ℝ,
      |(regularLaguerrePolynomial ν n).eval z| ≤ D * Real.exp |z| ∧
      |(regularLaguerrePolynomial ν n).derivative.eval z| ≤ D * Real.exp |z| := by
  obtain ⟨g, hg, hΓ⟩ := gamma_add_nat_lower (show 0 < ν + 1 by linarith)
  refine ⟨g⁻¹, inv_pos.mpr hg, fun n hn z => ?_⟩
  let p := regularLaguerrePolynomial ν n
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hcoeff (k : ℕ) : |p.coeff k| ≤ g⁻¹ / (k.factorial : ℝ) := by
    have hgk : g ≤ Real.Gamma ((k : ℝ) + ν + 1) := by
      rw [show (k : ℝ) + ν + 1 = ν + 1 + (k : ℝ) by ring]
      exact hΓ k
    have hgpos := hg.trans_le hgk
    rw [coeff_regularLaguerrePolynomial, scaledCoefficient, abs_div, abs_mul, abs_mul,
      abs_pow, abs_neg, abs_one, one_pow, mul_one,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n.choose k)),
      abs_of_pos (pow_pos hn' k), abs_of_pos hgpos, ← div_div]
    have hbin : (n.choose k : ℝ) / (n : ℝ)^k ≤ (k.factorial : ℝ)⁻¹ := by
      rw [div_le_iff₀ (pow_pos hn' _)]
      simpa only [div_eq_mul_inv, mul_comm] using (Nat.choose_le_pow_div (α := ℝ) k n)
    calc
      _ ≤ (k.factorial : ℝ)⁻¹ / Real.Gamma ((k : ℝ) + ν + 1) :=
        div_le_div_of_nonneg_right hbin hgpos.le
      _ ≤ (k.factorial : ℝ)⁻¹ / g :=
        div_le_div_of_nonneg_left (by positivity) hg hgk
      _ = _ := by ring
  have hd (k : ℕ) : |p.derivative.coeff k| ≤ g⁻¹ / (k.factorial : ℝ) := by
    rw [Polynomial.coeff_derivative, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) + 1)]
    norm_cast
    calc
      _ ≤ (g⁻¹ / ((k + 1).factorial : ℝ)) * ((k + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right (hcoeff (k + 1)) (Nat.cast_nonneg _)
      _ = _ := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        have h : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
        field_simp [h, hf]
  exact ⟨abs_eval_le_of_coeff p (by positivity) hcoeff z,
    abs_eval_le_of_coeff p.derivative (by positivity) hd z⟩

end InverseWishart
