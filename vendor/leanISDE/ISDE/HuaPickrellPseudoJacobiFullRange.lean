import CauchyMoments.CauchyDensityScaleConstant
import CauchyMoments.PseudoJacobiNorm

/-! The finite real pseudo-Jacobi norm in the full square-integrable range.
The last norm can be obtained by the lower differential shift and the weighted
Stein identity. This avoids invoking orthogonality of an inadmissible next
polynomial at the top of the finite projection. -/

open Filter Polynomial Set
open scoped Topology

namespace ISDE

open CauchyMoments

private theorem pseudoJacobiShift_lower_degree (A : ℝ) (n : ℕ) (hn : (n : ℝ) < A)
    (hn1 : 1 ≤ n) :
    (pseudoJacobiShift (-(n : ℝ)) (pseudoJacobiPolynomial A n hn)).natDegree ≤ n := by
  have hle := natDegree_pseudoJacobiShift_le (-(n : ℝ)) (pseudoJacobiPolynomial A n hn) n
    hn1 (natDegree_pseudoJacobiPolynomial_le A n hn)
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  by_cases h : k = n + 1
  · subst k
    rw [coeff_pseudoJacobiShift_succ, coeff_eq_zero_of_natDegree_lt
      ((natDegree_pseudoJacobiPolynomial_le A n hn).trans_lt (by omega)), add_neg_cancel,
      zero_mul, mul_zero, zero_add]
  · exact coeff_eq_zero_of_natDegree_lt (hle.trans_lt (by omega))

private theorem pseudoJacobiPolynomial_lower_of_degree (A : ℝ) (n : ℕ)
    (hn : (n : ℝ) < A) (hn1 : 1 ≤ n) :
    pseudoJacobiShift (-(n : ℝ)) (pseudoJacobiPolynomial A n hn) =
      C ((n : ℝ) * (2 * A - n) / (2 * A - 2 * n + 1)) *
        pseudoJacobiPolynomial A (n - 1)
          (lt_of_le_of_lt (by exact_mod_cast Nat.sub_le n 1) hn) := by
  let p := pseudoJacobiPolynomial A n hn
  let q := pseudoJacobiShift (-(n : ℝ)) p
  let r := pseudoJacobiPolynomial A (n - 1) (lt_of_le_of_lt (by exact_mod_cast Nat.sub_le n 1) hn)
  have hprev : ((n - 1 : ℕ) : ℝ) < A := lt_of_le_of_lt (by exact_mod_cast Nat.sub_le n 1) hn
  have hncast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn1, Nat.cast_one]
  have hq : pseudoJacobiOperator A q = C (((n - 1 : ℕ) : ℝ) * (((n - 1 : ℕ) : ℝ) + 1 - 2 * A)) * q := by
    change pseudoJacobiOperator A (pseudoJacobiShift (-(n : ℝ)) p) = _
    rw [pseudoJacobiShift_eigen A (-(n : ℝ)) p (by
      rw [show -(n : ℝ) * (-(n : ℝ) + 2 * A - 1) = (n : ℝ) * ((n : ℝ) + 1 - 2 * A) by ring]
      exact pseudoJacobiPolynomial_eigen A n hn), hncast]
    congr 2
    ring
  have hqnat : q.natDegree ≤ n := pseudoJacobiShift_lower_degree A n hn hn1
  have hqdeg : (q.natDegree : ℝ) < A := lt_of_le_of_lt (by exact_mod_cast hqnat) hn
  have hq_eq := eq_C_mul_pseudoJacobiPolynomial_of_eigen A (n - 1) hprev q hqdeg hq
  have hc_eq : q.leadingCoeff = q.coeff (n - 1) := by
    conv_rhs => rw [hq_eq]
    rw [coeff_C_mul, coeff_pseudoJacobiPolynomial_top, mul_one]
  have hcoef : q.coeff (n - 1) = (n : ℝ) * (2 * A - n) / (2 * A - 2 * n + 1) := by
    have hden : 2 * A - 2 * (n : ℝ) + 1 ≠ 0 := by linarith
    by_cases hn2 : 2 ≤ n
    · have hc := coeff_pseudoJacobiShift_succ (-(n : ℝ)) p (n - 2)
      rw [show n - 2 + 1 = n - 1 by omega, show n - 2 + 2 = n by omega] at hc
      change q.coeff (n - 1) = _ at hc
      dsimp only [p] at hc
      rw [coeff_pseudoJacobiPolynomial_top] at hc
      have heven := coeff_pseudoJacobiPolynomial_even A n 1 hn (by omega)
      simp only [Nat.mul_one] at heven
      rw [heven, Nat.cast_sub hn2] at hc
      have hs := pseudoJacobiCoefficient_step A n 0 hn (by omega)
      simp only [Nat.cast_zero, zero_add, Nat.mul_zero, Nat.sub_zero,
        pseudoJacobiCoefficient_zero, mul_one] at hs
      rw [hc]
      field_simp [hden]
      push_cast
      linear_combination -hs
    · have hn_eq : n = 1 := by omega
      subst n
      have hp : p = X := by simp [p, pseudoJacobiPolynomial]
      have hq_one : q = 1 := by
        dsimp only [q]
        rw [hp]
        simp [pseudoJacobiShift]
        ring
      rw [hq_one]
      norm_num only [Nat.cast_one, Nat.sub_self, coeff_one_zero, one_mul] at hden ⊢
      exact (eq_div_iff hden).mpr (by ring)
  change q = C _ * r
  rw [hq_eq, hc_eq, hcoef]

private theorem pseudoJacobiPolynomial_raise_all (A : ℝ) (n : ℕ)
    (hn : (n : ℝ) < A) (hnext : (n : ℝ) + 1 < A) :
    pseudoJacobiShift ((n : ℝ) + 1 - 2 * A) (pseudoJacobiPolynomial A n hn) =
      C (2 * (n : ℝ) + 1 - 2 * A) *
        pseudoJacobiPolynomial A (n + 1) (by exact_mod_cast hnext) := by
  rcases n with _ | n
  · have h0 : pseudoJacobiPolynomial A 0 hn = 1 := by simp [pseudoJacobiPolynomial]
    have h1 : pseudoJacobiPolynomial A 1 (by simpa using hnext) = X := by
      simp [pseudoJacobiPolynomial]
    rw [h0, h1]
    simp [pseudoJacobiShift]
  · exact pseudoJacobiPolynomial_raise A (n + 1) hn hnext (by omega)

/-- The last norm recurrence requires only square integrability of the
actual rank polynomials. -/
theorem pseudoJacobiNorm_recurrence_of_squareIntegrable (A : ℝ) (n : ℕ)
    (hL2 : (n : ℝ) < A - 1 / 2) (hn1 : 1 ≤ n) :
    pseudoJacobiNorm A n hL2 =
      pseudoJacobiBeta A n * pseudoJacobiNorm A (n - 1) (by
        exact lt_of_le_of_lt (by exact_mod_cast Nat.sub_le n 1) hL2) := by
  let m := n - 1
  have hmn : m + 1 = n := Nat.sub_add_cancel hn1
  have hmn' : (m : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hmn
  have hn : (n : ℝ) < A := by linarith
  have hm : (m : ℝ) < A := by linarith
  have hmL2 : (m : ℝ) < A - 1 / 2 := by linarith
  let p := pseudoJacobiPolynomial A n hn
  let r := pseudoJacobiPolynomial A m hm
  let b := (n : ℝ) * (2 * A - n) / (2 * A - 2 * n + 1)
  let a := 2 * A - 2 * (n : ℝ) - 1
  have ha : a ≠ 0 := by dsimp [a]; linarith
  have hpdeg : p.natDegree = n := natDegree_pseudoJacobiPolynomial A n hn
  have hrdeg : r.natDegree = m := natDegree_pseudoJacobiPolynomial A m hm
  have hpmonic : p.Monic := monic_pseudoJacobiPolynomial A n hn
  have hrmonic : r.Monic := monic_pseudoJacobiPolynomial A m hm
  have hXrmonic : (X * r).Monic := monic_X.mul hrmonic
  have hXrdeg : (X * r).natDegree = n := by
    rw [natDegree_mul monic_X.ne_zero hrmonic.ne_zero, natDegree_X, hrdeg]
    omega
  let e := X * r - p
  have hedeg : e.degree < (n : WithBot ℕ) := by
    have hdeg : (X * r).degree = p.degree := by
      rw [degree_eq_natDegree hXrmonic.ne_zero, degree_eq_natDegree hpmonic.ne_zero, hXrdeg, hpdeg]
    have h := degree_sub_lt_left hdeg hXrmonic.ne_zero
      (hXrmonic.leadingCoeff.trans hpmonic.leadingCoeff.symm)
    rwa [degree_eq_natDegree hXrmonic.ne_zero, hXrdeg] at h
  have hnatdeg : e.natDegree ≤ n := natDegree_sub_le _ _ |>.trans (by rw [hXrdeg, hpdeg, max_self])
  have hZero : cauchyPolynomialIntegral A (p * e) = 0 :=
    cauchyPolynomialIntegral_pseudoJacobi_mul_lower A n hL2 e hedeg
  have hLower : pseudoJacobiShift (-(n : ℝ)) p = C b * r :=
    pseudoJacobiPolynomial_lower_of_degree A n hn hn1
  have hRaise : pseudoJacobiShift ((n : ℝ) - 2 * A) r = C (-(a + 2)) * p := by
    have h := pseudoJacobiPolynomial_raise_all A m hm (by linarith)
    rw [show (m : ℝ) + 1 - 2 * A = (n : ℝ) - 2 * A by linarith,
      show 2 * (m : ℝ) + 1 - 2 * A = -(a + 2) by dsimp [a]; linarith] at h
    have hp' : pseudoJacobiPolynomial A (m + 1) (by exact_mod_cast (show (m : ℝ) + 1 < A by linarith)) = p :=
      by congr 1
    exact h.trans (congrArg (C (-(a + 2)) * ·) hp')
  have hPoly : (1 + X ^ 2) * (p * r).derivative - 2 * C (A - 1) * X * (p * r) =
      C b * (r * r) - C a * (p * p) + C 2 * (p * e) := by
    calc
      _ = pseudoJacobiShift (-(n : ℝ)) p * r +
          p * (pseudoJacobiShift ((n : ℝ) - 2 * A) r + 2 * X * r) := by
        simp only [pseudoJacobiShift, derivative_mul, map_sub, map_neg, map_mul, map_ofNat, map_one]
        ring
      _ = _ := by
        rw [hLower, hRaise]
        simp only [e, map_neg, map_add, map_ofNat]
        ring
  have hprdeg : ((p * r).natDegree : ℝ) < 2 * A - 2 := by
    have h := natDegree_mul_le (p := p) (q := r)
    rw [hpdeg, hrdeg] at h
    have hc : ((p * r).natDegree : ℝ) ≤ (n : ℝ) + (m : ℝ) := by exact_mod_cast h
    linarith
  have hStein := cauchyPolynomialIntegral_stein A (p * r) hprdeg
  have hIr := integrable_pseudoJacobiSquare A m hm hmL2
  have hIp := integrable_pseudoJacobiSquare A n hn hL2
  have hIe := integrable_polynomial_mul_of_degree_le A p e n n hpdeg.le hnatdeg (by linarith)
  have hIrr : MeasureTheory.Integrable (fun x : ℝ => (C b * (r * r)).eval x * cauchyWeight A x) := by
    simpa only [eval_mul, eval_C, mul_assoc] using hIr.const_mul b
  have hIpp : MeasureTheory.Integrable (fun x : ℝ => (C a * (p * p)).eval x * cauchyWeight A x) := by
    simpa only [eval_mul, eval_C, mul_assoc] using hIp.const_mul a
  have hIee : MeasureTheory.Integrable (fun x : ℝ => (C 2 * (p * e)).eval x * cauchyWeight A x) := by
    simpa only [eval_mul, eval_C, mul_assoc] using hIe.const_mul 2
  have hIleft : MeasureTheory.Integrable
      (fun x : ℝ => (C b * (r * r) - C a * (p * p)).eval x * cauchyWeight A x) := by
    simpa only [eval_sub, sub_mul, Pi.sub_def] using hIrr.sub hIpp
  rw [hPoly, cauchyPolynomialIntegral_add A _ _ hIleft hIee,
    cauchyPolynomialIntegral_sub A _ _ hIrr hIpp, cauchyPolynomialIntegral_C_mul,
    cauchyPolynomialIntegral_C_mul, cauchyPolynomialIntegral_C_mul, hZero, mul_zero, add_zero] at hStein
  have hmain : a * cauchyPolynomialIntegral A (p * p) = b * cauchyPolynomialIntegral A (r * r) :=
    (sub_eq_zero.mp hStein).symm
  have hβ : pseudoJacobiBeta A n = b / a := by
    unfold pseudoJacobiBeta b a
    rw [div_div, mul_comm (2 * A - 2 * (n : ℝ) + 1)]
  change cauchyPolynomialIntegral A (p * p) = pseudoJacobiBeta A n * cauchyPolynomialIntegral A (r * r)
  rw [hβ, div_mul_eq_mul_div]
  apply (eq_div_iff ha).mpr
  rwa [mul_comm]

private theorem pseudoJacobiGammaNorm_succ (A : ℝ) (n : ℕ) (hn : ((n + 1 : ℕ) : ℝ) < A - 1 / 2) :
    pseudoJacobiGammaNorm A (n + 1) = pseudoJacobiBeta A (n + 1) * pseudoJacobiGammaNorm A n := by
  let B := A - ((n : ℝ) + 1)
  have hB : 1 / 2 < B := by dsimp [B]; push_cast at hn; linarith
  have hB0 : B ≠ 0 := by linarith
  have hBhalf : B - 1 / 2 ≠ 0 := by linarith
  have h2B : 2 * B ≠ 0 := by positivity
  have h2B1 : 2 * B + 1 ≠ 0 := by linarith
  have hC : 2 * A - ((n : ℝ) + 1) ≠ 0 := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    dsimp [B] at hB
    linarith
  have gB := Real.Gamma_add_one hB0
  have gBh := Real.Gamma_add_one hBhalf
  have g2B := Real.Gamma_add_one h2B
  have g2B1 := Real.Gamma_add_one h2B1
  have gC := Real.Gamma_add_one hC
  rw [show B - 1 / 2 + 1 = B + 1 / 2 by ring] at gBh
  unfold pseudoJacobiGammaNorm pseudoJacobiBeta
  rw [Nat.factorial_succ]
  push_cast
  have e0 : A - (n : ℝ) = B + 1 := by dsimp [B]; ring
  have e1 : A - ((n : ℝ) + 1) = B := rfl
  have e2 : A - (n : ℝ) - 1 / 2 = B + 1 / 2 := by dsimp [B]; ring
  have e3 : A - ((n : ℝ) + 1) - 1 / 2 = B - 1 / 2 := rfl
  have e4 : 2 * A - 2 * (n : ℝ) = (2 * B + 1) + 1 := by dsimp [B]; ring
  have e5 : 2 * A - 2 * ((n : ℝ) + 1) = 2 * B := by dsimp [B]; ring
  have e6 : 2 * A - (n : ℝ) = (2 * A - ((n : ℝ) + 1)) + 1 := by ring
  rw [e2, e3, e4, e5, e6, e0, e1, gB, gBh, g2B1, g2B, gC]
  have hgmB : Real.Gamma B ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hgmC : Real.Gamma (2 * A - ((n : ℝ) + 1)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      dsimp [B] at hB
      linarith)).ne'
  have hm : 2 * B - 1 ≠ 0 := by linarith
  field_simp [hB0, hgmB, hgmC, hC, hm, h2B1, hBhalf]
  ring_nf
  calc
    _ = Real.Gamma (-1 / 2 + B) * ((-1 + B * 2) * (-1 + B * 2)⁻¹) := by
      rw [mul_inv_cancel₀ (by linarith : (-1 + B * 2) ≠ 0), mul_one]
    _ = _ := by ring

/-- The gamma expression for the actual last squared norm throughout its
strict square-integrability range. -/
theorem pseudoJacobiNorm_eq_gamma_of_squareIntegrable (A : ℝ) (n : ℕ)
    (hn : (n : ℝ) < A - 1 / 2) : pseudoJacobiNorm A n hn = pseudoJacobiGammaNorm A n := by
  cases n with
  | zero =>
    rw [pseudoJacobiNorm_zero]
    unfold pseudoJacobiGammaNorm
    simp only [Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, sub_zero, mul_zero, one_mul]
    have hgA : Real.Gamma A ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num at hn; linarith)).ne'
    have hg2A : Real.Gamma (2 * A) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num at hn; linarith)).ne'
    field_simp [hgA, hg2A]
    rw [mul_div_cancel_right₀ _ (by simpa only [mul_comm] using hg2A)]
  | succ n =>
    have hN : ((n + 1 : ℕ) : ℝ) < A - 1 / 2 := hn
    have hr := pseudoJacobiNorm_recurrence_of_squareIntegrable A (n + 1) hN (by omega)
    simp only [Nat.add_sub_cancel] at hr
    rw [hr, pseudoJacobiNorm_eq_gamma _ _ _ (by push_cast at hN; linarith),
      ← pseudoJacobiGammaNorm_succ A n hN]

/-- The monic polynomial in the numerator of the modified finite
Christoffel–Darboux formula. Its definition only uses finite-rank
square-integrable polynomials and includes the case `A = n + 1`. -/
noncomputable def pseudoJacobiTop (A : ℝ) (n : ℕ) (hn : (n : ℝ) < A - 1 / 2) : ℝ[X] :=
  X * pseudoJacobiPolynomial A n (by linarith) -
    C (pseudoJacobiBeta A n) * pseudoJacobiPolynomial A (n - 1) (by
      have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      linarith)

theorem pseudoJacobiTop_zero (A : ℝ) (hA : ((0 : ℕ) : ℝ) < A - 1 / 2) :
    pseudoJacobiTop A 0 hA = X := by
  simp [pseudoJacobiTop, pseudoJacobiPolynomial]

theorem pseudoJacobiTop_eq_shift (A : ℝ) (n : ℕ) (hn : (n : ℝ) < A - 1 / 2) :
    pseudoJacobiTop A n hn = X * pseudoJacobiPolynomial A n (by linarith) -
      C ((2 * A - 2 * (n : ℝ) - 1)⁻¹) *
        pseudoJacobiShift (-(n : ℝ)) (pseudoJacobiPolynomial A n (by linarith)) := by
  rcases n with _ | n
  · rw [pseudoJacobiTop_zero]
    simp [pseudoJacobiPolynomial, pseudoJacobiShift]
  · rw [pseudoJacobiTop, pseudoJacobiPolynomial_lower_of_degree _ _ _ (by omega)]
    rw [← mul_assoc, ← map_mul]
    congr 3
    unfold pseudoJacobiBeta
    rw [div_eq_mul_inv, mul_inv_rev]
    ring

/-- The exact finite inverse norm at the paper's spectral scale. -/
noncomputable def cauchyDensityScaleConstantFull (s : ℝ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s) : ℝ :=
  ((N + 1 : ℕ) : ℝ) ^ (-2 * s - 1) /
    pseudoJacobiNorm (s + ((N + 1 : ℕ) : ℝ)) N (by push_cast; linarith)

theorem tendsto_cauchyDensityScaleConstantFull (s : ℝ) (hs : (-1 / 2 : ℝ) < s) :
    Tendsto (fun N : ℕ => cauchyDensityScaleConstantFull s N hs) atTop
      (𝓝 (cauchyDensityScaleLimit s)) := by
  have h := ((tendsto_realGamma_ratio (2 * s + 1) (by linarith)).comp (tendsto_add_atTop_nat 1)).mul_const
    (cauchyDensityScaleLimit s)
  rw [one_mul] at h
  apply h.congr'
  filter_upwards with N
  dsimp only [Function.comp_apply]
  symm
  unfold cauchyDensityScaleConstantFull cauchyDensityScaleLimit
  rw [pseudoJacobiNorm_eq_gamma_of_squareIntegrable]
  unfold pseudoJacobiGammaNorm
  rw [show s + ((N + 1 : ℕ) : ℝ) - (N : ℝ) - 1 / 2 = s + 1 / 2 by push_cast; ring,
    show 2 * (s + ((N + 1 : ℕ) : ℝ)) - 2 * (N : ℝ) = 2 * s + 2 by push_cast; ring,
    show s + ((N + 1 : ℕ) : ℝ) - (N : ℝ) = s + 1 by push_cast; ring,
    show 2 * (s + ((N + 1 : ℕ) : ℝ)) - (N : ℝ) = ((N + 1 : ℕ) : ℝ) + (2 * s + 1) by
      push_cast; ring,
    show (N.factorial : ℝ) = Real.Gamma ((N + 1 : ℕ) : ℝ) by
      rw [Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial],
    show -2 * s - 1 = -(2 * s + 1) by ring,
    Real.rpow_neg (by positivity : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ))]
  have hM : ((N + 1 : ℕ) : ℝ) ^ (2 * s + 1) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  have h1 : Real.Gamma (s + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h2 : Real.Gamma (((N + 1 : ℕ) : ℝ) + (2 * s + 1)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) N])).ne'
  field_simp

end ISDE
