import ISDE.Intertwiners.HuaPickrellGolinskii
import CauchyMoments.GammaRatioLimit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Uniform bounds on the terminating Jacobi series in the endpoint
window of Szegő (8.1.1). This gives the quantitative endpoint estimate
used by the Sonin argument in Theorem 7.32.2, without requiring the
Bessel identification of the limit. -/

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

namespace ISDE

open CauchyMoments

/-- The terminating Jacobi hypergeometric series after division by
the value at the right endpoint. Its argument is `(1 - x)/2`. -/
def jacobiEndpointSeries (α β : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    (ascPochhammer ℝ k).eval (-(n : ℝ)) *
      (ascPochhammer ℝ k).eval ((n : ℝ) + α + β + 1) * t ^ k /
      ((ascPochhammer ℝ k).eval (α + 1) * (k.factorial : ℝ))

private theorem abs_ascPochhammer_le_pow (a C : ℝ) (hC : 0 ≤ C) (k : ℕ)
    (h : ∀ j < k, |a + (j : ℝ)| ≤ C) :
    |(ascPochhammer ℝ k).eval a| ≤ C ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, abs_mul, pow_succ]
    exact mul_le_mul (ih (fun j hj => h j (hj.trans (Nat.lt_succ_self _))))
      (h k (Nat.lt_succ_self _)) (abs_nonneg _) (pow_nonneg hC _)

private theorem pow_le_ascPochhammer (a : ℝ) (ha : 0 ≤ a) (k : ℕ) :
    a ^ k ≤ (ascPochhammer ℝ k).eval a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, pow_succ]
    exact mul_le_mul ih (le_add_of_nonneg_right (Nat.cast_nonneg k)) ha
      ((pow_nonneg ha _).trans ih)

private theorem abs_ascPochhammer_neg_rank_le (n k : ℕ) (hk : k ≤ n) :
    |(ascPochhammer ℝ k).eval (-(n : ℝ))| ≤ (n : ℝ) ^ k := by
  apply abs_ascPochhammer_le_pow _ _ (Nat.cast_nonneg n)
  intro j hj
  have hn : (j : ℝ) ≤ n := by exact_mod_cast ((Nat.le_of_lt hj).trans hk)
  rw [abs_of_nonpos (by linarith)]
  linarith [Nat.cast_nonneg (α := ℝ) j]

private theorem abs_ascPochhammer_rank_shift_le (a : ℝ) (n k : ℕ) (hn : 0 < n) (hk : k ≤ n) :
    |(ascPochhammer ℝ k).eval ((n : ℝ) + a)| ≤ ((n : ℝ) * (2 + |a|)) ^ k := by
  apply abs_ascPochhammer_le_pow _ _ (by positivity)
  intro j hj
  have hjN : (j : ℝ) ≤ n := by exact_mod_cast ((Nat.le_of_lt hj).trans hk)
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : |a| ≤ (n : ℝ) * |a| := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hn₁ (abs_nonneg a)
  calc
    |(n : ℝ) + a + (j : ℝ)| ≤ |(n : ℝ) + a| + |(j : ℝ)| := abs_add_le _ _
    _ ≤ (|(n : ℝ)| + |a|) + |(j : ℝ)| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ ≤ _ := by
      rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j),
        mul_add]
      linarith

/-- Uniform majorant for the normalized Jacobi series when the
hypergeometric argument is at most `L/n²` in absolute value. -/
theorem abs_jacobiEndpointSeries_le_exp (α β : ℝ) (hα : -1 < α)
    (n : ℕ) (hn : 0 < n) (L t : ℝ) (hL : 0 ≤ L)
    (ht : |t| ≤ L / (n : ℝ) ^ 2) :
    |jacobiEndpointSeries α β n t| ≤
      Real.exp ((2 + |α + β + 1|) * L / (α + 1)) := by
  let d : ℝ := α + 1
  let B : ℝ := 2 + |α + β + 1|
  let c : ℝ := B * L / d
  have hd : 0 < d := by dsimp [d]; linarith
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hc : 0 ≤ c := div_nonneg (mul_nonneg hB hL) hd.le
  unfold jacobiEndpointSeries
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine (Finset.sum_le_sum (g := fun k => c ^ k / (k.factorial : ℝ)) ?_).trans
    (Real.sum_le_exp_of_nonneg hc (n + 1))
  intro k hk
  have hkN : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h₁ := abs_ascPochhammer_neg_rank_le n k hkN
  have h₂ := abs_ascPochhammer_rank_shift_le (α + β + 1) n k hn hkN
  have hArg : (n : ℝ) + α + β + 1 = (n : ℝ) + (α + β + 1) := by ring
  have h₃ : |t| ^ k ≤ (L / (n : ℝ) ^ 2) ^ k := pow_le_pow_left₀ (abs_nonneg _) ht _
  have hF : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have h₄ : d ^ k ≤ (ascPochhammer ℝ k).eval (α + 1) := pow_le_ascPochhammer d hd.le k
  have hDen : 0 < (ascPochhammer ℝ k).eval (α + 1) * (k.factorial : ℝ) :=
    mul_pos ((pow_pos hd _).trans_le h₄) hF
  rw [hArg, abs_div, abs_mul, abs_mul, abs_pow, abs_of_pos hDen]
  calc
    _ ≤ ((n : ℝ) ^ k * ((n : ℝ) * B) ^ k * (L / (n : ℝ) ^ 2) ^ k) /
        (d ^ k * (k.factorial : ℝ)) := by
      apply div_le_div₀ (by positivity) _ (by positivity) _
      · exact mul_le_mul (mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)) h₃
          (pow_nonneg (abs_nonneg _) _) (by positivity)
      · exact mul_le_mul_of_nonneg_right h₄ hF.le
    _ = _ := by
      rw [← mul_pow, ← mul_pow, show (n : ℝ) * ((n : ℝ) * B) * (L / (n : ℝ) ^ 2) =
        B * L by field_simp, ← div_div, ← div_pow]

private theorem one_sub_cos_div_two_le_sq (θ : ℝ) :
    (1 - Real.cos θ) / 2 ≤ θ ^ 2 / 4 := by
  have hSin := Real.abs_sin_le_abs (x := θ / 2)
  have hSq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := sq_le_sq.mpr hSin
  have hId : (1 - Real.cos θ) / 2 = Real.sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  rw [hId]
  simpa only [div_pow, show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num] using hSq

/-- Szegő's (O(n^{-1}))-angle endpoint window, at the level of the
finite series normalized by the value at the endpoint. -/
theorem abs_jacobiEndpointSeries_cos_le_exp (α β : ℝ) (hα : -1 < α)
    (n : ℕ) (hn : 0 < n) (r θ : ℝ) (hr : 0 ≤ r) (hθ : |θ| ≤ r / (n : ℝ)) :
    |jacobiEndpointSeries α β n ((1 - Real.cos θ) / 2)| ≤
      Real.exp ((2 + |α + β + 1|) * (r ^ 2 / 4) / (α + 1)) := by
  apply abs_jacobiEndpointSeries_le_exp α β hα n hn (r ^ 2 / 4) _ (by positivity)
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  rw [abs_of_nonneg (by linarith [Real.cos_le_one θ])]
  apply (one_sub_cos_div_two_le_sq θ).trans
  have hSq : θ ^ 2 ≤ (r / (n : ℝ)) ^ 2 :=
    sq_le_sq.mpr (by rwa [abs_of_nonneg (div_nonneg hr hN.le)])
  calc
    θ ^ 2 / 4 ≤ (r / (n : ℝ)) ^ 2 / 4 := div_le_div_of_nonneg_right hSq (by norm_num)
    _ = _ := by rw [div_pow]; ring

private theorem ascPochhammer_eval_eq_finsetProd (a : ℝ) (n : ℕ) :
    (ascPochhammer ℝ n).eval a = ∏ j ∈ Finset.range n, (a + (j : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]

/-- The endpoint factor in Szegő (8.1.1) is bounded by a constant
times the exact power `n^α` over all positive ranks. -/
theorem ascPochhammer_div_factorial_le_rpow (α : ℝ) (hα : -1 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
      (ascPochhammer ℝ n).eval (α + 1) / (n.factorial : ℝ) ≤ C * (n : ℝ) ^ α := by
  let a := α + 1
  have ha : 0 < a := by dsimp [a]; linarith
  let R (n : ℕ) := Real.Gamma ((n : ℝ) + a) / (Real.Gamma (n : ℝ) * (n : ℝ) ^ a)
  obtain ⟨M, hM⟩ := (tendsto_realGamma_ratio a ha).bddAbove_range
  let C := max M 0 / Real.Gamma a
  have hGa : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  refine ⟨C, div_nonneg (le_max_right _ _) hGa.le, fun n hn => ?_⟩
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn
  have hGn : 0 < Real.Gamma (n : ℝ) := Real.Gamma_pos_of_pos hN
  have hPow : (n : ℝ) ^ a = (n : ℝ) ^ α * (n : ℝ) := by
    dsimp [a]
    rw [Real.rpow_add hN, Real.rpow_one]
  have hPoch : (ascPochhammer ℝ n).eval (α + 1) = Real.Gamma ((n : ℝ) + a) / Real.Gamma a := by
    rw [add_comm (n : ℝ) a, realGamma_add_nat_eq_prod a ha n, ascPochhammer_eval_eq_finsetProd]
    exact (mul_div_cancel_left₀ _ hGa.ne').symm
  have hFactor : (ascPochhammer ℝ n).eval (α + 1) / (n.factorial : ℝ) =
      (R n / Real.Gamma a) * (n : ℝ) ^ α := by
    unfold R
    rw [hPoch, ← Real.Gamma_nat_eq_factorial n, Real.Gamma_add_one hN.ne', hPow]
    have hR : (n : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos hN _).ne'
    field_simp
  rw [hFactor]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact div_le_div_of_nonneg_right ((hM (Set.mem_range_self n)).trans (le_max_left _ _)) hGa.le

/-- The upper bound in the endpoint part of Szegő (7.32.5) for the
literal finite Jacobi expression. The parameter `r` is fixed while
the angle is allowed to vary with rank over its (O(n^{-1})) window. -/
theorem abs_jacobiFiniteEndpointExpression_le_rpow (α β : ℝ) (hα : -1 < α)
    (r : ℝ) (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 0 < n → ∀ θ : ℝ, |θ| ≤ r / (n : ℝ) →
      |((ascPochhammer ℝ n).eval (α + 1) / (n.factorial : ℝ)) *
        jacobiEndpointSeries α β n ((1 - Real.cos θ) / 2)| ≤ C * (n : ℝ) ^ α := by
  obtain ⟨A, hA, hAbound⟩ := ascPochhammer_div_factorial_le_rpow α hα
  let B := Real.exp ((2 + |α + β + 1|) * (r ^ 2 / 4) / (α + 1))
  have hB : 0 < B := Real.exp_pos _
  refine ⟨A * B, mul_nonneg hA hB.le, fun n hn θ hθ => ?_⟩
  have hd : 0 < α + 1 := by linarith
  have hP : 0 ≤ (ascPochhammer ℝ n).eval (α + 1) :=
    (pow_nonneg hd.le n).trans (pow_le_ascPochhammer (α + 1) hd.le n)
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn
  have hE := abs_jacobiEndpointSeries_cos_le_exp α β hα n hn r θ hr hθ
  rw [abs_mul, abs_of_nonneg (div_nonneg hP (Nat.cast_nonneg _))]
  calc
    _ ≤ (A * (n : ℝ) ^ α) * B :=
      mul_le_mul (hAbound n hn) hE (abs_nonneg _) (mul_nonneg hA (Real.rpow_nonneg hN.le _))
    _ = _ := by ring

/-- The gauge in the change of variables (4.24.2) of Szegő, used
again in (7.32.8). -/
def szegoJacobiGauge (α β θ : ℝ) : ℝ :=
  Real.sin (θ / 2) ^ (α + 1 / 2) * Real.cos (θ / 2) ^ (β + 1 / 2)

/-- The logarithmic derivative of the Jacobi gauge on the open
half-circle. -/
def szegoJacobiGaugeRate (α β θ : ℝ) : ℝ :=
  (α + 1 / 2) * Real.cos (θ / 2) / (2 * Real.sin (θ / 2)) -
    (β + 1 / 2) * Real.sin (θ / 2) / (2 * Real.cos (θ / 2))

private theorem sinHalf_cosHalf_pos {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    0 < Real.sin (θ / 2) ∧ 0 < Real.cos (θ / 2) := by
  exact ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos]),
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩⟩

private theorem hasDerivAt_sinHalf (θ : ℝ) :
    HasDerivAt (fun x : ℝ => Real.sin (x / 2)) (Real.cos (θ / 2) / 2) θ := by
  have hArg : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) θ :=
    (hasDerivAt_id θ).div_const 2
  convert (Real.hasDerivAt_sin (θ / 2)).comp θ hArg using 1
  · rfl
  · ring

private theorem hasDerivAt_cosHalf (θ : ℝ) :
    HasDerivAt (fun x : ℝ => Real.cos (x / 2)) (-(Real.sin (θ / 2)) / 2) θ := by
  have hArg : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) θ :=
    (hasDerivAt_id θ).div_const 2
  convert (Real.hasDerivAt_cos (θ / 2)).comp θ hArg using 1
  · rfl
  · ring

theorem hasDerivAt_szegoJacobiGauge (α β θ : ℝ) (hθ : θ ∈ Ioo 0 Real.pi) :
    HasDerivAt (szegoJacobiGauge α β)
      (szegoJacobiGauge α β θ * szegoJacobiGaugeRate α β θ) θ := by
  obtain ⟨hS, hC⟩ := sinHalf_cosHalf_pos hθ
  have hSin := (hasDerivAt_sinHalf θ).rpow_const (p := α + 1 / 2) (Or.inl hS.ne')
  have hCos := (hasDerivAt_cosHalf θ).rpow_const (p := β + 1 / 2) (Or.inl hC.ne')
  unfold szegoJacobiGauge szegoJacobiGaugeRate
  convert hSin.mul hCos using 1
  rw [Real.rpow_sub_one hS.ne', Real.rpow_sub_one hC.ne']
  field_simp
  ring

theorem hasDerivAt_szegoJacobiGaugeRate (α β θ : ℝ) (hθ : θ ∈ Ioo 0 Real.pi) :
    HasDerivAt (szegoJacobiGaugeRate α β)
      (-(α + 1 / 2) / (4 * Real.sin (θ / 2) ^ 2) -
        (β + 1 / 2) / (4 * Real.cos (θ / 2) ^ 2)) θ := by
  obtain ⟨hS, hC⟩ := sinHalf_cosHalf_pos hθ
  have hSin := hasDerivAt_sinHalf θ
  have hCos := hasDerivAt_cosHalf θ
  have hA := ((hCos.const_mul (α + 1 / 2)).div (hSin.const_mul 2) (by positivity))
  have hB := ((hSin.const_mul (β + 1 / 2)).div (hCos.const_mul 2) (by positivity))
  unfold szegoJacobiGaugeRate
  convert hA.sub hB using 1
  let S := Real.sin (θ / 2)
  let C := Real.cos (θ / 2)
  let a := α + 1 / 2
  let b := β + 1 / 2
  change -a / (4 * S ^ 2) - b / (4 * C ^ 2) =
    (a * (-S / 2) * (2 * S) - a * C * (2 * (C / 2))) / (2 * S) ^ 2 -
      (b * (C / 2) * (2 * C) - b * S * (2 * (-S / 2))) / (2 * C) ^ 2
  have hP : S ^ 2 + C ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have ha : a * (-S / 2) * (2 * S) - a * C * (2 * (C / 2)) = -a := by
    linear_combination -a * hP
  have hb : b * (C / 2) * (2 * C) - b * S * (2 * (-S / 2)) = b := by
    linear_combination b * hP
  rw [ha, hb, show (2 * S) ^ 2 = 4 * S ^ 2 by ring, show (2 * C) ^ 2 = 4 * C ^ 2 by ring]

private theorem two_mul_jacobiGaugeRate_mul_sin (α β θ : ℝ) (hθ : θ ∈ Ioo 0 Real.pi) :
    2 * szegoJacobiGaugeRate α β θ * Real.sin θ =
      α - β + (α + β + 1) * Real.cos θ := by
  obtain ⟨hS, hC⟩ := sinHalf_cosHalf_pos hθ
  have hSin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    simpa only [show 2 * (θ / 2) = θ by ring] using Real.sin_two_mul (θ / 2)
  have hCos : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  rw [szegoJacobiGaugeRate, hSin, hCos]
  calc
    _ = 2 * (α + 1 / 2) * Real.cos (θ / 2) ^ 2 -
        2 * (β + 1 / 2) * Real.sin (θ / 2) ^ 2 := by
      field_simp
    _ = _ := by
      linear_combination (α - β) * Real.sin_sq_add_cos_sq (θ / 2)

private theorem szegoJacobiGaugeRate_sq (α β θ : ℝ) (hθ : θ ∈ Ioo 0 Real.pi) :
    szegoJacobiGaugeRate α β θ ^ 2 =
      (α + 1 / 2) ^ 2 / (4 * Real.sin (θ / 2) ^ 2) +
        (β + 1 / 2) ^ 2 / (4 * Real.cos (θ / 2) ^ 2) -
        (α + β + 1) ^ 2 / 4 := by
  obtain ⟨hS, hC⟩ := sinHalf_cosHalf_pos hθ
  let a := α + 1 / 2
  let b := β + 1 / 2
  let S := Real.sin (θ / 2)
  let C := Real.cos (θ / 2)
  have hP : S ^ 2 + C ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hS₀ : S ≠ 0 := hS.ne'
  have hC₀ : C ≠ 0 := hC.ne'
  have hA : C ^ 2 / S ^ 2 = 1 / S ^ 2 - 1 := by
    field_simp
    linarith
  have hB : S ^ 2 / C ^ 2 = 1 / C ^ 2 - 1 := by
    field_simp
    linarith
  change (a * C / (2 * S) - b * S / (2 * C)) ^ 2 =
    a ^ 2 / (4 * S ^ 2) + b ^ 2 / (4 * C ^ 2) - (α + β + 1) ^ 2 / 4
  calc
    _ = (a ^ 2 * (C ^ 2 / S ^ 2) + b ^ 2 * (S ^ 2 / C ^ 2) - 2 * a * b) / 4 := by
      field_simp
      ring
    _ = _ := by
      rw [hA, hB]
      dsimp [a, b]
      ring

private theorem gaugeRateDerivative_add_sq_sub_eq_neg_szegoJacobiPotential
    (n : ℕ) (α β θ : ℝ) (hθ : θ ∈ Ioo 0 Real.pi) :
    (-(α + 1 / 2) / (4 * Real.sin (θ / 2) ^ 2) -
      (β + 1 / 2) / (4 * Real.cos (θ / 2) ^ 2)) +
      szegoJacobiGaugeRate α β θ ^ 2 - (n : ℝ) * ((n : ℝ) + α + β + 1) =
      -szegoJacobiPotential n α β θ := by
  rw [szegoJacobiGaugeRate_sq α β θ hθ, szegoJacobiPotential]
  ring

/-- The signed real Jacobi function transformed by Szegő (4.24.2). -/
def szegoJacobiAngularValue (α β : ℝ) (P : ℝ[X]) (θ : ℝ) : ℝ :=
  szegoJacobiGauge α β θ * P.eval (Real.cos θ)

/-- The first derivative of the gauged Jacobi polynomial on `(0, π)`. -/
def szegoJacobiAngularSlope (α β : ℝ) (P : ℝ[X]) (θ : ℝ) : ℝ :=
  szegoJacobiGauge α β θ *
    (szegoJacobiGaugeRate α β θ * P.eval (Real.cos θ) -
      Real.sin θ * P.derivative.eval (Real.cos θ))

theorem hasDerivAt_szegoJacobiAngularValue (α β : ℝ) (P : ℝ[X]) {θ : ℝ}
    (hθ : θ ∈ Ioo 0 Real.pi) :
    HasDerivAt (szegoJacobiAngularValue α β P) (szegoJacobiAngularSlope α β P θ) θ := by
  have hGa := hasDerivAt_szegoJacobiGauge α β θ hθ
  have hP := (P.hasDerivAt (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)
  unfold szegoJacobiAngularValue szegoJacobiAngularSlope
  convert hGa.mul hP using 1
  · rfl
  · simp only [Function.comp_apply]
    ring

/-- The differential equation of a Jacobi polynomial, in the
normalization-independent form needed for the transformation. -/
def SatisfiesJacobiDifferentialEquation (n : ℕ) (α β : ℝ) (P : ℝ[X]) : Prop :=
  ∀ x : ℝ, (1 - x ^ 2) * P.derivative.derivative.eval x +
    (β - α - (α + β + 2) * x) * P.derivative.eval x +
    (n : ℝ) * ((n : ℝ) + α + β + 1) * P.eval x = 0

/-- The Jacobi differential equation after the source transformation.
This is Szegő (4.24.2) and (7.32.8), with the same potential as the
Sonin monotonicity theorem. -/
theorem hasDerivAt_szegoJacobiAngularSlope (n : ℕ) (α β : ℝ) (P : ℝ[X])
    (hP : SatisfiesJacobiDifferentialEquation n α β P) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    HasDerivAt (szegoJacobiAngularSlope α β P)
      (-szegoJacobiPotential n α β θ * szegoJacobiAngularValue α β P θ) θ := by
  let W := szegoJacobiGauge α β
  let R := szegoJacobiGaugeRate α β
  let L := (n : ℝ) * ((n : ℝ) + α + β + 1)
  let Q (x : ℝ) := P.eval (Real.cos x)
  let V (x : ℝ) := -Real.sin x * P.derivative.eval (Real.cos x)
  have hW : HasDerivAt W (W θ * R θ) θ := hasDerivAt_szegoJacobiGauge α β θ hθ
  have hR (x : ℝ) (hx : x ∈ Ioo 0 Real.pi) := hasDerivAt_szegoJacobiGaugeRate α β x hx
  have hQ : HasDerivAt Q (V θ) θ := by
    unfold Q V
    convert (P.hasDerivAt (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ) using 1
    · rfl
    · ring
  have hV : HasDerivAt V (-2 * R θ * V θ - L * Q θ) θ := by
    have h := (Real.hasDerivAt_sin θ).neg.mul
      ((P.derivative.hasDerivAt (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ))
    unfold V
    convert h using 1
    · rfl
    · have hRS := two_mul_jacobiGaugeRate_mul_sin α β θ hθ
      have hPθ := hP (Real.cos θ)
      have hSin : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq θ]
      dsimp [R, L, Q]
      calc
        _ = (α - β + (α + β + 1) * Real.cos θ) * P.derivative.eval (Real.cos θ) -
            (n : ℝ) * ((n : ℝ) + α + β + 1) * P.eval (Real.cos θ) := by
          linear_combination P.derivative.eval (Real.cos θ) * hRS
        _ = _ := by
          linear_combination -hPθ - P.derivative.derivative.eval (Real.cos θ) * hSin
  have h := hW.mul (((hR θ hθ).mul hQ).add hV)
  unfold szegoJacobiAngularSlope szegoJacobiAngularValue
  convert h using 1
  · funext x
    dsimp [W, R, Q, V]
    ring
  · have hPot := gaugeRateDerivative_add_sq_sub_eq_neg_szegoJacobiPotential n α β θ hθ
    dsimp [W, R, Q, V, L] at *
    linear_combination -(szegoJacobiGauge α β θ * P.eval (Real.cos θ)) * hPot

private theorem continuous_cosHalf : Continuous (fun x : ℝ => Real.cos (x / 2)) := by fun_prop

private theorem continuous_sinHalf : Continuous (fun x : ℝ => Real.sin (x / 2)) := by fun_prop

private theorem continuousAt_cosHalf_rpow (b : ℝ) :
    ContinuousAt (fun x : ℝ => Real.cos (x / 2) ^ b) 0 :=
  continuous_cosHalf.continuousAt.rpow_const (Or.inl (by simp))

/-- The source gauge extends at the left endpoint in the minus-half
family, with value the ordinary Jacobi endpoint value. -/
theorem tendsto_szegoJacobiAngularValue_zero_minusHalf (β : ℝ) (P : ℝ[X]) :
    Tendsto (szegoJacobiAngularValue (-1 / 2) β P) (𝓝[>] (0 : ℝ)) (𝓝 (P.eval 1)) := by
  have h : ContinuousAt (fun x : ℝ => Real.cos (x / 2) ^ (β + 1 / 2) * P.eval (Real.cos x)) 0 :=
    (continuousAt_cosHalf_rpow (β + 1 / 2)).mul (P.continuous.comp Real.continuous_cos).continuousAt
  have ht : Tendsto (fun x : ℝ => Real.cos (x / 2) ^ (β + 1 / 2) * P.eval (Real.cos x))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.cos (0 / 2) ^ (β + 1 / 2) * P.eval (Real.cos 0))) :=
    h.continuousWithinAt
  unfold szegoJacobiAngularValue szegoJacobiGauge
  simp only [show (-1 / 2 : ℝ) + 1 / 2 = 0 by ring, Real.rpow_zero, one_mul]
  simpa only [zero_div, Real.cos_zero, Real.one_rpow, one_mul] using ht

/-- The derivative of the minus-half Jacobi gauged function tends to
zero at the left endpoint. -/
theorem tendsto_szegoJacobiAngularSlope_zero_minusHalf (β : ℝ) (P : ℝ[X]) :
    Tendsto (szegoJacobiAngularSlope (-1 / 2) β P) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let V (x : ℝ) := Real.cos (x / 2) ^ (β + 1 / 2) *
    ((-(β + 1 / 2) * Real.sin (x / 2) / (2 * Real.cos (x / 2))) * P.eval (Real.cos x) -
      Real.sin x * P.derivative.eval (Real.cos x))
  have hR : ContinuousAt (fun x : ℝ => -(β + 1 / 2) * Real.sin (x / 2) / (2 * Real.cos (x / 2))) 0 :=
    (continuous_sinHalf.const_mul _).continuousAt.div (continuous_cosHalf.const_mul _).continuousAt (by simp)
  have h : ContinuousAt V 0 := by
    dsimp [V]
    exact (continuousAt_cosHalf_rpow (β + 1 / 2)).mul
      ((hR.mul (P.continuous.comp Real.continuous_cos).continuousAt).sub
        (Real.continuous_sin.mul (P.derivative.continuous.comp Real.continuous_cos)).continuousAt)
  have hLim : Tendsto V (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hV₀ : V 0 = 0 := by simp [V]
    have ht : Tendsto V (𝓝[>] (0 : ℝ)) (𝓝 (V 0)) := h.continuousWithinAt
    simpa only [hV₀] using ht
  apply hLim.congr'
  filter_upwards with x
  unfold V szegoJacobiAngularSlope szegoJacobiGauge szegoJacobiGaugeRate
  rw [show (-1 / 2 : ℝ) + 1 / 2 = 0 by ring, Real.rpow_zero, one_mul, zero_mul, zero_div, zero_sub]
  ring

/-- The source gauge vanishes at the left endpoint in the plus-half
family. -/
theorem tendsto_szegoJacobiAngularValue_zero_plusHalf (β : ℝ) (P : ℝ[X]) :
    Tendsto (szegoJacobiAngularValue (1 / 2) β P) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h : ContinuousAt (fun x : ℝ => Real.sin (x / 2) *
      Real.cos (x / 2) ^ (β + 1 / 2) * P.eval (Real.cos x)) 0 :=
    (continuous_sinHalf.continuousAt.mul (continuousAt_cosHalf_rpow (β + 1 / 2))).mul
      (P.continuous.comp Real.continuous_cos).continuousAt
  have ht : Tendsto (fun x : ℝ => Real.sin (x / 2) *
      Real.cos (x / 2) ^ (β + 1 / 2) * P.eval (Real.cos x)) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.sin (0 / 2) * Real.cos (0 / 2) ^ (β + 1 / 2) * P.eval (Real.cos 0))) :=
    h.continuousWithinAt
  unfold szegoJacobiAngularValue szegoJacobiGauge
  simp only [show (1 / 2 : ℝ) + 1 / 2 = 1 by ring, Real.rpow_one]
  simpa only [zero_div, Real.cos_zero, Real.sin_zero, Real.one_rpow, zero_mul] using ht

/-- The right-hand slope limit in the plus-half Jacobi family. The
open-interval expression uses the logarithmic derivative, whose
individual terms need not have a finite value at zero. -/
theorem tendsto_szegoJacobiAngularSlope_zero_plusHalf (β : ℝ) (P : ℝ[X]) :
    Tendsto (szegoJacobiAngularSlope (1 / 2) β P) (𝓝[>] (0 : ℝ)) (𝓝 (P.eval 1 / 2)) := by
  let V (x : ℝ) := Real.cos (x / 2) ^ (β + 1 / 2) *
    ((Real.cos (x / 2) / 2 - (β + 1 / 2) * Real.sin (x / 2) ^ 2 / (2 * Real.cos (x / 2))) *
      P.eval (Real.cos x) - Real.sin (x / 2) * Real.sin x * P.derivative.eval (Real.cos x))
  have hR : ContinuousAt (fun x : ℝ => (β + 1 / 2) * Real.sin (x / 2) ^ 2 / (2 * Real.cos (x / 2))) 0 :=
    ((continuous_sinHalf.pow 2).const_mul _).continuousAt.div (continuous_cosHalf.const_mul _).continuousAt (by simp)
  have h : ContinuousAt V 0 := by
    dsimp [V]
    exact (continuousAt_cosHalf_rpow (β + 1 / 2)).mul
      (((continuous_cosHalf.div_const 2).continuousAt.sub hR).mul
        (P.continuous.comp Real.continuous_cos).continuousAt |>.sub
          ((continuous_sinHalf.mul Real.continuous_sin).mul
            (P.derivative.continuous.comp Real.continuous_cos)).continuousAt)
  have hLim : Tendsto V (𝓝[>] (0 : ℝ)) (𝓝 (P.eval 1 / 2)) := by
    have hV₀ : V 0 = P.eval 1 / 2 := by simp [V, div_eq_mul_inv]; ring
    rw [← hV₀]
    exact h.continuousWithinAt
  apply hLim.congr'
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with x hx
  have hS : Real.sin (x / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2, Real.pi_pos])).ne'
  have hC : Real.cos (x / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2]⟩).ne'
  unfold V szegoJacobiAngularSlope szegoJacobiGauge szegoJacobiGaugeRate
  rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by ring, Real.rpow_one, one_mul]
  field_simp


/-- The finite Jacobi formula at the reflected endpoint. This is
Szegő's reflection (4.1.3) followed by the terminating series used in
(8.1.1). -/
def JacobiRightEndpointSeries (α β : ℝ) (P : ℕ → ℝ[X]) : Prop :=
  ∀ (n : ℕ) (θ : ℝ), (P n).eval (-Real.cos θ) =
    (-1 : ℝ) ^ n * (((ascPochhammer ℝ n).eval (β + 1) / (n.factorial : ℝ)) *
      jacobiEndpointSeries β α n ((1 - Real.cos θ) / 2))

/-- The right-endpoint version of the finite-series bound applied to
actual polynomial values through the exact reflection formula. -/
theorem abs_jacobiRightEndpoint_eval_le_rpow (α β : ℝ) (hβ : -1 < β)
    (P : ℕ → ℝ[X]) (hP : JacobiRightEndpointSeries α β P) (r : ℝ) (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 0 < n → ∀ θ : ℝ, |θ| ≤ r / (n : ℝ) →
      |(P n).eval (-Real.cos θ)| ≤ C * (n : ℝ) ^ β := by
  obtain ⟨C, hC, hb⟩ := abs_jacobiFiniteEndpointExpression_le_rpow β α hβ r hr
  refine ⟨C, hC, fun n hn θ hθ => ?_⟩
  rw [hP n θ, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact hb n hn θ hθ

/-- The derivative anchor for the Sonin argument. The adjacent family
has degree `n-1` and both Jacobi parameters increased by one. -/
theorem abs_jacobiRightEndpoint_derivative_le_rpow (α β : ℝ) (hβ : -1 < β)
    (P Q : ℕ → ℝ[X]) (hQ : JacobiRightEndpointSeries (α + 1) (β + 1) Q)
    (hD : ∀ (n : ℕ), 0 < n → ∀ x : ℝ, (P n).derivative.eval x =
      (((n : ℝ) + α + β + 1) / 2) * (Q (n - 1)).eval x)
    (r : ℝ) (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 2 ≤ n → ∀ θ : ℝ, |θ| ≤ r / (n : ℝ) →
      |(P n).derivative.eval (-Real.cos θ)| ≤ C * (n : ℝ) ^ (β + 2) := by
  obtain ⟨A, hA, hAval⟩ := abs_jacobiRightEndpoint_eval_le_rpow (α + 1) (β + 1)
    (by linarith) Q hQ r hr
  let B := (1 + |α + β + 1|) / 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B * A, mul_nonneg hB hA, fun n hn θ hθ => ?_⟩
  have hn₀ : 0 < n := by omega
  have hp₀ : 0 < n - 1 := by omega
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn₀
  have hn₁ : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn₀
  have hPrev : 0 < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hp₀
  have hRank : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
  have ht : |θ| ≤ r / ((n - 1 : ℕ) : ℝ) :=
    hθ.trans (div_le_div_of_nonneg_left hr hPrev hRank)
  have hQbound := hAval (n - 1) hp₀ θ ht
  have hPow : ((n - 1 : ℕ) : ℝ) ^ (β + 1) ≤ (n : ℝ) ^ (β + 1) :=
    Real.rpow_le_rpow hPrev.le hRank (by linarith)
  have hPref : |(((n : ℝ) + α + β + 1) / 2)| ≤ B * (n : ℝ) := by
    have h := abs_add_le (n : ℝ) (α + β + 1)
    rw [abs_of_pos hN] at h
    have hScale := mul_le_mul_of_nonneg_right hn₁ (abs_nonneg (α + β + 1))
    rw [one_mul] at hScale
    rw [show (n : ℝ) + α + β + 1 = (n : ℝ) + (α + β + 1) by ring,
      abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    dsimp [B]
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (h.trans (by nlinarith)) (by norm_num)
  rw [hD n hn₀, abs_mul]
  calc
    _ ≤ (B * (n : ℝ)) * (A * (n : ℝ) ^ (β + 1)) :=
      mul_le_mul hPref (hQbound.trans (mul_le_mul_of_nonneg_left hPow hA))
        (abs_nonneg _) (mul_nonneg hB hN.le)
    _ = (B * A) * ((n : ℝ) * (n : ℝ) ^ (β + 1)) := by ring
    _ = _ := by
      have h : (n : ℝ) * (n : ℝ) ^ (β + 1) = (n : ℝ) ^ (β + 2) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hN]
        congr 1
        ring
      rw [h]

/-- The value and derivative bounds at the precise angle used as the
right-hand Sonin anchor. -/
theorem exists_jacobiRightAnchor_bounds (α β : ℝ) (hβ : -1 < β)
    (P Q : ℕ → ℝ[X]) (hP : JacobiRightEndpointSeries α β P)
    (hQ : JacobiRightEndpointSeries (α + 1) (β + 1) Q)
    (hD : ∀ (n : ℕ), 0 < n → ∀ x : ℝ, (P n).derivative.eval x =
      (((n : ℝ) + α + β + 1) / 2) * (Q (n - 1)).eval x)
    (r : ℝ) (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 2 ≤ n →
      |(P n).eval (Real.cos (Real.pi - r / (n : ℝ)))| ≤ C * (n : ℝ) ^ β ∧
      |(P n).derivative.eval (Real.cos (Real.pi - r / (n : ℝ)))| ≤ C * (n : ℝ) ^ (β + 2) := by
  obtain ⟨A, hA, hVal⟩ := abs_jacobiRightEndpoint_eval_le_rpow α β hβ P hP r hr
  obtain ⟨B, hB, hDeriv⟩ := abs_jacobiRightEndpoint_derivative_le_rpow α β hβ P Q hQ hD r hr
  refine ⟨A + B, add_nonneg hA hB, fun n hn => ?_⟩
  have hn₀ : 0 < n := by omega
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn₀
  have ht : |r / (n : ℝ)| ≤ r / (n : ℝ) := by rw [abs_of_nonneg (by positivity)]
  rw [Real.cos_pi_sub]
  exact ⟨(hVal n hn₀ _ ht).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) (by positivity)),
    (hDeriv n hn _ ht).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) (by positivity))⟩

end ISDE
