module

public import InverseWishart.GammaRatios
public import InverseWishart.LaguerreProjection
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Analysis.Complex.Exponential

/-! The small-argument branch of Lemma 5.3 from the finite coefficient formula. -/

@[expose] public section

open scoped BigOperators
open Finset

namespace InverseWishart

open Draft

theorem gamma_add_nat_lower {s : ℝ} (hs : 0 < s) :
    ∃ g : ℝ, 0 < g ∧ ∀ j : ℕ, g ≤ Real.Gamma (s + (j : ℝ)) := by
  let g := min (Real.Gamma s) (Real.Gamma (s + 1))
  refine ⟨g, lt_min (Real.Gamma_pos_of_pos hs) (Real.Gamma_pos_of_pos (by linarith)), ?_⟩
  intro j
  induction j with
  | zero => simpa only [Nat.cast_zero, add_zero] using min_le_left (Real.Gamma s) _
  | succ j ih =>
    cases j with
    | zero =>
      rw [Nat.zero_add, Nat.cast_one]
      exact min_le_right _ _
    | succ k =>
      rw [Nat.cast_succ (n := k + 1), ← add_assoc,
        Real.Gamma_add_one (by positivity : s + ((k + 1 : ℕ) : ℝ) ≠ 0)]
      exact ih.trans (le_mul_of_one_le_left (Real.Gamma_pos_of_pos (by positivity)).le
        (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]))

private theorem inverse_factorial_sum_le_three (n : ℕ) :
    (∑ j ∈ range (n + 1), (1 : ℝ) / (j.factorial : ℝ)) ≤ 3 := by
  have h := Complex.sum_div_factorial_le (α := ℝ) 1 (n + 1) (by decide)
  calc
    _ = (∑ j ∈ (range (n + 1)).filter (1 ≤ ·), (1 : ℝ) / (j.factorial : ℝ)) + 1 := by
      have hf : (range (n + 1)).filter (1 ≤ ·) = (range (n + 1)).erase 0 := by
        ext j
        simp [Nat.one_le_iff_ne_zero, and_comm]
      rw [hf]
      simpa only [Nat.factorial_zero, Nat.cast_one, div_one] using
        (sum_erase_add _ (fun j : ℕ => (1 : ℝ) / (j.factorial : ℝ)) (mem_range.mpr (Nat.succ_pos n))).symm
    _ ≤ _ := by
      norm_num at h
      simp only [one_div]
      linarith

private theorem abs_monicLaguerre_le_gamma {ν : ℝ} (hν : -1 < ν)
    {g : ℝ} (hg : 0 < g) (hΓ : ∀ j : ℕ, g ≤ Real.Gamma ((j : ℝ) + ν + 1))
    (n : ℕ) {x : ℝ} (hx : 0 < x) (hnx : (n : ℝ) * x ≤ 1) :
    |monicLaguerre ν n x| ≤ Real.Gamma ((n : ℝ) + ν + 1) * (3 / g) := by
  rw [monicLaguerre_eq_choose_sum ν hν, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, abs_of_nonneg ((hg.trans_le (hΓ n)).le)]
  apply mul_le_mul_of_nonneg_left _ (hg.trans_le (hΓ n)).le
  calc
    _ ≤ ∑ j ∈ range (n + 1), |(n.choose j : ℝ) *
      ((-1 : ℝ)^j / Real.Gamma ((j : ℝ) + ν + 1)) * x ^ j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range (n + 1), (1 / g) * (1 / (j.factorial : ℝ)) := by
      apply sum_le_sum
      intro j _
      have hj : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
      have hg' := hg.trans_le (hΓ j)
      simp only [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_nonneg hx.le, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n.choose j)),
        abs_of_nonneg hg'.le]
      have hchoose : (n.choose j : ℝ) * x ^ j ≤ 1 / (j.factorial : ℝ) := by
        calc
          _ ≤ (((n : ℝ)^j) / (j.factorial : ℝ)) * x ^ j :=
            mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div j n) (pow_nonneg hx.le _)
          _ = ((n : ℝ) * x)^j / (j.factorial : ℝ) := by rw [mul_pow]; ring
          _ ≤ _ := div_le_div_of_nonneg_right (pow_le_one₀ (by positivity) hnx) hj.le
      rw [mul_assoc, mul_comm (1 / _), ← mul_assoc, mul_comm (1 / g)]
      exact mul_le_mul hchoose (one_div_le_one_div_of_le hg (hΓ j)) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      have h := mul_le_mul_of_nonneg_left (inverse_factorial_sum_le_three n) (by positivity : 0 ≤ 1 / g)
      convert h using 1
      ring

/-- The (0<xle 1/n) estimate in Lemma 5.3, checked for every (
u>-1). -/
theorem laguerreWavefunction_smallArgument_bound (ν : ℝ) (hν : -1 < ν) :
    ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ), 0 < n → ∀ (x : ℝ), 0 < x → x ≤ (n : ℝ)⁻¹ →
      laguerreWavefunctionSq ν n x ≤ B * x ^ ν * (n : ℝ) ^ ν := by
  obtain ⟨g, hg, hΓ⟩ := gamma_add_nat_lower (show 0 < ν + 1 by linarith)
  obtain ⟨C, hC, hratio⟩ := gammaFactorialRatio_bounded ν hν
  refine ⟨(3 / g)^2 * C, by positivity, fun n hn x hx hnx => ?_⟩
  let G := Real.Gamma ((n : ℝ) + ν + 1)
  let F := (n.factorial : ℝ)
  have hF : 0 < F := by
    change 0 < (n.factorial : ℝ)
    exact_mod_cast Nat.factorial_pos n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hΓ' (j : ℕ) : g ≤ Real.Gamma ((j : ℝ) + ν + 1) := by
    simpa only [add_right_comm ν 1 (j : ℝ), add_comm ν (j : ℝ)] using hΓ j
  have hG : 0 < G := hg.trans_le (hΓ' n)
  have hx₁ : (n : ℝ) * x ≤ 1 := by
    rw [mul_comm, ← le_div_iff₀ hn', one_div]
    exact hnx
  have hP := abs_monicLaguerre_le_gamma hν hg hΓ' n hx hx₁
  have hSq : monicLaguerre ν n x ^ 2 ≤ G^2 * (3 / g)^2 := by
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hP 2
  have hw : 0 ≤ laguerreWeight ν x := (laguerreWeight_pos ν ⟨x, hx⟩).le
  have hW : laguerreWeight ν x ≤ x ^ ν := by
    change x ^ ν * Real.exp (-x) ≤ _
    exact mul_le_of_le_one_right (Real.rpow_nonneg hx.le _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx.le))
  have hR : G / F ≤ C * (n : ℝ) ^ ν := by
    apply (div_le_iff₀ hF).mpr
    calc
      _ ≤ C * (F * (n : ℝ) ^ ν) := hratio n hn
      _ = _ := by ring
  change monicLaguerre ν n x ^ 2 * laguerreWeight ν x / (F * G) ≤ _
  calc
    _ ≤ (G^2 * (3 / g)^2) * x ^ ν / (F * G) :=
      div_le_div_of_nonneg_right (mul_le_mul hSq hW hw (by positivity)) (mul_nonneg hF.le hG.le)
    _ = (3 / g)^2 * x ^ ν * (G / F) := by
      field_simp [hF.ne', hG.ne', hg.ne']
    _ ≤ (3 / g)^2 * x ^ ν * (C * (n : ℝ) ^ ν) :=
      mul_le_mul_of_nonneg_left hR (by positivity)
    _ = _ := by ring

/-- The remaining fixed-window wavefunction input from Szegő's theorem. -/
def LaguerreIntermediateWavefunctionBounds : Prop :=
  ∀ (ν : ℝ), -1 < ν → ∀ w : ℝ, 1 ≤ w → ∃ A : ℝ, 0 < A ∧
    ∀ (n : ℕ), 0 < n → ∀ (x : ℝ), (n : ℝ)⁻¹ ≤ x → x ≤ w →
      laguerreWavefunctionSq ν n x ≤ A * x ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ))

theorem laguerreWavefunctionBounds_of_intermediate (h : LaguerreIntermediateWavefunctionBounds) :
    LaguerreWavefunctionBounds :=
  fun ν hν => ⟨h ν hν, laguerreWavefunction_smallArgument_bound ν hν⟩

end InverseWishart
