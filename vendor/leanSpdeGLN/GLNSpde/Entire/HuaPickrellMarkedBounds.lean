import GLNSpde.Entire.HuaPickrellMarkedTests

/-! Common deterministic bounds for the finite and limiting marked
Hua–Pickrell stopped martingale tests. -/

noncomputable section

open Set
open scoped Interval

namespace GLNSpde
open Draft

/-- The enhanced square mass bounds every marked coordinate squared. -/
theorem hpMarkedValue_sq_le_squareMass (k : ZeroIndex) (f : LP (1/2)) :
    (hpMarkedValue k f)^2 ≤ (signedCanonicalHomeomorph.symm f).val.2.2.2 := by
  let v := signedCanonicalHomeomorph.symm f
  have hS (n : ℕ) : v.val.1 n ^ 2 + v.val.2.1 n ^ 2 ≤ sumSquares v.val := by
    unfold sumSquares
    simpa only [Finset.sum_singleton] using
      (signedState_pos_sq_summable v |>.add (signedState_neg_sq_summable v)).sum_le_tsum {n}
        (fun m _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
  apply le_trans _ v.property.2.2.2
  cases k with
  | inl n =>
    change (-v.val.2.1 n)^2 ≤ _
    exact (by nlinarith [sq_nonneg (v.val.1 n)] : (-v.val.2.1 n)^2 ≤ _).trans (hS n)
  | inr n =>
    change (v.val.1 n)^2 ≤ _
    exact (le_add_of_nonneg_right (sq_nonneg (v.val.2.1 n))).trans (hS n)

/-- Bound for the marked drift on the chart of margin at least `d`. -/
def hpMarkedDriftBound (s : ℂ) (d : ℝ) : ℝ :=
  2 * |s.re| * (1 + d⁻¹) + 2 * (1 + (d⁻¹)^2) * (1 / (2*d)) + 2 * |s.im| + 2 * d⁻¹

/-- Common bound for a stopped residual at either marked coordinate. -/
def hpMarkedResidualBound (s : ℂ) (T : Time) (d : ℝ) : ℝ :=
  2 * (1 + d⁻¹) + hpMarkedDriftBound s d * (T : ℝ)

/-- Common bound for the stopped compensated product. -/
def hpMarkedCompensatedBound (s : ℂ) (T : Time) (d : ℝ) : ℝ :=
  (hpMarkedResidualBound s T d)^2 + 2 * ((d⁻¹ + 1) * (T : ℝ))

private theorem hpMarkedValue_abs_le_one_add_sq (y : ℝ) : |y| ≤ 1 + y^2 := by
  rw [← sq_abs y]
  nlinarith [sq_nonneg (|y| - 1)]

private theorem norm_hpJetDrift_le_of_markedMargin (s : ℂ) {ε d : ℝ}
    (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (hd : 0 < d) (k : ZeroIndex) (f : LP (1/2))
    (hm : d ≤ hpMarkedMargin k f) (hsq : (hpMarkedValue k f)^2 ≤ d⁻¹) :
    ‖hpJetDrift s ε k f‖ ≤ hpMarkedDriftBound s d := by
  let y := hpMarkedValue k f
  let u := (y : ℂ)⁻¹
  let ρ := (logDeriv (dslope f.val.val u) u).re
  have hLow : d ≤ |y| := hm.trans (hpMarkedMargin_le_abs k f)
  have hU : |y| ≤ 1 + d⁻¹ := (hpMarkedValue_abs_le_one_add_sq y).trans (add_le_add le_rfl hsq)
  have hI : |y⁻¹| ≤ d⁻¹ := by
    rw [abs_inv]
    simpa only [one_div] using one_div_le_one_div_of_le hd hLow
  have hρ : |ρ| ≤ 1 / (2*d) := (Complex.abs_re_le_norm _).trans (hpMarkedMargin_bounds k f hd hm).2
  have hεsq : ε^2 ≤ 1 := by nlinarith [mul_nonneg hε₀ (sub_nonneg.mpr hε₁)]
  have hIsq : y⁻¹^2 ≤ (d⁻¹)^2 := by
    rw [← sq_abs (y⁻¹)]
    exact pow_le_pow_left₀ (abs_nonneg _) hI 2
  have hCoeff : 1 + y⁻¹^2 * ε^2 ≤ 1 + (d⁻¹)^2 := by
    exact add_le_add le_rfl (by
      simpa using mul_le_mul hIsq hεsq (sq_nonneg ε) (sq_nonneg (d⁻¹)))
  have h₁ : |(-2) * s.re * y| ≤ 2 * |s.re| * (1 + d⁻¹) := by
    rw [abs_mul, abs_mul]
    norm_num
    exact mul_le_mul_of_nonneg_left hU (by positivity)
  have h₂ : |2 * (1 + y⁻¹^2 * ε^2) * ρ| ≤ 2 * (1 + (d⁻¹)^2) * (1/(2*d)) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (1 + y⁻¹^2 * ε^2))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hCoeff (by norm_num)) hρ (abs_nonneg _) (by positivity)
  have h₃ : |2 * s.im * ε| ≤ 2 * |s.im| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hε₀]
    norm_num
    exact mul_le_of_le_one_right (by positivity) hε₁
  have h₄ : |2 * ((1-ε) * ε * y⁻¹)| ≤ 2 * d⁻¹ := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hε₁), abs_of_nonneg hε₀,
      abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (mul_le_of_le_one_left (abs_nonneg _) (show (1-ε)*ε ≤ 1 from
      (mul_le_of_le_one_right (sub_nonneg.mpr hε₁) hε₁).trans (by linarith))).trans hI
  let a := (-2) * s.re * y
  let b := 2 * (1 + y⁻¹^2 * ε^2) * ρ
  let c := 2 * s.im * ε
  let e := 2 * ((1 - ε) * ε * y⁻¹)
  change ‖a - b + c + e‖ ≤ _
  rw [Real.norm_eq_abs]
  calc
    _ ≤ |a - b + c| + |e| := abs_add_le _ _
    _ ≤ (|a - b| + |c|) + |e| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ ((|a| + |b|) + |c|) + |e| := add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl
    _ ≤ _ := add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄

private theorem norm_timeIntegral_le_of_forall (f : Time → ℝ) {T t : Time} (ht : t ≤ T) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ r ≤ t, ‖f r‖ ≤ C) : ‖timeIntegral f t‖ ≤ C * (T : ℝ) := by
  unfold timeIntegral
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := (t : ℝ)) (f := fun r => f r.toNNReal) (C := C) (by
      intro r hr
      rw [uIoc_of_le t.coe_nonneg] at hr
      exact h _ (Real.toNNReal_le_iff_le_coe.mpr hr.2))
  rw [sub_zero, abs_of_nonneg t.coe_nonneg] at hI
  exact hI.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast ht) hC)

/-- Both selected coordinates have the same deterministic stopped residual
bound, for every inverse rank in `[0,1]`, including the limiting zero. -/
theorem norm_hpStoppedMarkedResidual_le (s : ℂ) {ε d : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hd : 0 < d) (k i j : ZeroIndex) (hk : k = i ∨ k = j) (T t : Time)
    (p : Path (LP (1/2))) (hInit : d ≤ hpMarkedPairMargin i j (p 0)) :
    ‖hpStoppedMarkedResidual s ε k i j T d t p‖ ≤ hpMarkedResidualBound s T d := by
  let r := min t (hpPairExit i j T d p)
  have hR : r ≤ hpPairExit i j T d p := min_le_right _ _
  have hT : r ≤ T := hR.trans (ISDE.cappedDownwardHitTime_le_cap _ _ _)
  have hSafe (u : Time) (hu : u ≤ r) := hpMarkedPairMargin_bounds i j (p u) hd
    (hpMarkedPairMargin_ge_through i j p T hInit (hu.trans hR))
  have hySq (u : Time) (hu : u ≤ r) := (hpMarkedValue_sq_le_squareMass k (p u)).trans (hSafe u hu).1
  have hy (u : Time) (hu : u ≤ r) : ‖hpMarkedValue k (p u)‖ ≤ 1 + d⁻¹ :=
    (hpMarkedValue_abs_le_one_add_sq _).trans (add_le_add le_rfl (hySq u hu))
  have hD : ‖timeIntegral (fun u => hpJetDrift s ε k (p u)) r‖ ≤ hpMarkedDriftBound s d * (T : ℝ) := by
    apply norm_timeIntegral_le_of_forall _ hT
    · unfold hpMarkedDriftBound
      positivity
    · intro u hu
      have hm : d ≤ hpMarkedMargin k (p u) := hk.elim
        (fun h => h.symm ▸ (hSafe u hu).2.1) (fun h => h.symm ▸ (hSafe u hu).2.2)
      exact norm_hpJetDrift_le_of_markedMargin s hε₀ hε₁ hd k (p u) hm (hySq u hu)
  change ‖hpMarkedValue k (p r) - hpMarkedValue k (p 0) -
    timeIntegral (fun u => hpJetDrift s ε k (p u)) r‖ ≤ _
  exact (norm_sub_le _ _).trans (by
    have h := (norm_sub_le (hpMarkedValue k (p r)) (hpMarkedValue k (p 0))).trans
      (add_le_add (hy _ le_rfl) (hy 0 bot_le))
    unfold hpMarkedResidualBound
    linarith)

/-- The stopped compensated square and cross product have a common bound
independent of the path and finite rank. -/
theorem norm_hpStoppedMarkedCompensated_le (s : ℂ) {ε d : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hd : 0 < d) (i j : ZeroIndex) (T t : Time)
    (p : Path (LP (1/2))) (hInit : d ≤ hpMarkedPairMargin i j (p 0)) :
    ‖hpStoppedMarkedCompensated s ε i j T d t p‖ ≤ hpMarkedCompensatedBound s T d := by
  let r := min t (hpPairExit i j T d p)
  have hR : r ≤ hpPairExit i j T d p := min_le_right _ _
  have hT : r ≤ T := hR.trans (ISDE.cappedDownwardHitTime_le_cap _ _ _)
  have hB : ‖hpMarkedBracket ε i j r p‖ ≤ 2 * ((d⁻¹ + 1) * (T : ℝ)) := by
    by_cases h : i = j
    · rw [hpMarkedBracket, ite_eq_left h, norm_mul, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply norm_timeIntegral_le_of_forall _ hT (by positivity)
      intro u hu
      have hsq := (hpMarkedValue_sq_le_squareMass i (p u)).trans
        (hpMarkedPairMargin_bounds i j (p u) hd (hpMarkedPairMargin_ge_through i j p T hInit (hu.trans hR))).1
      have hεsq : ε^2 ≤ 1 := by nlinarith [mul_nonneg hε₀ (sub_nonneg.mpr hε₁)]
      rw [Real.norm_of_nonneg (by positivity)]
      exact add_le_add hsq hεsq
    · rw [hpMarkedBracket, ite_eq_right h, norm_zero]
      positivity
  have hi := norm_hpStoppedMarkedResidual_le s hε₀ hε₁ hd i i j (Or.inl rfl) T t p hInit
  have hj := norm_hpStoppedMarkedResidual_le s hε₀ hε₁ hd j i j (Or.inr rfl) T t p hInit
  have hProd : ‖hpStoppedMarkedResidual s ε i i j T d t p * hpStoppedMarkedResidual s ε j i j T d t p‖ ≤
      (hpMarkedResidualBound s T d)^2 := by
    rw [norm_mul, pow_two]
    exact mul_le_mul hi hj (norm_nonneg _) ((norm_nonneg _).trans hi)
  unfold hpStoppedMarkedCompensated hpMarkedCompensatedBound
  exact (norm_sub_le _ _).trans (add_le_add hProd hB)

end GLNSpde
