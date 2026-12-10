module

public import InverseWishart.LaguerreSmallArgument
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Compact uniform Mehler–Heine convergence in a regular normalization at zero. -/

@[expose] public section

open scoped BigOperators Topology
open Filter Finset MeasureTheory Set

namespace InverseWishart

open Draft

private noncomputable def binomialRatio (n k : ℕ) : ℝ := (n.choose k : ℝ) / (n : ℝ)^k

private theorem binomialRatio_nonneg (n k : ℕ) : 0 ≤ binomialRatio n k := by
  unfold binomialRatio
  positivity

private theorem binomialRatio_le (n k : ℕ) : binomialRatio n k ≤ (k.factorial : ℝ)⁻¹ := by
  unfold binomialRatio
  by_cases hn : (n : ℝ)^k = 0
  · rw [hn, div_zero]
    positivity
  · rw [div_le_iff₀ (lt_of_le_of_ne (by positivity) (Ne.symm hn))]
    simpa only [div_eq_mul_inv, mul_comm] using (Nat.choose_le_pow_div (α := ℝ) k n)

private theorem tendsto_binomialRatio (k : ℕ) :
    Tendsto (fun n => binomialRatio n k) atTop (𝓝 ((k.factorial : ℝ)⁻¹)) := by
  have hF : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h (j : ℕ) : Tendsto (fun n : ℕ => 1 - (j : ℝ) * (n : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (hinv.const_mul (j : ℝ))
  have hp := (tendsto_finsetProd (range k) (fun j _ => h j)).const_mul ((k.factorial : ℝ)⁻¹)
  simp only [prod_const_one, mul_one] at hp
  apply hp.congr'
  filter_upwards [eventually_ge_atTop (max k 1)] with n hn
  have hn₀ : (n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right k 1).trans hn)))
  have hprod : (∏ j ∈ range k, (1 - (j : ℝ) * (n : ℝ)⁻¹)) =
      (n.descFactorial k : ℝ) / (n : ℝ)^k := by
    have hpow : (n : ℝ)^k = ∏ _ ∈ range k, (n : ℝ) := by simp
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod, hpow, ← prod_div_distrib]
    apply prod_congr rfl
    intro j hj
    have hle : j ≤ n := (Nat.le_of_lt (Finset.mem_range.mp hj)).trans ((le_max_left k 1).trans hn)
    rw [Nat.cast_sub hle]
    field_simp [hn₀]
  rw [hprod, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, binomialRatio]
  field_simp [hF, hn₀]

private noncomputable def mehlerTerm (ν : ℝ) (k : ℕ) (z : ℝ) : ℝ :=
  (-z)^k / Real.Gamma ((k : ℝ) + ν + 1)

/-- The regularized Bessel-series limit of the sign- and Gamma-normalized polynomials. -/
@[no_expose] noncomputable def laguerreMehlerHeineLimit (ν z : ℝ) : ℝ :=
  ∑' k : ℕ, (k.factorial : ℝ)⁻¹ * mehlerTerm ν k z

theorem laguerreMehlerHeineLimit_eq_tsum (ν z : ℝ) :
    laguerreMehlerHeineLimit ν z =
      ∑' k : ℕ, (k.factorial : ℝ)⁻¹ * ((-z)^k / Real.Gamma ((k : ℝ) + ν + 1)) := by
  unfold laguerreMehlerHeineLimit mehlerTerm
  rfl

/-- Sign- and Gamma-normalized monic polynomial at argument z/n. -/
noncomputable def laguerreMehlerHeinePolynomial (ν : ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  monicLaguerre ν n (z / (n : ℝ)) / (((-1 : ℝ)^n) * Real.Gamma ((n : ℝ) + ν + 1))

private theorem laguerreMehlerHeinePolynomial_eq_tsum (ν : ℝ) (hν : -1 < ν) (n : ℕ) (z : ℝ) :
    laguerreMehlerHeinePolynomial ν n z = ∑' j : ℕ, binomialRatio n j * mehlerTerm ν j z := by
  have hΓ : Real.Gamma ((n : ℝ) + ν + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith [n.cast_nonneg (α := ℝ)])).ne'
  rw [laguerreMehlerHeinePolynomial, monicLaguerre_eq_choose_sum ν hν, mul_div_cancel_left₀ _
    (mul_ne_zero (pow_ne_zero _ (by norm_num)) hΓ), tsum_eq_sum (s := range (n + 1))]
  · apply sum_congr rfl
    intro j _
    unfold binomialRatio mehlerTerm
    rw [div_pow, ← neg_one_mul z, mul_pow]
    ring
  · intro j hj
    have hjn : n < j := by
      rw [Finset.mem_range] at hj
      omega
    simp [binomialRatio, Nat.choose_eq_zero_of_lt hjn]

private theorem summable_mehler_bound {R : ℝ} (g : ℝ) :
    Summable (fun k : ℕ => g * (R^k / (k.factorial : ℝ))) :=
  (Real.summable_pow_div_factorial R).mul_left g

/-- DLMF 18.11.6 in regular form, uniformly on every bounded interval, including zero. -/
theorem laguerreMehlerHeine_uniform (ν : ℝ) (hν : -1 < ν) (R : ℝ) :
    TendstoUniformlyOn (laguerreMehlerHeinePolynomial ν) (laguerreMehlerHeineLimit ν) atTop
      {z | |z| ≤ R} := by
  obtain ⟨g, hg, hgΓ⟩ := gamma_add_nat_lower (show 0 < ν + 1 by linarith)
  have hΓ (k : ℕ) : g ≤ Real.Gamma ((k : ℝ) + ν + 1) := by
    simpa only [add_comm (k : ℝ), add_assoc, add_comm (k : ℝ) 1] using hgΓ k
  let E := fun n k => |binomialRatio n k - (k.factorial : ℝ)⁻¹| * (R^k / Real.Gamma ((k : ℝ) + ν + 1))
  let W := fun k : ℕ => g⁻¹ * (R^k / (k.factorial : ℝ))
  by_cases hR : 0 ≤ R
  · have hterm (k : ℕ) {z : ℝ} (hz : |z| ≤ R) :
        |mehlerTerm ν k z| ≤ R^k / Real.Gamma ((k : ℝ) + ν + 1) := by
      unfold mehlerTerm
      rw [abs_div, abs_pow, abs_neg, abs_of_pos (hg.trans_le (hΓ k))]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hz _) (hg.trans_le (hΓ k)).le
    have hW : Summable W := summable_mehler_bound g⁻¹
    have hscale (k : ℕ) :
        R^k / Real.Gamma ((k : ℝ) + ν + 1) * (k.factorial : ℝ)⁻¹ ≤ W k := by
      calc
        _ = (Real.Gamma ((k : ℝ) + ν + 1))⁻¹ * (R^k / (k.factorial : ℝ)) := by
          simp only [div_eq_mul_inv]
          ring
        _ ≤ W k := mul_le_mul_of_nonneg_right (inv_anti₀ hg (hΓ k)) (by positivity)
    have heBound (n k : ℕ) : |E n k| ≤ W k := by
      have hd : |binomialRatio n k - (k.factorial : ℝ)⁻¹| ≤ (k.factorial : ℝ)⁻¹ := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (binomialRatio_le n k))]
        linarith [binomialRatio_nonneg n k]
      have hnon : 0 ≤ R^k / Real.Gamma ((k : ℝ) + ν + 1) :=
        div_nonneg (pow_nonneg hR _) (hg.le.trans (hΓ k))
      rw [show |E n k| = |binomialRatio n k - (k.factorial : ℝ)⁻¹| *
          (R^k / Real.Gamma ((k : ℝ) + ν + 1)) from abs_of_nonneg (mul_nonneg (abs_nonneg _) hnon),
        mul_comm]
      exact (mul_le_mul_of_nonneg_left hd hnon).trans (hscale k)
    have heSum (n : ℕ) : Summable (E n) :=
      hW.of_norm_bounded (fun k => by simpa only [Real.norm_eq_abs] using heBound n k)
    have ht (k : ℕ) : Tendsto (fun n => E n k) atTop (𝓝 0) := by
      have hC : Tendsto (fun _ : ℕ => (k.factorial : ℝ)⁻¹) atTop (𝓝 ((k.factorial : ℝ)⁻¹)) :=
        tendsto_const_nhds
      have h := (tendsto_binomialRatio k).sub hC
      simpa only [sub_self, abs_zero, zero_mul] using
        h.abs.mul_const (R^k / Real.Gamma ((k : ℝ) + ν + 1))
    have hlim : Tendsto (fun n => ∑' k, E n k) atTop (𝓝 0) := by
      have h := tendsto_tsum_of_dominated_convergence hW ht
        (Eventually.of_forall fun n k => by simpa only [Real.norm_eq_abs] using heBound n k)
      simpa only [tsum_zero] using h
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(tendsto_order.mp hlim).2 ε hε] with n hn z hz
    rw [Real.dist_eq, abs_sub_comm, laguerreMehlerHeinePolynomial_eq_tsum ν hν,
      laguerreMehlerHeineLimit]
    have hs (a : ℕ → ℝ) (h₀ : ∀ k, 0 ≤ a k) (h₁ : ∀ k, a k ≤ (k.factorial : ℝ)⁻¹) :
        Summable (fun k => a k * mehlerTerm ν k z) := by
      apply hW.of_norm_bounded
      intro k
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h₀ k), mul_comm]
      have hp : 0 ≤ R^k / Real.Gamma ((k : ℝ) + ν + 1) :=
        div_nonneg (pow_nonneg hR _) (hg.le.trans (hΓ k))
      exact (mul_le_mul (hterm k hz) (h₁ k) (h₀ k) hp).trans (hscale k)
    have h₁ := hs (binomialRatio n) (binomialRatio_nonneg n) (binomialRatio_le n)
    have h₂ := hs (fun k => (k.factorial : ℝ)⁻¹) (fun k => by positivity) (fun k => le_rfl)
    rw [← h₁.tsum_sub h₂]
    have hb (k : ℕ) :
        ‖binomialRatio n k * mehlerTerm ν k z - (k.factorial : ℝ)⁻¹ * mehlerTerm ν k z‖ ≤ E n k := by
      rw [← sub_mul, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hterm k hz) (abs_nonneg _)
    have hs' := (heSum n).of_nonneg_of_le (fun k => norm_nonneg _) hb
    exact ((norm_tsum_le_tsum_norm hs').trans (hs'.tsum_mono (heSum n) hb)).trans_lt hn
  · rw [Metric.tendstoUniformlyOn_iff]
    exact fun ε hε => Eventually.of_forall fun n z hz => (hR ((abs_nonneg z).trans hz)).elim

/-- The regular limit uses the same hypergeometric normalization as Mathlib's Bessel J. -/
theorem laguerreMehlerHeineLimit_eq_hypergeometric (ν z : ℝ) :
    (laguerreMehlerHeineLimit ν z : ℂ) =
      Complex.regularizedHGFun 0 ({(ν : ℂ) + 1} : Multiset ℂ) (-(z : ℂ)) := by
  rw [laguerreMehlerHeineLimit, Complex.ofReal_tsum, Complex.regularizedHGFun,
    Complex.regularizedHGFunSeries, ← FormalMultilinearSeries.ofScalarsSum,
    FormalMultilinearSeries.ofScalars_sum_eq]
  apply tsum_congr
  intro k
  rw [mehlerTerm, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_neg, ← Complex.Gamma_ofReal]
  simp only [Complex.regularizedHGFunCoeff, Multiset.map_zero, Multiset.prod_zero,
    Multiset.map_singleton, Multiset.prod_singleton, smul_eq_mul, Complex.ofReal_natCast]
  push_cast
  rw [show (ν : ℂ) + 1 + (k : ℂ) = k + (ν : ℂ) + 1 by ring]
  simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
  ring

/-- Multiplying the regular limit by z^(ν/2) gives the ordinary Bessel wave. -/
theorem laguerreMehlerHeineLimit_eq_bessel (ν : ℝ) {z : ℝ} (hz : 0 < z) :
    z ^ (ν / 2) * laguerreMehlerHeineLimit ν z = besselJ ν (2 * Real.sqrt z) := by
  unfold besselJ Complex.besselJ
  have harg : ((2 * Real.sqrt z : ℝ) : ℂ) / 2 = (Real.sqrt z : ℂ) := by
    push_cast
    ring
  have hsq : ((Real.sqrt z : ℝ) : ℂ)^2 = (z : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hz.le]
  rw [harg, hsq, ← laguerreMehlerHeineLimit_eq_hypergeometric,
    ← Complex.ofReal_cpow (Real.sqrt_nonneg z) ν, ← Complex.ofReal_mul, Complex.ofReal_re,
    Real.sqrt_eq_rpow, ← Real.rpow_mul hz.le, show (1 / 2 : ℝ) * ν = ν / 2 by ring]

/-- The regular factor of the signed, orthonormal Laguerre wave at z/n. -/
noncomputable def laguerreMehlerHeineWave (ν : ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  Real.sqrt (Real.Gamma ((n : ℝ) + ν + 1) / ((n.factorial : ℝ) * (n : ℝ) ^ ν)) *
    Real.exp (-z / (2 * (n : ℝ))) * laguerreMehlerHeinePolynomial ν n z

theorem signedLaguerreWave_eq_mehlerHeineWave (ν : ℝ) (hν : -1 < ν) {n : ℕ} (hn : 0 < n)
    {z : ℝ} (hz : 0 < z) :
    (-1 : ℝ)^n * laguerreWavefunction ν n ⟨z / (n : ℝ), div_pos hz (by exact_mod_cast hn)⟩ =
      z ^ (ν / 2) * laguerreMehlerHeineWave ν n z := by
  let G := Real.Gamma ((n : ℝ) + ν + 1)
  let F := (n.factorial : ℝ)
  let t := (n : ℝ)
  have ht : 0 < t := by
    change 0 < (n : ℝ)
    exact_mod_cast hn
  have hG : 0 < G := Real.Gamma_pos_of_pos (by linarith)
  have hF : 0 < F := by
    change 0 < (n.factorial : ℝ)
    exact_mod_cast Nat.factorial_pos n
  have htν := Real.rpow_pos_of_pos ht ν
  have hA : Real.sqrt (t ^ ν) = t ^ (ν / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le]
    congr 1
    ring
  have hzT := div_pos hz ht
  have hW : Real.sqrt (laguerreWeight ν (z / t)) =
      (z ^ (ν / 2) / Real.sqrt (t ^ ν)) * Real.exp (-z / (2 * t)) := by
    change Real.sqrt ((z / t) ^ ν * Real.exp (-(z / t))) = _
    rw [Real.sqrt_mul (Real.rpow_nonneg hzT.le ν),
      Real.sqrt_eq_rpow ((z / t) ^ ν), ← Real.rpow_mul hzT.le,
      show ν * (1 / 2 : ℝ) = ν / 2 by ring,
      Real.div_rpow hz.le ht.le, ← hA, Real.sqrt_eq_rpow (Real.exp _), ← Real.exp_mul]
    congr 1
    congr 1
    field_simp [ht.ne']
  have hS : Real.sqrt (G / (F * t ^ ν)) =
      Real.sqrt G / (Real.sqrt F * Real.sqrt (t ^ ν)) := by
    rw [Real.sqrt_div hG.le, Real.sqrt_mul hF.le]
  have hsign : (-1 : ℝ)^n * (-1 : ℝ)^n = 1 := by
    rw [← mul_pow]
    norm_num
  have hden : Real.sqrt (F * G) = Real.sqrt F * Real.sqrt G := Real.sqrt_mul hF.le G
  change (-1 : ℝ)^n * (Real.sqrt (laguerreWeight ν (z / t)) * monicLaguerre ν n (z / t) /
    Real.sqrt (F * G)) = z ^ (ν / 2) * (Real.sqrt (G / (F * t^ν)) *
      Real.exp (-z / (2*t)) * (monicLaguerre ν n (z / t) / ((-1 : ℝ)^n * G)))
  rw [hW, hS, hden]
  have hG₀ := (Real.sqrt_pos.mpr hG).ne'
  have hF₀ := (Real.sqrt_pos.mpr hF).ne'
  have ht₀ := (Real.sqrt_pos.mpr htν).ne'
  have hsign₀ : (-1 : ℝ)^n ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hG₀, hF₀, ht₀, hsign₀, hG.ne']
  have hsign₂ : ((-1 : ℝ)^n)^2 = 1 := by rwa [pow_two]
  rw [hsign₂, Real.sq_sqrt hG.le]
  ring

theorem continuous_laguerreMehlerHeineLimit (ν : ℝ) :
    Continuous (laguerreMehlerHeineLimit ν) := by
  have h : Continuous (Complex.regularizedHGFun 0 ({(ν : ℂ) + 1} : Multiset ℂ)) :=
    continuous_iff_continuousAt.mpr fun z => (Complex.analyticAt_regularizedHGFun_zero z).continuousAt
  have he : laguerreMehlerHeineLimit ν = fun z : ℝ =>
      (Complex.regularizedHGFun 0 ({(ν : ℂ) + 1} : Multiset ℂ) (-(z : ℂ))).re := by
    funext z
    exact congrArg Complex.re (laguerreMehlerHeineLimit_eq_hypergeometric ν z)
  rw [he]
  exact Complex.continuous_re.comp (h.comp Complex.continuous_ofReal.neg)

/-- Uniform convergence of the regularized signed wave, with the potentially
singular power z^(ν/2) kept outside the limit. -/
theorem laguerreMehlerHeineWave_uniform (ν : ℝ) (hν : -1 < ν) (R : ℝ) :
    TendstoUniformlyOn (laguerreMehlerHeineWave ν) (laguerreMehlerHeineLimit ν) atTop (Icc 0 R) := by
  let Q := laguerreMehlerHeinePolynomial ν
  let L := laguerreMehlerHeineLimit ν
  let G := fun n : ℕ => Real.sqrt (Real.Gamma ((n : ℝ) + ν + 1) / ((n.factorial : ℝ) * (n : ℝ) ^ ν))
  have hG : Tendsto G atTop (𝓝 1) := by
    simpa only [G, Function.comp_def, Real.sqrt_one] using
      Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_gammaFactorialRatio ν hν)
  have hdec (a : ℝ) : Tendsto (fun n : ℕ => a / (2 * (n : ℝ))) atTop (𝓝 0) := by
    refine (tendsto_const_div_atTop_nhds_zero_nat (a / 2)).congr (fun n => ?_)
    rw [div_div, mul_comm]
  have hQ := Metric.tendstoUniformlyOn_iff.mp (laguerreMehlerHeine_uniform ν hν R)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).bddAbove_image
    (continuous_laguerreMehlerHeineLimit ν).abs.continuousOn
  let C := max B 0 + 2
  have hC : 0 < C := by dsimp [C]; positivity
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hδ : 0 < ε / (4 * C) := by positivity
  have hγ : 0 < ε / 4 := by positivity
  filter_upwards [hQ 1 zero_lt_one, hQ (ε / 4) hγ,
    (Metric.tendsto_nhds.mp hG) (ε / (4 * C)) hδ,
    (tendsto_order.mp (hdec R)).2 (ε / (4 * C)) hδ,
    eventually_gt_atTop (0 : ℕ)] with n hQ₀ hQ₁ hG₁ hR hn z hz
  have hz' : |z| ≤ R := by simpa only [abs_of_nonneg hz.1] using hz.2
  have ht : (0 : ℝ) < n := by exact_mod_cast hn
  let e := Real.exp (-z / (2 * (n : ℝ)))
  have he₀ : 0 ≤ e := (Real.exp_pos _).le
  have he₁ : e ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz.1) (by positivity))
  have he₂ : |e - 1| ≤ R / (2 * (n : ℝ)) := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr he₁)]
    calc
      _ ≤ z / (2 * (n : ℝ)) := by
        have h := Real.add_one_le_exp (-z / (2 * (n : ℝ)))
        change -z / (2 * (n : ℝ)) + 1 ≤ e at h
        rw [neg_div] at h
        linarith
      _ ≤ _ := div_le_div_of_nonneg_right hz.2 (by positivity)
  have hq₀ : |Q n z - L z| < 1 := by
    simpa only [Real.dist_eq, abs_sub_comm] using hQ₀ z hz'
  have hq₁ : |Q n z - L z| < ε / 4 := by
    simpa only [Real.dist_eq, abs_sub_comm] using hQ₁ z hz'
  have hq : |Q n z| ≤ C := by
    have h := abs_sub_abs_le_abs_sub (Q n z) (L z)
    have hL : |L z| ≤ B := hB (mem_image_of_mem _ hz)
    dsimp [C]
    linarith [le_max_left B 0]
  have hg : |G n - 1| < ε / (4 * C) := by simpa only [Real.dist_eq] using hG₁
  have hsplit : G n * e * Q n z - L z =
      (G n - 1) * e * Q n z + (e - 1) * Q n z + (Q n z - L z) := by ring
  have hbound₀ : |(G n - 1) * e * Q n z| < ε / 4 := by
    rw [abs_mul, abs_mul, abs_of_nonneg he₀]
    calc
      _ ≤ |G n - 1| * C := mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) he₁) hq
        (abs_nonneg _) (abs_nonneg _)
      _ < (ε / (4 * C)) * C := mul_lt_mul_of_pos_right hg hC
      _ = _ := by field_simp [hC.ne']
  have hbound₁ : |(e - 1) * Q n z| < ε / 4 := by
    rw [abs_mul]
    calc
      _ ≤ |e - 1| * C := mul_le_mul_of_nonneg_left hq (abs_nonneg _)
      _ < (ε / (4 * C)) * C := mul_lt_mul_of_pos_right (he₂.trans_lt hR) hC
      _ = _ := by field_simp [hC.ne']
  rw [Real.dist_eq, abs_sub_comm]
  change |G n * e * Q n z - L z| < ε
  rw [hsplit]
  have h := (abs_add_le _ (Q n z - L z)).trans
    (add_le_add (abs_add_le ((G n - 1) * e * Q n z) ((e - 1) * Q n z))
      (le_refl |Q n z - L z|))
  linarith

noncomputable def hardEdgeLocation {N : ℕ} (hN : 0 < N) (x : Positive) : Positive :=
  ⟨x.val / (4 * (N : ℝ)), div_pos x.property
    (mul_pos (by norm_num) (by exact_mod_cast hN))⟩

/-- The exact hard-edge projection sum with the degree-zero term split off.
The remaining summands factor into regular waves and the integrable power (n/N)^ν. -/
theorem hardEdgeLaguerreKernel_eq_mehlerHeine_sum (ν : ℝ) (hν : -1 < ν)
    {N : ℕ} (hN : 0 < N) (x y : Positive) :
    let X := hardEdgeLocation hN x
    let Y := hardEdgeLocation hN y
    let a := fun n : ℕ => (n : ℝ) / (N : ℝ)
    hardEdgeLaguerreKernel ν N x y =
      (1 / (4 * (N : ℝ))) *
        (laguerreWavefunction ν 0 X * laguerreWavefunction ν 0 Y +
          (x.val / 4) ^ (ν / 2) * (y.val / 4) ^ (ν / 2) *
            ∑ n ∈ (range N).erase 0, (a n) ^ ν *
              laguerreMehlerHeineWave ν n (a n * (x.val / 4)) *
              laguerreMehlerHeineWave ν n (a n * (y.val / 4))) := by
  dsimp only
  let X := hardEdgeLocation hN x
  let Y := hardEdgeLocation hN y
  let a := fun n : ℕ => (n : ℝ) / (N : ℝ)
  rw [hardEdgeLaguerreKernel, dite_eq_left hN]
  change (1 / (4 * (N : ℝ))) * laguerreKernel ν N X Y = _
  congr 1
  rw [laguerreKernel_eq_projection ν hν,
    Fin.sum_univ_eq_sum_range (fun i : ℕ => laguerreWavefunction ν i X * laguerreWavefunction ν i Y),
    ← Finset.sum_erase_add _ _ (Finset.mem_range.mpr hN), add_comm]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hn' : 0 < n := Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hn)
  have hnℝ : 0 < (n : ℝ) := by exact_mod_cast hn'
  have hNa : 0 < (N : ℝ) := by exact_mod_cast hN
  have ha : 0 < a n := div_pos hnℝ hNa
  have hx₄ : 0 < x.val / 4 := div_pos x.property (by norm_num)
  have hy₄ : 0 < y.val / 4 := div_pos y.property (by norm_num)
  have hloc (u : Positive) (hu : 0 < u.val / 4) :
      (⟨(a n * (u.val / 4)) / (n : ℝ), div_pos (mul_pos ha hu) hnℝ⟩ : Positive) =
        hardEdgeLocation hN u := by
    apply Subtype.ext
    change ((n : ℝ) / (N : ℝ) * (u.val / 4)) / (n : ℝ) = u.val / (4 * (N : ℝ))
    field_simp [hnℝ.ne', hNa.ne']
  have hx := signedLaguerreWave_eq_mehlerHeineWave ν hν hn' (mul_pos ha hx₄)
  have hy := signedLaguerreWave_eq_mehlerHeineWave ν hν hn' (mul_pos ha hy₄)
  rw [hloc x hx₄, Real.mul_rpow ha.le hx₄.le] at hx
  rw [hloc y hy₄, Real.mul_rpow ha.le hy₄.le] at hy
  have hsign : (-1 : ℝ)^n * (-1 : ℝ)^n = 1 := by
    rw [← mul_pow]
    norm_num
  have hpow : (a n) ^ (ν / 2) * (a n) ^ (ν / 2) = (a n)^ν := by
    rw [← Real.rpow_add ha]
    congr 1
    ring
  calc
    _ = ((-1 : ℝ)^n * laguerreWavefunction ν n X) * ((-1 : ℝ)^n * laguerreWavefunction ν n Y) := by
      linear_combination -(laguerreWavefunction ν n X * laguerreWavefunction ν n Y) * hsign
    _ = _ := by
      rw [show X = hardEdgeLocation hN x by rfl, show Y = hardEdgeLocation hN y by rfl, hx, hy]
      linear_combination ((x.val / 4)^(ν/2) * (y.val / 4)^(ν/2) *
        laguerreMehlerHeineWave ν n (a n * (x.val / 4)) *
        laguerreMehlerHeineWave ν n (a n * (y.val / 4))) * hpow

/-- A power bound for the right-endpoint mesh near zero, uniform in the rank.
The exponent ν+1 is positive throughout the parameter range of Theorem 1.6. -/
theorem scaled_powerMesh_sum_le (ν : ℝ) (hν : -1 < ν) {M N : ℕ} (hN : 0 < N) :
    (∑ j ∈ range M, (((j + 1 : ℕ) : ℝ) / (N : ℝ)) ^ ν) / (N : ℝ) ≤
      max 1 (ν + 1)⁻¹ * ((M : ℝ) / (N : ℝ)) ^ (ν + 1) := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  let d := (M : ℝ) / (N : ℝ)
  have hν' : 0 < ν + 1 := by linarith
  by_cases hM : M = 0
  · subst M
    simp only [range_zero, sum_empty, zero_div, Nat.cast_zero, Real.zero_rpow hν'.ne', mul_zero]
    exact le_rfl
  have hM' : 0 < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hM
  have hd : 0 < d := div_pos hM' hN'
  by_cases h : 0 ≤ ν
  · have hsum : (∑ j ∈ range M, (((j + 1 : ℕ) : ℝ) / (N : ℝ)) ^ ν) ≤ (M : ℝ) * d^ν := by
      rw [show (M : ℝ) * d^ν = ∑ _ ∈ range M, d^ν by simp]
      apply sum_le_sum
      intro j hj
      have hle : ((j + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
      exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hle hN'.le) h
    calc
      _ ≤ ((M : ℝ) * d^ν) / (N : ℝ) := div_le_div_of_nonneg_right hsum hN'.le
      _ = d^(ν+1) := by
        rw [Real.rpow_add hd, Real.rpow_one]
        dsimp [d]
        ring
      _ ≤ _ := le_mul_of_one_le_left (Real.rpow_nonneg hd.le _) (le_max_left ..)
  · have hA : AntitoneOn (fun x : ℝ => x^ν) (Ioc 0 (0 + (M : ℝ))) := by
      intro a ha b _ hab
      exact Real.rpow_le_rpow_of_nonpos ha.1 hab (le_of_not_ge h)
    have hi := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := (M : ℝ)) hν
    have hI : IntegrableOn (fun x : ℝ => x^ν) (Icc 0 (0 + (M : ℝ))) volume := by
      unfold IntegrableOn
      rw [zero_add, ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
      exact hi.1
    have hsum := hA.sum_le_integral_of_integrableOn hI
    simp only [zero_add] at hsum
    rw [integral_rpow (Or.inl hν), Real.zero_rpow hν'.ne', sub_zero] at hsum
    simp_rw [Real.div_rpow (Nat.cast_nonneg (α := ℝ) _) hN'.le, div_eq_mul_inv, ← sum_mul]
    calc
      _ ≤ ((M : ℝ)^(ν+1) / (ν+1)) * ((N : ℝ)^ν)⁻¹ * (N : ℝ)⁻¹ := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum (by positivity)) (by positivity)
      _ = (ν+1)⁻¹ * d^(ν+1) := by
        rw [show d^(ν+1) = (M : ℝ)^(ν+1) / (N : ℝ)^(ν+1) from Real.div_rpow hM'.le hN'.le _,
          Real.rpow_add hN', Real.rpow_one]
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      _ ≤ max 1 (ν + 1)⁻¹ * ((M : ℝ)^(ν+1) * ((N : ℝ)^(ν+1))⁻¹) := by
        rw [← div_eq_mul_inv, ← Real.div_rpow hM'.le hN'.le]
        exact mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (ν + 1)⁻¹) (Real.rpow_nonneg hd.le _)

private theorem laguerreWavefunction_zero (ν : ℝ) (hν : -1 < ν) (x : Positive) :
    laguerreWavefunction ν 0 x =
      x.val^(ν/2) * Real.exp (-x.val / 2) / Real.sqrt (Real.Gamma (ν+1)) := by
  have hΓ : 0 < Real.Gamma (ν+1) := Real.Gamma_pos_of_pos (by linarith)
  have hp : monicLaguerre ν 0 x.val = 1 := by
    rw [monicLaguerre_eq_choose_sum ν hν]
    simp [hΓ.ne']
  have hN : laguerreNormSq ν 0 = Real.Gamma (ν + 1) := by simp [laguerreNormSq]
  unfold laguerreWavefunction
  rw [hp, hN, mul_one]
  congr 1
  change Real.sqrt (x.val^ν * Real.exp (-x.val)) = x.val^(ν/2) * Real.exp (-x.val / 2)
  rw [Real.sqrt_mul (Real.rpow_nonneg x.property.le ν), Real.sqrt_eq_rpow (x.val^ν),
    ← Real.rpow_mul x.property.le, Real.sqrt_eq_rpow (Real.exp _), ← Real.exp_mul,
    show ν * (1 / 2 : ℝ) = ν / 2 by ring, show -x.val * (1 / 2 : ℝ) = -x.val / 2 by ring]

/-- The n=0 projection contributes an explicit term with a vanishing power N^(-ν-1). -/
theorem hardEdgeLaguerre_zero_term (ν : ℝ) (hν : -1 < ν) {N : ℕ} (hN : 0 < N)
    (x y : Positive) :
    (1 / (4 * (N : ℝ))) * laguerreWavefunction ν 0 (hardEdgeLocation hN x) *
      laguerreWavefunction ν 0 (hardEdgeLocation hN y) =
      (((x.val / 4)^(ν/2) * (y.val / 4)^(ν/2)) / (4 * Real.Gamma (ν+1))) *
        (1 / (N : ℝ))^(ν+1) * Real.exp (-(x.val + y.val) / (8 * (N : ℝ))) := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hΓ : 0 < Real.Gamma (ν+1) := Real.Gamma_pos_of_pos (by linarith)
  let a := (1 / (N : ℝ))
  have ha : 0 < a := one_div_pos.mpr hN'
  have hX (z : Positive) : (hardEdgeLocation hN z).val = (z.val / 4) * a := by
    change z.val / (4 * (N : ℝ)) = (z.val / 4) * (1 / (N : ℝ))
    ring
  have hE : Real.exp (-((x.val / 4) * a) / 2) * Real.exp (-((y.val / 4) * a) / 2) =
      Real.exp (-(x.val + y.val) / (8 * (N : ℝ))) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [a]
    ring
  have hP : a^(ν/2) * a^(ν/2) * a = a^(ν+1) := by
    calc
      _ = a^(ν/2 + ν/2) * a^(1 : ℝ) := by rw [← Real.rpow_add ha, Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add ha, show ν/2 + ν/2 + 1 = ν+1 by ring]
  rw [laguerreWavefunction_zero ν hν, laguerreWavefunction_zero ν hν, hX x, hX y,
    Real.mul_rpow (div_nonneg x.property.le (by norm_num)) ha.le,
    Real.mul_rpow (div_nonneg y.property.le (by norm_num)) ha.le]
  have hs : Real.sqrt (Real.Gamma (ν+1)) ≠ 0 := (Real.sqrt_pos.mpr hΓ).ne'
  have hs₂ := Real.sq_sqrt hΓ.le
  rw [show (1 / (4 * (N : ℝ))) = a / 4 by dsimp [a]; ring]
  field_simp [hΓ.ne', hs]
  rw [hs₂]
  calc
    _ = (x.val/4)^(ν/2) * (y.val/4)^(ν/2) * Real.Gamma (ν+1) *
        (a^(ν/2) * a^(ν/2) * a) *
        (Real.exp (-((x.val / 4) * a) / 2) * Real.exp (-((y.val / 4) * a) / 2)) := by ring_nf
    _ = _ := by
      rw [hE, hP]
      dsimp [a]
      ring_nf

/-- The degree-zero contribution vanishes uniformly on compact positive kernel domains. -/
theorem hardEdgeLaguerre_zero_term_tendsto (ν : ℝ) (hν : -1 < ν)
    {S : Set (Positive × Positive)} (hS : IsCompact S) :
    TendstoUniformlyOn (fun (N : ℕ) (p : Positive × Positive) => if hN : 0 < N then
      (1 / (4 * (N : ℝ))) * laguerreWavefunction ν 0 (hardEdgeLocation hN p.1) *
        laguerreWavefunction ν 0 (hardEdgeLocation hN p.2) else 0) (fun _ => 0) atTop S := by
  let c := fun p : Positive × Positive =>
    (((p.1.val / 4)^(ν/2) * (p.2.val / 4)^(ν/2)) / (4 * Real.Gamma (ν+1)))
  have hc₁ : Continuous (fun p : Positive × Positive => (p.1.val / 4)^(ν/2)) :=
    ((continuous_subtype_val.comp continuous_fst).div_const 4).rpow_const
      (fun p => Or.inl (div_pos p.1.property (by norm_num)).ne')
  have hc₂ : Continuous (fun p : Positive × Positive => (p.2.val / 4)^(ν/2)) :=
    ((continuous_subtype_val.comp continuous_snd).div_const 4).rpow_const
      (fun p => Or.inl (div_pos p.2.property (by norm_num)).ne')
  have hc : Continuous c := (hc₁.mul hc₂).div_const _
  obtain ⟨B, hB⟩ := hS.bddAbove_image hc.abs.continuousOn
  let C := max B 0 + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hν' : 0 < ν + 1 := by linarith
  have ht : Tendsto (fun N : ℕ => (1 / (N : ℝ))^(ν+1)) atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (ν+1) (Or.inr hν'.le)).tendsto.comp
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    simpa only [Function.comp_def, Real.zero_rpow hν'.ne'] using h
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    (tendsto_order.mp (ht.const_mul C)).2 ε (by simpa using hε)] with N hN hεN p hp
  rw [dite_eq_left hN, hardEdgeLaguerre_zero_term ν hν hN, Real.dist_eq, zero_sub, abs_neg]
  let e := Real.exp (-(p.1.val + p.2.val) / (8 * (N : ℝ)))
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hW : 0 ≤ (1 / (N : ℝ))^(ν+1) := Real.rpow_nonneg (by positivity) _
  have he₀ : 0 ≤ e := (Real.exp_pos _).le
  have he₁ : e ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (add_nonneg p.1.property.le p.2.property.le))
      (by positivity))
  have hcp : |c p| ≤ C := (hB (mem_image_of_mem _ hp)).trans (by dsimp [C]; linarith [le_max_left B 0])
  calc
    |c p * (1 / (N : ℝ))^(ν+1) * e| ≤ |c p| * (1 / (N : ℝ))^(ν+1) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hW, abs_of_nonneg he₀]
      exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) hW) he₁
    _ ≤ C * (1 / (N : ℝ))^(ν+1) := mul_le_mul_of_nonneg_right hcp hW
    _ < ε := hεN

end InverseWishart
