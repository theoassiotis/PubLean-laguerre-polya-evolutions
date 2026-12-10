module

public import GLNSpde.Finite.HPPolynomial
public import GLNSpde.Finite.PolynomialPath
public import GLNSpde.Entire.Covariation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! Vanishing of the finite Cauchy bracket correction in the entire-function
compact-open topology, including compact time and both spectral variables.
All identities hold through particle collisions and zero particle values. -/

@[expose] public section

open Filter
open scoped BigOperators Topology

namespace GLNSpde

open Draft

private theorem hp_omitOne_norm_le {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (z : ℂ) (hz : z.re = 0) :
    ‖omitOne x i z‖ ≤ ‖reversePolynomial x z‖ := by
  have hr : (1 - z * (x i : ℂ)).re = 1 := by simp [Complex.mul_re, hz]
  have hfactor : 1 ≤ ‖1 - z * (x i : ℂ)‖ := by
    have h := Complex.abs_re_le_norm (1 - z * (x i : ℂ))
    simpa only [hr, abs_one] using h
  rw [reversePolynomial_factor x i z, norm_mul]
  nlinarith [norm_nonneg (omitOne x i z)]

/-- An inverse-rank estimate for the additive Cauchy bracket error at
imaginary spectral points, including the diagonal. -/
theorem hp_bracketError_norm_le_imaginary {n : ℕ} (hn : n ≠ 0) (x : Fin n → ℝ)
    (z w : ℂ) (hz : z.re = 0) (hw : w.re = 0) :
    ‖finiteHPBracketError x z w‖ ≤
      2 * ‖z‖ * ‖w‖ / (n : ℝ) * ‖reversePolynomial x z‖ * ‖reversePolynomial x w‖ := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hs : ‖∑ i, omitOne x i z * omitOne x i w‖ ≤
      (n : ℝ) * (‖reversePolynomial x z‖ * ‖reversePolynomial x w‖) := by
    calc
      _ ≤ ∑ i, ‖omitOne x i z * omitOne x i w‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin n, (‖reversePolynomial x z‖ * ‖reversePolynomial x w‖) := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul]
        exact mul_le_mul (hp_omitOne_norm_le x i z hz) (hp_omitOne_norm_le x i w hw)
          (norm_nonneg _) (norm_nonneg _)
      _ = _ := by simp
  unfold finiteHPBracketError
  rw [norm_mul]
  have hc : ‖(2 : ℂ) * z * w / (n : ℂ) ^ 2‖ = 2 * ‖z‖ * ‖w‖ / (n : ℝ) ^ 2 := by
    simp [norm_pow]
  rw [hc]
  calc
    _ ≤ (2 * ‖z‖ * ‖w‖ / (n : ℝ) ^ 2) *
        ((n : ℝ) * (‖reversePolynomial x z‖ * ‖reversePolynomial x w‖)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by field_simp

/-- Uniform bounds on the two polynomial evaluations give vanishing of
the additive bracket correction as the finite rank tends to infinity. -/
theorem hp_bracketError_tendsto_zero_imaginary
    (x : (k : ℕ) → Fin (k + 1) → ℝ) (z w : ℂ) (hz : z.re = 0) (hw : w.re = 0)
    (C D : ℝ) (hC : 0 ≤ C) (_hD : 0 ≤ D)
    (hPz : ∀ k, ‖reversePolynomial (x k) z‖ ≤ C)
    (hPw : ∀ k, ‖reversePolynomial (x k) w‖ ≤ D) :
    Tendsto (fun k => finiteHPBracketError (x k) z w) atTop (𝓝 0) := by
  have hb (k : ℕ) : ‖finiteHPBracketError (x k) z w‖ ≤
      (2 * ‖z‖ * ‖w‖ * C * D) / ((k : ℝ) + 1) := by
    refine (hp_bracketError_norm_le_imaginary (Nat.succ_ne_zero k) (x k) z w hz hw).trans ?_
    push_cast
    calc
      _ ≤ (2 * ‖z‖ * ‖w‖ / ((k : ℝ) + 1)) * C * D := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (hPz k) (by positivity)
        · exact hPw k
        · exact norm_nonneg _
        · positivity
      _ = _ := by ring
  have ht : Tendsto (fun k : ℕ => (2 * ‖z‖ * ‖w‖ * C * D) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hb ht)

/-- The entire finite-rank correction can be recovered from the polynomial
and its first derivative, with the common bracket density. This identity
has no spectral denominators beyond the already extended common bracket. -/
theorem hp_sum_omitOne_mul {n : ℕ} (x : Fin n → ℝ) (z w : ℂ) :
    (∑ i, omitOne x i z * omitOne x i w) =
      (n : ℂ) * reversePolynomial x z * reversePolynomial x w -
        z * reversePolynomial x w * deriv (reversePolynomial x) z -
        w * reversePolynomial x z * deriv (reversePolynomial x) w +
          covariationDensity (reversePolynomial x) z w := by
  rw [← finiteGLCovariationIdentity_proved n x z w,
    (hasDerivAt_reversePolynomial x z).deriv, (hasDerivAt_reversePolynomial x w).deriv]
  have he : (n : ℂ) * reversePolynomial x z * reversePolynomial x w =
      ∑ _ : Fin n, reversePolynomial x z * reversePolynomial x w := by simp; ring
  rw [he, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [reversePolynomial_factor x i z, reversePolynomial_factor x i w]
  unfold glMartingaleCoefficient particleDerivative
  ring

/-- The finite correction, parametrized by inverse rank, is continuous
through inverse rank zero on the entire-function compact-open space. -/
noncomputable def hpBracketCorrection (u : ℝ) (f : Entire) (z w : ℂ) : ℂ :=
  2 * z * w * ((u : ℂ) * f.1 z * f.1 w + (u : ℂ) ^ 2 *
    (-z * f.1 w * deriv f.1 z - w * f.1 z * deriv f.1 w + covariationDensity f.1 z w))

theorem hp_bracketError_eq_correction {n : ℕ} (x : Fin n → ℝ) (z w : ℂ) :
    finiteHPBracketError x z w = hpBracketCorrection (1 / (n : ℝ)) (reversePolynomialEntire x) z w := by
  by_cases hn : n = 0
  · subst n
    simp [finiteHPBracketError, hpBracketCorrection]
  have hc : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  unfold finiteHPBracketError hpBracketCorrection
  rw [hp_sum_omitOne_mul]
  change _ = 2 * z * w * ((↑(1 / (n : ℝ)) : ℂ) * reversePolynomial x z * reversePolynomial x w +
    (↑(1 / (n : ℝ)) : ℂ) ^ 2 *
      (-z * reversePolynomial x w * deriv (reversePolynomial x) z -
        w * reversePolynomial x z * deriv (reversePolynomial x) w + covariationDensity (reversePolynomial x) z w))
  push_cast
  field_simp [hc]
  ring

theorem continuous_hpBracketCorrection :
    Continuous (fun p : (ℝ × Entire) × (ℂ × ℂ) => hpBracketCorrection p.1.1 p.1.2 p.2.1 p.2.2) := by
  have hf : Continuous (fun p : (ℝ × Entire) × (ℂ × ℂ) => p.1.2) := continuous_snd.comp continuous_fst
  have hz : Continuous (fun p : (ℝ × Entire) × (ℂ × ℂ) => p.2.1) := continuous_fst.comp continuous_snd
  have hw : Continuous (fun p : (ℝ × Entire) × (ℂ × ℂ) => p.2.2) := continuous_snd.comp continuous_snd
  have hFz := continuous_entire_eval.comp (hf.prodMk hz)
  have hFw := continuous_entire_eval.comp (hf.prodMk hw)
  have hDz := continuous_entire_eval.comp ((continuous_entireDeriv.comp hf).prodMk hz)
  have hDw := continuous_entire_eval.comp ((continuous_entireDeriv.comp hf).prodMk hw)
  have hK := continuous_covariationDensity_entire.comp (hf.prodMk (hz.prodMk hw))
  have hu : Continuous (fun p : (ℝ × Entire) × (ℂ × ℂ) => (p.1.1 : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_fst.comp continuous_fst)
  unfold hpBracketCorrection
  exact ((continuous_const.mul hz).mul hw).mul
    (((hu.mul hFz).mul hFw).add ((hu.pow 2).mul (((hz.neg.mul hFw).mul hDz).sub
      ((hw.mul hFz).mul hDw) |>.add hK)))

noncomputable def hpBracketCorrectionMap (u : ℝ) (f : Entire) : C(ℂ × ℂ, ℂ) :=
  ⟨fun q => hpBracketCorrection u f q.1 q.2,
    Continuous.comp (g := fun p : (ℝ × Entire) × (ℂ × ℂ) => hpBracketCorrection p.1.1 p.1.2 p.2.1 p.2.2)
      (f := fun q : ℂ × ℂ => ((u, f), q)) continuous_hpBracketCorrection
      (continuous_const.prodMk continuous_id)⟩

theorem continuous_hpBracketCorrectionMap :
    Continuous (fun p : ℝ × Entire => hpBracketCorrectionMap p.1 p.2) :=
  ContinuousMap.continuous_of_continuous_uncurry _ continuous_hpBracketCorrection

/-- Local uniform convergence of the finite polynomials gives local uniform
vanishing of the whole additive bracket correction, including every real
spectral value, polynomial zero and diagonal value. -/
theorem hp_bracketError_tendsto_zero_of_entire_convergence
    (x : (k : ℕ) → Fin (k + 1) → ℝ) (f : Entire)
    (hf : Tendsto (fun k => reversePolynomialEntire (x k)) atTop (𝓝 f)) :
    Tendsto (fun k : ℕ => hpBracketCorrectionMap (1 / ((k : ℝ) + 1)) (reversePolynomialEntire (x k)))
      atTop (𝓝 (0 : C(ℂ × ℂ, ℂ))) := by
  have hu : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h := (continuous_hpBracketCorrectionMap.tendsto (0, f)).comp (hu.prodMk_nhds hf)
  have hz : hpBracketCorrectionMap 0 f = 0 := by ext q; simp [hpBracketCorrectionMap, hpBracketCorrection]
  simpa only [hz, Function.comp_def] using h

/-- The actual additive correction as a continuous function of both
spectral variables, using the polynomial bridge proved above. -/
noncomputable def finiteHPBracketErrorMap {n : ℕ} (x : Fin n → ℝ) : C(ℂ × ℂ, ℂ) :=
  hpBracketCorrectionMap (1 / (n : ℝ)) (reversePolynomialEntire x)

theorem finiteHPBracketErrorMap_eval {n : ℕ} (x : Fin n → ℝ) (z w : ℂ) :
    finiteHPBracketErrorMap x (z, w) = finiteHPBracketError x z w :=
  (hp_bracketError_eq_correction x z w).symm

/-- The literal finite-rank bracket-error maps vanish under entire convergence. -/
theorem hp_actual_bracketError_tendsto_zero_of_entire_convergence
    (x : (k : ℕ) → Fin (k + 1) → ℝ) (f : Entire)
    (hf : Tendsto (fun k => reversePolynomialEntire (x k)) atTop (𝓝 f)) :
    Tendsto (fun k => finiteHPBracketErrorMap (x k)) atTop (𝓝 (0 : C(ℂ × ℂ, ℂ))) := by
  simpa only [finiteHPBracketErrorMap, Nat.cast_add, Nat.cast_one] using
    hp_bracketError_tendsto_zero_of_entire_convergence x f hf

noncomputable def hpBracketCorrectionPath (u : ℝ) (p : Path Entire) : Path C(ℂ × ℂ, ℂ) :=
  (⟨fun f : Entire => hpBracketCorrectionMap u f,
    continuous_hpBracketCorrectionMap.comp (continuous_const.prodMk continuous_id)⟩ :
      C(Entire, C(ℂ × ℂ, ℂ))).comp p

theorem continuous_hpBracketCorrectionPath :
    Continuous (fun q : ℝ × Path Entire => hpBracketCorrectionPath q.1 q.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun q : (ℝ × Path Entire) × Time => hpBracketCorrectionMap q.1.1 (q.1.2 q.2))
  exact continuous_hpBracketCorrectionMap.comp ((continuous_fst.comp continuous_fst).prodMk
    (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))

/-- Compact-time entire-path convergence makes the full finite Cauchy
bracket correction vanish in compact time and both compact spectral
variables. This includes the real axis and the spectral diagonal. -/
theorem hp_bracketError_path_tendsto_zero (p : ℕ → Path Entire) (f : Path Entire)
    (hf : Tendsto p atTop (𝓝 f)) :
    Tendsto (fun k : ℕ => hpBracketCorrectionPath (1 / ((k : ℝ) + 1)) (p k)) atTop
      (𝓝 (0 : Path C(ℂ × ℂ, ℂ))) := by
  have hu : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h := (continuous_hpBracketCorrectionPath.tendsto (0, f)).comp (hu.prodMk_nhds hf)
  have hz : hpBracketCorrectionPath 0 f = 0 := by
    ext t q
    simp [hpBracketCorrectionPath, hpBracketCorrectionMap, hpBracketCorrection]
  simpa only [hz, Function.comp_def] using h

end GLNSpde
