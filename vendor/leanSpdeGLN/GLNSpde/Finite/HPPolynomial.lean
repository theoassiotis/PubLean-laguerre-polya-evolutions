module

public import GLNSpde.Finite.RiderValkoPolynomial
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring





@[expose] public section

open scoped BigOperators

namespace GLNSpde

open Draft

variable {n : ℕ}

private theorem hp_hasDerivAt_product (x : Fin n → ℝ) (s : Finset (Fin n)) (z : ℂ) :
    HasDerivAt (fun w : ℂ => ∏ i ∈ s, (1 - w * (x i : ℂ)))
      (∑ i ∈ s, -(x i : ℂ) * (∏ j ∈ s.erase i, (1 - z * (x j : ℂ)))) z := by
  have h (i : Fin n) : HasDerivAt (fun w : ℂ => 1 - w * (x i : ℂ)) (-(x i : ℂ)) z := by
    simpa using (hasDerivAt_const z (1 : ℂ)).fun_sub ((hasDerivAt_id z).mul_const (x i : ℂ))
  simpa only [smul_eq_mul, mul_comm] using HasDerivAt.fun_finsetProd (u := s) (fun i _ => h i)

private theorem hp_sum_erase_product (x : Fin n → ℝ) (s : Finset (Fin n)) (z : ℂ) :
    (∑ i ∈ s, ∏ j ∈ s.erase i, (1 - z * (x j : ℂ))) =
      (s.card : ℂ) * (∏ i ∈ s, (1 - z * (x i : ℂ))) -
        z * deriv (fun w : ℂ => ∏ i ∈ s, (1 - w * (x i : ℂ))) z := by
  have h (i : Fin n) (hi : i ∈ s) :
      (∏ j ∈ s, (1 - z * (x j : ℂ))) =
        (∏ j ∈ s.erase i, (1 - z * (x j : ℂ))) +
          z * (-(x i : ℂ) * (∏ j ∈ s.erase i, (1 - z * (x j : ℂ)))) := by
    rw [← Finset.mul_prod_erase s (fun j => 1 - z * (x j : ℂ)) hi]
    ring
  have he := Finset.sum_congr rfl (fun i hi => h i hi)
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at he
  rw [(hp_hasDerivAt_product x s z).deriv, he]
  ring

private theorem hp_sum_omitOne (x : Fin n → ℝ) (z : ℂ) :
    (∑ i, omitOne x i z) = (n : ℂ) * reversePolynomial x z - z * deriv (reversePolynomial x) z := by
  change (∑ i, ∏ j ∈ Finset.univ.erase i, (1 - z * (x j : ℂ))) =
    (n : ℂ) * (∏ i, (1 - z * (x i : ℂ))) -
      z * deriv (fun w : ℂ => ∏ i, (1 - w * (x i : ℂ))) z
  simpa only [Finset.card_univ, Fintype.card_fin] using hp_sum_erase_product x Finset.univ z

private theorem hp_hasDerivAt_omitOne (x : Fin n → ℝ) (i : Fin n) (z : ℂ) :
    HasDerivAt (omitOne x i) (∑ j ∈ Finset.univ.erase i, -(x j : ℂ) * omitTwo x i j z) z :=
  hp_hasDerivAt_product x (Finset.univ.erase i) z

private theorem hp_hasDerivAt_deriv (x : Fin n → ℝ) (z : ℂ) :
    HasDerivAt (deriv (reversePolynomial x)) (deriv₂ (reversePolynomial x) z) z := by
  have he : deriv (reversePolynomial x) = fun w => ∑ i, -(x i : ℂ) * omitOne x i w :=
    funext fun w => (hasDerivAt_reversePolynomial x w).deriv
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (hp_hasDerivAt_omitOne x i z).const_mul (-(x i : ℂ)))
  have hd : (∑ i, -(x i : ℂ) * ∑ j ∈ Finset.univ.erase i, -(x j : ℂ) * omitTwo x i j z) =
      deriv₂ (reversePolynomial x) z := by
    rw [deriv₂_reversePolynomial]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rwa [← he, hd] at h

/-- The unweighted ordered deleted-pair sum used after (65), expressed
without division by the polynomial or its individual factors. -/
theorem hp_sum_omitTwo (x : Fin n → ℝ) (z : ℂ) :
    (∑ i, ∑ j ∈ Finset.univ.erase i, omitTwo x i j z) =
      (n : ℂ) * ((n : ℂ) - 1) * reversePolynomial x z -
        2 * ((n : ℂ) - 1) * z * deriv (reversePolynomial x) z +
        z ^ 2 * deriv₂ (reversePolynomial x) z := by
  by_cases hn : n = 0
  · subst n
    rw [(hasDerivAt_reversePolynomial x z).deriv, deriv₂_reversePolynomial]
    simp
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  have hc : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by
    rw [Nat.cast_sub hnpos, Nat.cast_one]
  have hsum (i : Fin n) : (∑ j ∈ Finset.univ.erase i, omitTwo x i j z) =
      ((n : ℂ) - 1) * omitOne x i z - z * deriv (omitOne x i) z := by
    change (∑ j ∈ Finset.univ.erase i, ∏ k ∈ (Finset.univ.erase i).erase j, (1 - z * (x k : ℂ))) =
      ((n : ℂ) - 1) * (∏ j ∈ Finset.univ.erase i, (1 - z * (x j : ℂ))) -
        z * deriv (fun w : ℂ => ∏ j ∈ Finset.univ.erase i, (1 - w * (x j : ℂ))) z
    simpa only [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, hc] using hp_sum_erase_product x (Finset.univ.erase i) z
  have he : (fun w => ∑ i, omitOne x i w) =
      (fun w => (n : ℂ) * reversePolynomial x w - w * deriv (reversePolynomial x) w) :=
    funext (hp_sum_omitOne x)
  have hleft := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => hp_hasDerivAt_omitOne x i z)
  have hright := ((hasDerivAt_reversePolynomial x z).const_mul (n : ℂ)).fun_sub
    ((hasDerivAt_id z).fun_mul (hp_hasDerivAt_deriv x z))
  have hd : (∑ i, deriv (omitOne x i) z) =
      ((n : ℂ) - 1) * deriv (reversePolynomial x) z - z * deriv₂ (reversePolynomial x) z := by
    have hdl : deriv (fun w => ∑ i, omitOne x i w) z = ∑ i, deriv (omitOne x i) z := by
      rw [hleft.deriv]
      apply Finset.sum_congr rfl
      intro i _
      exact (hp_hasDerivAt_omitOne x i z).deriv.symm
    simp only [id_eq] at hright
    rw [← hdl, he, hright.deriv, ← (hasDerivAt_reversePolynomial x z).deriv]
    ring
  simp_rw [hsum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hp_sum_omitOne, hd]
  ring

private theorem hp_sum_distinct_swap (A : Fin n → Fin n → ℂ) :
    (∑ i, ∑ j ∈ Finset.univ.erase i, A j i) = ∑ i, ∑ j ∈ Finset.univ.erase i, A i j := by
  have erase_as_filter (i : Fin n) : Finset.univ.erase i = Finset.univ.filter (· ≠ i) := by
    ext j
    simp [Finset.mem_erase]
  simp_rw [erase_as_filter, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i = j
  · subst j
    rfl
  · simp [h, Ne.symm h]

private theorem hp_omitOne_sub (x : Fin n → ℝ) {i j : Fin n} (h : i ≠ j) (z : ℂ) :
    omitOne x i z - omitOne x j z = z * ((x i : ℂ) - (x j : ℂ)) * omitTwo x i j z := by
  have h₁ := Finset.mul_prod_erase (Finset.univ.erase i) (fun k => 1 - z * (x k : ℂ))
    (Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ j⟩)
  have h₂ := Finset.mul_prod_erase (Finset.univ.erase j) (fun k => 1 - z * (x k : ℂ))
    (Finset.mem_erase.mpr ⟨h, Finset.mem_univ i⟩)
  change (1 - z * (x j : ℂ)) * omitTwo x i j z = omitOne x i z at h₁
  change (1 - z * (x i : ℂ)) * omitTwo x j i z = omitOne x j z at h₂
  have hswap : omitTwo x j i z = omitTwo x i j z := by
    unfold omitTwo
    rw [Finset.erase_right_comm]
  rw [← h₁, ← h₂, hswap]
  ring

/-- The extra inverse-gap term in the Cauchy interaction is the unweighted
second deleted-factor sum, with the factor two from (65). -/
theorem hp_polynomial_inverseGap (x : Fin n → ℝ) (hx : Function.Injective x) (z : ℂ) :
    (∑ i, ∑ j ∈ Finset.univ.erase i,
      particleDerivative x i z * (2 / ((x i : ℂ) - (x j : ℂ)))) =
      -(z ^ 2) * (∑ i, ∑ j ∈ Finset.univ.erase i, omitTwo x i j z) := by
  let A (i j : Fin n) := particleDerivative x i z * (2 / ((x i : ℂ) - (x j : ℂ)))
  have hpair (i j : Fin n) (hij : i ≠ j) : A i j + A j i = -2 * z ^ 2 * omitTwo x i j z := by
    have hne : (x i : ℂ) - (x j : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (hx.ne hij))
    have hswap : (x j : ℂ) - (x i : ℂ) = -((x i : ℂ) - (x j : ℂ)) := by ring
    calc
      _ = -2 * z * (omitOne x i z - omitOne x j z) /
          ((x i : ℂ) - (x j : ℂ)) := by
        unfold A particleDerivative
        rw [hswap, div_neg]
        ring
      _ = _ := by rw [hp_omitOne_sub x hij z]; field_simp [hne]
  have hsum : (∑ i, ∑ j ∈ Finset.univ.erase i, (A i j + A j i)) =
      -2 * z ^ 2 * (∑ i, ∑ j ∈ Finset.univ.erase i, omitTwo x i j z) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    exact hpair i j (Finset.mem_erase.mp hj).1.symm
  simp_rw [Finset.sum_add_distrib] at hsum
  rw [hp_sum_distinct_swap A] at hsum
  change (∑ i, ∑ j ∈ Finset.univ.erase i, A i j) = _
  linear_combination hsum / 2

private theorem hp_scaled_drift_split (s : ℂ) (x : Fin n → ℝ) (i : Fin n) :
    (2 * (-s.re * x i + s.im / n) + 2 * finiteInteraction (1 / (n : ℝ) ^ 2) x i : ℝ) =
      2 * glFiniteDrift (-2 * s.re) x i + 2 * (s.im / n) +
        ∑ j ∈ Finset.univ.erase i, 2 / (n : ℝ) ^ 2 / (x i - x j) := by
  unfold glFiniteDrift finiteInteraction
  simp only [add_zero, add_div, Finset.sum_add_distrib, mul_add]
  have he : (2 : ℝ) * (∑ j ∈ Finset.univ.erase i, (1 / (n : ℝ) ^ 2) / (x i - x j)) =
      ∑ j ∈ Finset.univ.erase i, 2 / (n : ℝ) ^ 2 / (x i - x j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he]
  ring




theorem hp_finite_polynomial_drift (s : ℂ) (n : ℕ) (hn : n ≠ 0)
    (x : Fin n → ℝ) (hx : Function.Injective x) (z : ℂ) :
    (∑ i, particleDerivative x i z *
      ((2 * (-s.re * x i + s.im / n) +
        2 * finiteInteraction (1 / (n : ℝ) ^ 2) x i : ℝ) : ℂ)) =
      finiteHPDriftProposed n s (reversePolynomial x) z := by
  have hc : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hGL := finiteGLDriftIdentity_proved n (-2 * s.re) x hx z
  have hImm := riderValko_polynomial_immigration n hn x z
  have hGap := hp_polynomial_inverseGap x hx z
  have hsplit (i : Fin n) :
      ((2 * (-s.re * x i + s.im / n) +
        2 * finiteInteraction (1 / (n : ℝ) ^ 2) x i : ℝ) : ℂ) =
        (2 : ℂ) * (glFiniteDrift (-2 * s.re) x i : ℂ) +
          4 * (s.im : ℂ) * (1 / (2 * (n : ℂ))) +
          (1 / (n : ℂ) ^ 2) * ∑ j ∈ Finset.univ.erase i, 2 / ((x i : ℂ) - (x j : ℂ)) := by
    rw [hp_scaled_drift_split]
    push_cast
    rw [Finset.mul_sum]
    congr 1
    · field_simp [hc]
      ring
    · apply Finset.sum_congr rfl
      intro j _
      ring
  simp_rw [hsplit, mul_add, Finset.sum_add_distrib]
  have hImSum : (∑ i, particleDerivative x i z *
      (4 * (s.im : ℂ) * (1 / (2 * (n : ℂ))))) =
      4 * (s.im : ℂ) * (∑ i, particleDerivative x i z * (1 / (2 * (n : ℂ)))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hGapSum : (∑ i, particleDerivative x i z *
      ((1 / (n : ℂ) ^ 2) * ∑ j ∈ Finset.univ.erase i, 2 / ((x i : ℂ) - (x j : ℂ)))) =
      (1 / (n : ℂ) ^ 2) * ∑ i, ∑ j ∈ Finset.univ.erase i,
        particleDerivative x i z * (2 / ((x i : ℂ) - (x j : ℂ))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hGLSum : (∑ i, particleDerivative x i z *
      ((2 : ℂ) * (glFiniteDrift (-2 * s.re) x i : ℂ))) =
      2 * glDrift (-2 * s.re) (reversePolynomial x) z := by
    rw [← hGL, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hGLSum, hImSum, hImm, hGapSum, hGap, hp_sum_omitTwo]
  unfold finiteHPDriftProposed hpDrift glDrift
  push_cast
  field_simp [hc]
  ring

/-- The Cauchy bracket has scale two times the common GL/RV bracket and
an additive finite-rank correction outside the divided difference. This
holds also on the spectral diagonal and at repeated particle values. -/
theorem hp_finite_polynomial_covariation (x : Fin n → ℝ) (z w : ℂ) :
    (∑ i, particleDerivative x i z * particleDerivative x i w *
      (2 * ((x i : ℂ) ^ 2 + 1 / (n : ℂ) ^ 2))) =
      2 * covariationDensity (reversePolynomial x) z w + finiteHPBracketError x z w := by
  have h (i : Fin n) :
      particleDerivative x i z * particleDerivative x i w *
        (2 * ((x i : ℂ) ^ 2 + 1 / (n : ℂ) ^ 2)) =
        2 * (glMartingaleCoefficient x i z * glMartingaleCoefficient x i w) +
          (2 * z * w / (n : ℂ) ^ 2) * (omitOne x i z * omitOne x i w) := by
    unfold glMartingaleCoefficient particleDerivative
    ring
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [finiteGLCovariationIdentity_proved]
  rfl

private theorem hp_finiteInteraction_mul (c d : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    finiteInteraction (c ^ 2 * d) (fun j => c * x j) i = c * finiteInteraction d x i := by
  by_cases hc : c = 0
  · simp [hc, finiteInteraction]
  unfold finiteInteraction
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [show c * x i * (c * x j) + c ^ 2 * d = c * (c * (x i * x j + d)) by ring,
    ← mul_sub, mul_div_mul_left _ _ hc, mul_div_assoc]

/-- The literal finite drift from (14) becomes the drift in (65) after
rank division, including its inverse-square additive interaction. -/
theorem hpFiniteDrift_scaledRow (s : ℂ) (x : Fin n → ℝ) (i : Fin n) :
    (n : ℝ)⁻¹ * hpFiniteDrift s x i =
      2 * (-s.re * scaledRow x i + s.im / n) +
        2 * finiteInteraction (1 / (n : ℝ) ^ 2) (scaledRow x) i := by
  have he : scaledRow x = fun j => (n : ℝ)⁻¹ * x j :=
    funext (scaledRow_eq_inv_mul x)
  rw [he, show (1 / (n : ℝ) ^ 2) = (n : ℝ)⁻¹ ^ 2 * 1 by simp [one_div, inv_pow],
    hp_finiteInteraction_mul]
  unfold hpFiniteDrift
  rw [div_eq_mul_inv]
  ring

/-- Exact variance of the scaled real Cauchy noise, including rows of either sign. -/
theorem hpFiniteDiffusion_scaled_sq (x : Fin n → ℝ) (i : Fin n) :
    ((hpFiniteDiffusion x i / n : ℝ) : ℂ) ^ 2 =
      2 * ((scaledRow x i : ℂ) ^ 2 + 1 / (n : ℂ) ^ 2) := by
  have hs : hpFiniteDiffusion x i ^ 2 = 2 * (x i ^ 2 + 1) := by
    unfold hpFiniteDiffusion
    exact Real.sq_sqrt (by positivity)
  have hc : ((hpFiniteDiffusion x i : ℂ) ^ 2) = 2 * ((x i : ℂ) ^ 2 + 1) := by
    exact_mod_cast hs
  push_cast
  rw [div_pow, hc]
  unfold scaledRow
  push_cast
  rw [div_pow]
  ring

/-- The actual diffusion amplitude in (65) is the positive square root
obtained by dividing the finite Cauchy amplitude in (14) by the rank. -/
theorem hpFiniteDiffusion_scaled (x : Fin n → ℝ) (i : Fin n) :
    hpFiniteDiffusion x i / n =
      Real.sqrt (2 * (scaledRow x i ^ 2 + 1 / (n : ℝ) ^ 2)) := by
  have hs : (hpFiniteDiffusion x i / n) ^ 2 =
      2 * (scaledRow x i ^ 2 + 1 / (n : ℝ) ^ 2) := by
    apply Complex.ofReal_injective
    push_cast
    have hc := hpFiniteDiffusion_scaled_sq x i
    push_cast at hc
    exact hc
  have hl : 0 ≤ hpFiniteDiffusion x i / n :=
    div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  rw [← hs, Real.sqrt_sq_eq_abs, abs_of_nonneg hl]

/-- The bracket is the common-driver contraction for the actual scaled
noise of (14), with the correction in (64) added after the main bracket. -/
theorem hp_scaled_polynomial_covariation (x : Fin n → ℝ) (z w : ℂ) :
    (∑ i, (particleDerivative (scaledRow x) i z * ((hpFiniteDiffusion x i / n : ℝ) : ℂ)) *
      (particleDerivative (scaledRow x) i w * ((hpFiniteDiffusion x i / n : ℝ) : ℂ))) =
      2 * covariationDensity (reversePolynomial (scaledRow x)) z w +
        finiteHPBracketError (scaledRow x) z w := by
  rw [← hp_finite_polynomial_covariation]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hpFiniteDiffusion_scaled_sq]
  ring



theorem hp_scaled_polynomial_drift (s : ℂ) (n : ℕ) (hn : n ≠ 0)
    (x : Fin n → ℝ) (hx : Function.Injective x) (z : ℂ) :
    (∑ i, particleDerivative (scaledRow x) i z *
      (((n : ℝ)⁻¹ * hpFiniteDrift s x i : ℝ) : ℂ)) =
      finiteHPDriftProposed n s (reversePolynomial (scaledRow x)) z := by
  have hc : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hn)
  have hscaled : Function.Injective (scaledRow x) := by
    intro i j hij
    apply hx
    apply mul_left_cancel₀ hc
    simpa only [scaledRow_eq_inv_mul] using hij
  simp_rw [hpFiniteDrift_scaledRow]
  exact hp_finite_polynomial_drift s n hn (scaledRow x) hscaled z

/-- The diagonal Cauchy correction is an additive polynomial and generally
survives at `z = w`, as does the common real-driver quadratic variation. -/
theorem hp_finite_polynomial_covariation_diagonal (x : Fin n → ℝ) (z : ℂ) :
    (∑ i, particleDerivative x i z ^ 2 * (2 * ((x i : ℂ) ^ 2 + 1 / (n : ℂ) ^ 2))) =
      2 * z ^ 2 * (deriv (reversePolynomial x) z ^ 2 -
        reversePolynomial x z * deriv₂ (reversePolynomial x) z) +
      2 * z ^ 2 / (n : ℂ) ^ 2 * ∑ i, omitOne x i z ^ 2 := by
  simpa only [covariationDensity, ite_true, finiteHPBracketError, pow_two, mul_assoc]
    using hp_finite_polynomial_covariation x z z

end GLNSpde
