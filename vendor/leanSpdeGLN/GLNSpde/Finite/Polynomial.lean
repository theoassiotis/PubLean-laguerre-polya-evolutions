module

public import GLNSpde.Draft.FinitePolynomial
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Finite reverse-characteristic-polynomial identities from Proposition 2.17
of arXiv:2605.06429v1. -/

@[expose] public section

open scoped BigOperators

namespace GLNSpde

open Draft

variable {n : ℕ}

private theorem hasDerivAt_factor (a : ℝ) (z : ℂ) :
    HasDerivAt (fun w : ℂ => 1 - w * (a : ℂ)) (-(a : ℂ)) z := by
  simpa using (hasDerivAt_const z (1 : ℂ)).fun_sub ((hasDerivAt_id z).mul_const (a : ℂ))

private theorem hasDerivAt_factorProduct (x : Fin n → ℝ) (s : Finset (Fin n)) (z : ℂ) :
    HasDerivAt (fun w : ℂ => ∏ i ∈ s, (1 - w * (x i : ℂ)))
      (∑ i ∈ s, -(x i : ℂ) * (∏ j ∈ s.erase i, (1 - z * (x j : ℂ)))) z := by
  have h := HasDerivAt.fun_finsetProd (u := s) (fun i _ => hasDerivAt_factor (x i) z)
  simpa only [smul_eq_mul, mul_comm] using h

/-- A spectral derivative singles out one factor of the reverse polynomial. -/
theorem hasDerivAt_reversePolynomial (x : Fin n → ℝ) (z : ℂ) :
    HasDerivAt (reversePolynomial x) (∑ i, -(x i : ℂ) * omitOne x i z) z :=
  hasDerivAt_factorProduct x Finset.univ z

private theorem hasDerivAt_omitOne (x : Fin n → ℝ) (i : Fin n) (z : ℂ) :
    HasDerivAt (omitOne x i) (∑ j ∈ Finset.univ.erase i, -(x j : ℂ) * omitTwo x i j z) z :=
  hasDerivAt_factorProduct x (Finset.univ.erase i) z

/-- The two spectral derivatives select ordered pairs of distinct factors. -/
theorem deriv₂_reversePolynomial (x : Fin n → ℝ) (z : ℂ) :
    deriv₂ (reversePolynomial x) z =
      ∑ i, ∑ j ∈ Finset.univ.erase i, (x i : ℂ) * (x j : ℂ) * omitTwo x i j z := by
  unfold deriv₂
  rw [show deriv (reversePolynomial x) =
      (fun w => ∑ i, -(x i : ℂ) * omitOne x i w) from
    funext fun w => (hasDerivAt_reversePolynomial x w).deriv]
  rw [(HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (hasDerivAt_omitOne x i z).const_mul (-(x i : ℂ)))).deriv]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Reinsert one factor. The identity also holds at its zero. -/
theorem reversePolynomial_factor (x : Fin n → ℝ) (i : Fin n) (z : ℂ) :
    reversePolynomial x z = (1 - z * (x i : ℂ)) * omitOne x i z :=
  (Finset.mul_prod_erase Finset.univ (fun j => 1 - z * (x j : ℂ)) (Finset.mem_univ i)).symm

private theorem omitOne_factor (x : Fin n → ℝ) {i j : Fin n} (h : j ≠ i) (z : ℂ) :
    omitOne x i z = (1 - z * (x j : ℂ)) * omitTwo x i j z :=
  (Finset.mul_prod_erase (Finset.univ.erase i) (fun k => 1 - z * (x k : ℂ))
    (Finset.mem_erase.mpr ⟨h, Finset.mem_univ j⟩)).symm

private theorem omitTwo_swap (x : Fin n → ℝ) (i j : Fin n) (z : ℂ) :
    omitTwo x j i z = omitTwo x i j z := by
  unfold omitTwo
  rw [Finset.erase_right_comm]

private theorem omitOne_sub (x : Fin n → ℝ) {i j : Fin n} (h : j ≠ i) (z : ℂ) :
    omitOne x i z - omitOne x j z = z * ((x i : ℂ) - (x j : ℂ)) * omitTwo x i j z := by
  rw [omitOne_factor x h, omitOne_factor x h.symm, omitTwo_swap x i j z]
  ring

private theorem deriv_reversePolynomial_factor (x : Fin n → ℝ) (i : Fin n) (z : ℂ) :
    deriv (reversePolynomial x) z =
      -(x i : ℂ) * omitOne x i z + (1 - z * (x i : ℂ)) * deriv (omitOne x i) z := by
  rw [show reversePolynomial x = (fun w => (1 - w * (x i : ℂ)) * omitOne x i w)
    from funext (reversePolynomial_factor x i)]
  rw [((hasDerivAt_factor (x i) z).fun_mul (hasDerivAt_omitOne x i z)).deriv,
    (hasDerivAt_omitOne x i z).deriv]

private theorem deriv₂_reversePolynomial_omitOne (x : Fin n → ℝ) (z : ℂ) :
    deriv₂ (reversePolynomial x) z = ∑ i, -(x i : ℂ) * deriv (omitOne x i) z := by
  rw [deriv₂_reversePolynomial]
  apply Finset.sum_congr rfl
  intro i _
  rw [(hasDerivAt_omitOne x i z).deriv, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem reversePolynomial_wronskian (x : Fin n → ℝ) (z w : ℂ) :
    reversePolynomial x z * deriv (reversePolynomial x) w -
        reversePolynomial x w * deriv (reversePolynomial x) z =
      ∑ i, (z - w) * ((x i : ℂ) ^ 2 * omitOne x i z * omitOne x i w) := by
  rw [(hasDerivAt_reversePolynomial x w).deriv, (hasDerivAt_reversePolynomial x z).deriv,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [reversePolynomial_factor x i z, reversePolynomial_factor x i w]
  ring

private theorem reversePolynomial_diagonal (x : Fin n → ℝ) (z : ℂ) :
    deriv (reversePolynomial x) z ^ 2 -
        reversePolynomial x z * deriv₂ (reversePolynomial x) z =
      ∑ i, (x i : ℂ) ^ 2 * omitOne x i z ^ 2 := by
  rw [pow_two, deriv₂_reversePolynomial_omitOne, (hasDerivAt_reversePolynomial x z).deriv,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [reversePolynomial_factor x i z, ← (hasDerivAt_reversePolynomial x z).deriv,
    deriv_reversePolynomial_factor]
  ring

/-- The bracket in (10)–(11) is bilinear in the common real Brownian drivers.
This polynomial identity includes the spectral diagonal, with no distinct-particle
or nonzero-evaluation hypothesis. -/
theorem finiteGLCovariationIdentity_proved : finiteGLCovariationIdentity := by
  intro n x z w
  by_cases h : z = w
  · subst w
    rw [covariationDensity, ite_eq_left rfl, reversePolynomial_diagonal, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold glMartingaleCoefficient particleDerivative
    ring
  · rw [covariationDensity, ite_eq_right h, reversePolynomial_wronskian, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold glMartingaleCoefficient particleDerivative
    field_simp [sub_ne_zero.mpr h]

private theorem sum_distinct_swap (A : Fin n → Fin n → ℂ) :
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

private theorem interaction_pair (x : Fin n → ℝ) (z : ℂ) {i j : Fin n} (h : j ≠ i)
    (hzero : x i = x j → x i = 0) :
    particleDerivative x i z * ((x i : ℂ) * (x j : ℂ) / ((x i : ℂ) - (x j : ℂ))) +
        particleDerivative x j z * ((x j : ℂ) * (x i : ℂ) / ((x j : ℂ) - (x i : ℂ))) =
      -(z ^ 2) * ((x i : ℂ) * (x j : ℂ) * omitTwo x i j z) := by
  by_cases heq : x i = x j
  · simp [hzero heq]
  have hne : (x i : ℂ) - (x j : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast heq)
  have hswap : (x j : ℂ) - (x i : ℂ) = -((x i : ℂ) - (x j : ℂ)) := by ring
  calc
    _ = -z * (omitOne x i z - omitOne x j z) *
        ((x i : ℂ) * (x j : ℂ) / ((x i : ℂ) - (x j : ℂ))) := by
      rw [hswap, div_neg]
      unfold particleDerivative
      ring
    _ = _ := by rw [omitOne_sub x h z]; field_simp [hne]

private theorem sum_interaction (x : Fin n → ℝ) (z : ℂ)
    (hzero : ∀ i j, i ≠ j → x i = x j → x i = 0) :
    (∑ i, ∑ j ∈ Finset.univ.erase i, particleDerivative x i z *
      ((x i : ℂ) * (x j : ℂ) / ((x i : ℂ) - (x j : ℂ)))) =
      -(z ^ 2) / 2 * deriv₂ (reversePolynomial x) z := by
  let A (i j : Fin n) :=
    particleDerivative x i z * ((x i : ℂ) * (x j : ℂ) / ((x i : ℂ) - (x j : ℂ)))
  change (∑ i, ∑ j ∈ Finset.univ.erase i, A i j) = _
  have hpair :
      (∑ i, ∑ j ∈ Finset.univ.erase i, (A i j + A j i)) =
        -(z ^ 2) * deriv₂ (reversePolynomial x) z := by
    rw [deriv₂_reversePolynomial, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have h := (Finset.mem_erase.mp hj).1
    exact interaction_pair x z h (hzero i j h.symm)
  simp_rw [Finset.sum_add_distrib] at hpair
  rw [sum_distinct_swap A] at hpair
  linear_combination hpair / 2

/-- The drift formula extends to rows with repeated zeros, as required for
closed-chamber paths with a zero tail. Nonzero particles must be distinct. -/
theorem finiteGLDriftIdentity_of_nonzero_distinct (θ : ℝ) (x : Fin n → ℝ)
    (hzero : ∀ i j, i ≠ j → x i = x j → x i = 0) (z : ℂ) :
    (∑ i, particleDerivative x i z * (glFiniteDrift θ x i : ℂ)) =
      glDrift θ (reversePolynomial x) z := by
  classical
  have cast_drift (i : Fin n) :
      (glFiniteDrift θ x i : ℂ) = (θ : ℂ) / 2 * (x i : ℂ) +
        ∑ j ∈ Finset.univ.erase i, (x i : ℂ) * (x j : ℂ) / ((x i : ℂ) - (x j : ℂ)) := by
    unfold glFiniteDrift finiteInteraction
    push_cast
    simp only [add_zero]
  have hlinear :
      (∑ i, particleDerivative x i z * ((θ : ℂ) / 2 * (x i : ℂ))) =
        (θ : ℂ) / 2 * z * deriv (reversePolynomial x) z := by
    rw [(hasDerivAt_reversePolynomial x z).deriv, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold particleDerivative
    ring
  simp_rw [cast_drift, mul_add, Finset.sum_add_distrib]
  rw [hlinear]
  simp_rw [Finset.mul_sum]
  rw [sum_interaction x z hzero]
  unfold glDrift
  ring



theorem finiteGLDriftIdentity_proved : finiteGLDriftIdentity := by
  intro n θ x hx z
  exact finiteGLDriftIdentity_of_nonzero_distinct θ x
    (fun _ _ h heq => (h (hx heq)).elim) z

/-- Equation (7) is homogeneous of degree one, also for totalized collision
terms and zero coordinates. Thus division by the rank preserves its coefficients. -/
theorem glFiniteDrift_mul (θ c : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    glFiniteDrift θ (fun j => c * x j) i = c * glFiniteDrift θ x i := by
  by_cases hc : c = 0
  · simp [hc, glFiniteDrift, finiteInteraction]
  unfold glFiniteDrift finiteInteraction
  simp only [add_zero, mul_add]
  congr 1
  · ring
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [show c * x i * (c * x j) = c * (c * (x i * x j)) by ring,
    ← mul_sub, mul_div_mul_left _ _ hc, mul_div_assoc]

end GLNSpde
