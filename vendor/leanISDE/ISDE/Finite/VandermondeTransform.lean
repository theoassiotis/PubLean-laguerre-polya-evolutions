import ISDE.Finite.GeneratorVandermonde
import ISDE.WeakSolution

/-! Logarithmic derivatives of the positive Vandermonde and the
differential Doob transform in Proposition 3.7 of arXiv:2408.00717v2.
The identities apply on the simple-spectrum locus. -/

open Finset
open scoped BigOperators ContDiff

namespace ISDE.Finite

open ISDE.Approximation

private def orderedPairs (N : ℕ) : Finset (Fin N × Fin N) :=
  univ.filter fun p => p.1 < p.2

private theorem mem_orderedPairs {N : ℕ} (p : Fin N × Fin N) :
    p ∈ orderedPairs N ↔ p.1 < p.2 := by simp [orderedPairs]

private theorem descendingVandermonde_eq_pairProduct {N : ℕ} (x : Fin N → ℝ) :
    descendingVandermonde x = ∏ p ∈ orderedPairs N, (x p.1 - x p.2) := by
  rw [descendingVandermonde_eq_product, orderedPairs, Finset.prod_filter, Fintype.prod_prod_type]
  congr 1
  funext i
  have hi : Finset.Ioi i = univ.filter (fun j => i < j) := by ext j; simp
  rw [hi, Finset.prod_filter]

theorem descendingVandermonde_pos {N : ℕ} {x : Fin N → ℝ} (hx : StrictAnti x) :
    0 < descendingVandermonde x := by
  rw [descendingVandermonde_eq_pairProduct]
  exact Finset.prod_pos fun p hp => sub_pos.mpr (hx ((mem_orderedPairs p).mp hp))

private theorem hasDerivAt_update_coordinate {N : ℕ} (x : Fin N → ℝ) (i j : Fin N) :
    HasDerivAt (fun t : ℝ => Function.update x i t j) (if j = i then 1 else 0) (x i) := by
  by_cases h : j = i
  · subst j
    simpa only [Function.update_self, if_true] using hasDerivAt_id' (x i)
  · simpa only [Function.update_of_ne h, ite_eq_right h] using hasDerivAt_const (x i) (x j)

private noncomputable def pairLogDerivative {N : ℕ} (x : Fin N → ℝ) (i : Fin N) (p : Fin N × Fin N) : ℝ :=
  ((if p.1 = i then 1 else 0) - (if p.2 = i then 1 else 0)) / (x p.1 - x p.2)

private theorem sum_pairLogDerivative {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    ∑ p ∈ orderedPairs N, pairLogDerivative x i p = ∑ j ∈ univ.erase i, (x i - x j)⁻¹ := by
  let s := (orderedPairs N).filter (fun p => p.1 = i ∨ p.2 = i)
  have hcut : (∑ p ∈ s, pairLogDerivative x i p) =
      ∑ p ∈ orderedPairs N, pairLogDerivative x i p := by
    dsimp only [s]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases hi : p.1 = i ∨ p.2 = i
    · rw [ite_eq_left hi]
    · obtain ⟨h₁,h₂⟩ := not_or.mp hi
      simp [pairLogDerivative, h₁, h₂]
  rw [← hcut]
  let F (j : Fin N) := (min i j, max i j)
  let G (p : Fin N × Fin N) := if p.1 = i then p.2 else p.1
  have hmem (p : Fin N × Fin N) : p ∈ s ↔ p.1 < p.2 ∧ (p.1 = i ∨ p.2 = i) := by
    simp [s, mem_orderedPairs]
  have hF (j : Fin N) (hj : j ∈ univ.erase i) : F j ∈ s := by
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with h | h
    · simp [F, min_eq_right h.le, max_eq_left h.le, hmem, h]
    · simp [F, min_eq_left h.le, max_eq_right h.le, hmem, h]
  have hG (p : Fin N × Fin N) (hp : p ∈ s) : G p ∈ univ.erase i := by
    obtain ⟨h₁,h₂⟩ := (hmem p).mp hp
    by_cases he : p.1 = i
    · simp [G, he, (ne_of_gt (he ▸ h₁))]
    · simp [G, he]
  symm
  refine Finset.sum_nbij' F G hF hG ?_ ?_ ?_
  · intro j hj
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with h | h
    · simp [F, G, min_eq_right h.le, max_eq_left h.le, h.ne]
    · simp [F, G, min_eq_left h.le, max_eq_right h.le]
  · rintro ⟨a,b⟩ hp
    obtain ⟨hab, hp'⟩ := (hmem (a,b)).mp hp
    change a < b at hab
    change a = i ∨ b = i at hp'
    rcases hp' with rfl | rfl
    · simp [F, G, min_eq_left hab.le, max_eq_right hab.le]
    · simp [F, G, min_eq_right hab.le, max_eq_left hab.le, hab.ne]
  · intro j hj
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with h | h
    · simp only [F, min_eq_right h.le, max_eq_left h.le, pairLogDerivative,
        ite_eq_right h.ne, ite_eq_left rfl, zero_sub]
      rw [show x j - x i = -(x i - x j) by ring, neg_div_neg_eq]
      exact (one_div _).symm
    · simp [F, min_eq_left h.le, max_eq_right h.le, pairLogDerivative, h.ne.symm, one_div]

/-- The exact coordinate derivative on rows with distinct coordinates. -/
theorem deriv_descendingVandermonde_coordinate {N : ℕ} (x : Fin N → ℝ)
    (hx : Function.Injective x) (i : Fin N) :
    deriv (fun t => descendingVandermonde (Function.update x i t)) (x i) =
      descendingVandermonde x * ∑ j ∈ univ.erase i, (x i - x j)⁻¹ := by
  let s := orderedPairs N
  let f (p : Fin N × Fin N) (t : ℝ) := Function.update x i t p.1 - Function.update x i t p.2
  let d (p : Fin N × Fin N) : ℝ := (if p.1 = i then 1 else 0) - (if p.2 = i then 1 else 0)
  have hf (p : Fin N × Fin N) (hp : p ∈ s) : HasDerivAt (f p) (d p) (x i) :=
    (hasDerivAt_update_coordinate x i p.1).sub (hasDerivAt_update_coordinate x i p.2)
  have hD := (HasDerivAt.fun_finsetProd hf).deriv
  have he : (fun t => descendingVandermonde (Function.update x i t)) = fun t => ∏ p ∈ s, f p t :=
    funext fun t => descendingVandermonde_eq_pairProduct (Function.update x i t)
  rw [he, hD, ← sum_pairLogDerivative, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hden : x p.1 - x p.2 ≠ 0 := sub_ne_zero.mpr
    (fun h => (ne_of_lt ((mem_orderedPairs p).mp hp)) (hx h))
  have hprod : (∏ q ∈ s.erase p, f q (x i)) = descendingVandermonde x / (x p.1-x p.2) := by
    apply (eq_div_iff hden).mpr
    simpa only [f, Function.update_eq_self, descendingVandermonde_eq_pairProduct] using
      (Finset.prod_erase_mul s (fun q => f q (x i)) hp)
  rw [hprod, smul_eq_mul]
  change (descendingVandermonde x / (x p.1-x p.2)) * d p =
    descendingVandermonde x * (d p / (x p.1-x p.2))
  ring

/-- The unscaled drift in equation (79). -/
noncomputable def unscaledInteractingDrift (η : ℝ) {N : ℕ} (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  -(η/2) * x i + 1/2 + ∑ j, ISDE.interaction x i j

/-- The independent drift plus the logarithmic Vandermonde correction
is exactly the unscaled interaction drift in (79). -/
theorem add_logVandermonde_eq_unscaledInteractingDrift (η : ℝ) {N : ℕ} (x : Fin N → ℝ)
    (hx : Function.Injective x) (i : Fin N) :
    ((1-η/2-(N : ℝ))*x i+1/2) + (x i)^2 * (∑ j ∈ univ.erase i, (x i-x j)⁻¹) =
      unscaledInteractingDrift η x i := by
  have hterm (j : Fin N) (hj : j ∈ univ.erase i) :
    x i ^ 2 * (x i-x j)⁻¹ = x i + ISDE.interaction x i j := by
    have hji := Finset.ne_of_mem_erase hj
    have hden : x i-x j ≠ 0 := sub_ne_zero.mpr fun hh => hji (hx hh).symm
    rw [ISDE.interaction, ite_eq_right hji, ← div_eq_mul_inv]
    field_simp
    ring
  have hn : 1 ≤ N := by have := i.isLt; omega
  have hsplit : (∑ j ∈ univ.erase i, ISDE.interaction x i j) = ∑ j, ISDE.interaction x i j := by
    have h := Finset.sum_erase_add univ (ISDE.interaction x i) (mem_univ i)
    simpa [ISDE.interaction] using h
  unfold unscaledInteractingDrift
  rw [Finset.mul_sum]
  have hsum := Finset.sum_congr (s₁ := univ.erase i) rfl hterm
  rw [hsum, Finset.sum_add_distrib, hsplit, Finset.sum_const, Finset.card_erase_of_mem (mem_univ i),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]
  ring

theorem contDiff_update_coordinate {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    ContDiff ℝ ∞ (fun t : ℝ => Function.update x i t) := by
  apply contDiff_pi.mpr
  intro j
  by_cases h : j = i
  · subst j
    simp only [Function.update_self]
    exact contDiff_id
  · simp only [Function.update_of_ne h]
    exact contDiff_const

private theorem scalarGenerator_mul (η : ℝ) (N : ℕ) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : ℝ) :
    scalarGenerator η N (fun y => f y * g y) x =
      f x * scalarGenerator η N g x + g x * scalarGenerator η N f x +
        x^2 * deriv f x * deriv g x := by
  have h1 := iteratedDeriv_fun_mul (n := 1) (x := x) (hf.contDiffAt.of_le (by simp : (1 : ℕ∞ω) ≤ ∞))
    (hg.contDiffAt.of_le (by simp : (1 : ℕ∞ω) ≤ ∞))
  have h2 := iteratedDeriv_fun_mul (n := 2) (x := x) (hf.contDiffAt.of_le (by simp : (2 : ℕ∞ω) ≤ ∞))
    (hg.contDiffAt.of_le (by simp : (2 : ℕ∞ω) ≤ ∞))
  unfold scalarGenerator
  rw [h1, h2]
  norm_num [Finset.sum_range_succ, iteratedDeriv_one]
  ring

private theorem independentGenerator_mul (η : ℝ) {N : ℕ}
    {f g : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Fin N → ℝ) :
    independentGenerator η (fun y => f y * g y) x =
      f x * independentGenerator η g x + g x * independentGenerator η f x +
        ∑ i, (x i)^2 * deriv (fun t => f (Function.update x i t)) (x i) *
          deriv (fun t => g (Function.update x i t)) (x i) := by
  have h (i : Fin N) := scalarGenerator_mul η N
    (hf.comp (contDiff_update_coordinate x i)) (hg.comp (contDiff_update_coordinate x i)) (x i)
  simp only [Function.comp_def, Function.update_eq_self] at h
  simp only [independentGenerator, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact h i

/-- The formal differential operator (79), on the unscaled coordinates. -/
noncomputable def unscaledInteractingGenerator (η : ℝ) {N : ℕ} (f : (Fin N → ℝ) → ℝ)
    (x : Fin N → ℝ) : ℝ :=
  ∑ i, (((x i)^2/2) * iteratedDeriv 2 (fun y => f (Function.update x i y)) (x i) +
    unscaledInteractingDrift η x i * deriv (fun y => f (Function.update x i y)) (x i))

/-- The differential identity behind the Doob transform. No process
identification or martingale assertion is used in this calculation. -/
theorem independentGenerator_vandermonde_mul (η : ℝ) {N : ℕ}
    {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (x : Fin N → ℝ)
    (hx : Function.Injective x) :
    independentGenerator η (fun y => descendingVandermonde y * f y) x =
      descendingVandermonde x * (unscaledInteractingGenerator η f x + vandermondeEigenvalue η N * f x) := by
  let d (i : Fin N) := deriv (fun t => f (Function.update x i t)) (x i)
  let S (i : Fin N) := ∑ j ∈ univ.erase i, (x i - x j)⁻¹
  have hL : unscaledInteractingGenerator η f x =
      independentGenerator η f x + ∑ i, (x i)^2 * S i * d i := by
    unfold unscaledInteractingGenerator independentGenerator
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← add_logVandermonde_eq_unscaledInteractingDrift η x hx i, scalarGenerator, iteratedDeriv_one]
    dsimp only [S, d]
    ring
  rw [independentGenerator_mul η contDiff_descendingVandermonde hf,
    independentGenerator_descendingVandermonde, hL]
  simp_rw [deriv_descendingVandermonde_coordinate x hx]
  have hsum : (∑ i, (x i)^2 * (descendingVandermonde x * S i) * d i) =
      descendingVandermonde x * (∑ i, (x i)^2 * S i * d i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hsum]
  ring

end ISDE.Finite
