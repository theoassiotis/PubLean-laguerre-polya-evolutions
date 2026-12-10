module

public import GLNSpde.Finite.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Drift in increasing logarithmic coordinates for equation (7) of
arXiv:2605.06429v1. Centering the pair interaction exposes its dissipativity
on each ordered chamber. The value declared at a zero gap is auxiliary. -/

@[expose] public section

open scoped BigOperators

namespace GLNSpde

open Draft

/-- The logarithmic form of the finite particle drift, including the unit
quadratic-variation correction when taking a logarithm. -/
noncomputable def glLogParticleDrift (θ : ℝ) {n : ℕ} (z : Fin n → ℝ) (i : Fin n) : ℝ :=
  (θ - 1) / 2 + ∑ j ∈ Finset.univ.erase i, (Real.exp (z i - z j) - 1)⁻¹

/-- The Itô correction is exactly (1/2), with no further time change
between equation (7) and its logarithmic form. -/
theorem glFiniteDrift_exp_div (θ : ℝ) {n : ℕ} (z : Fin n → ℝ) (i : Fin n) :
    glFiniteDrift θ (fun j => Real.exp (z j)) i / Real.exp (z i) - 1 / 2 =
      glLogParticleDrift θ z i := by
  have hi : Real.exp (z i) ≠ 0 := Real.exp_ne_zero _
  unfold glFiniteDrift finiteInteraction glLogParticleDrift
  simp only [add_zero, add_div, Finset.sum_div, mul_div_cancel_right₀ _ hi]
  have hp (j : Fin n) :
      Real.exp (z i) * Real.exp (z j) / (Real.exp (z i) - Real.exp (z j)) / Real.exp (z i) =
        (Real.exp (z i - z j) - 1)⁻¹ := by
    rw [Real.exp_sub, div_sub_one (Real.exp_ne_zero _), inv_div]
    rw [div_div, mul_comm (Real.exp (z i) - Real.exp (z j)), ← div_div,
      mul_div_cancel_left₀ _ hi]
  simp_rw [hp]
  ring

/-- The correction to the common log Brownian drift is the coordinate
logarithmic gradient prescribed by the exponentiated Vandermonde. -/
theorem glLogParticleDrift_eq_DoobCorrection (θ : ℝ) {n : ℕ} (z : Fin n → ℝ)
    (hz : Function.Injective z) (i : Fin n) :
    glLogParticleDrift θ z i =
      glLogDrift θ n +
        ∑ j ∈ Finset.univ.erase i, Real.exp (z i) / (Real.exp (z i) - Real.exp (z j)) := by
  have hi : Real.exp (z i) ≠ 0 := Real.exp_ne_zero _
  have hfin := glFiniteDrift_eq_DoobCorrection θ (fun j => Real.exp (z j))
    (Real.exp_injective.comp hz) i
  rw [← glFiniteDrift_exp_div θ z i,
    hfin,
    add_div, mul_div_cancel_right₀ _ hi, pow_two,
    mul_assoc, mul_div_cancel_left₀ _ hi, glLogDrift_eq, Finset.mul_sum]
  simp only [div_eq_mul_inv]
  ring

noncomputable def centeredLogInteraction (u : ℝ) : ℝ :=
  if u = 0 then 0 else (Real.exp u - 1)⁻¹ + 1 / 2

@[simp] theorem centeredLogInteraction_zero : centeredLogInteraction 0 = 0 := by
  simp [centeredLogInteraction]

theorem centeredLogInteraction_neg (u : ℝ) :
    centeredLogInteraction (-u) = -centeredLogInteraction u := by
  by_cases hu : u = 0
  · subst u
    simp
  have he : Real.exp u - 1 ≠ 0 := by
    intro h
    apply hu
    apply Real.exp_injective
    rw [Real.exp_zero]
    linarith
  have hneg : -u ≠ 0 := neg_ne_zero.mpr hu
  rw [centeredLogInteraction, ite_eq_right hneg, centeredLogInteraction, ite_eq_right hu,
    Real.exp_neg]
  rw [show (Real.exp u)⁻¹ - 1 = (1 - Real.exp u) / Real.exp u by
    rw [sub_div, div_self (Real.exp_ne_zero _)]; simp]
  rw [inv_div]
  have hsub : 1 - Real.exp u ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp he).symm
  field_simp [he, hsub]
  ring

theorem centeredLogInteraction_antitone_pos :
    AntitoneOn centeredLogInteraction (Set.Ioi 0) := by
  intro u hu v hv huv
  have h₁ : 0 < Real.exp u - 1 := sub_pos.mpr ((Real.one_lt_exp_iff).mpr hu)
  rw [centeredLogInteraction, ite_eq_right hv.ne', centeredLogInteraction, ite_eq_right hu.ne']
  exact add_le_add_left
    (inv_anti₀ h₁ (sub_le_sub_right (Real.exp_le_exp.mpr huv) 1)) _

theorem centeredLogInteraction_antitone_neg :
    AntitoneOn centeredLogInteraction (Set.Iio 0) := by
  intro u hu v hv huv
  have hu' : 0 < -u := neg_pos.mpr hu
  have hv' : 0 < -v := neg_pos.mpr hv
  have h := centeredLogInteraction_antitone_pos hv' hu' (neg_le_neg huv)
  rw [centeredLogInteraction_neg, centeredLogInteraction_neg] at h
  exact neg_le_neg_iff.mp h

theorem glLogParticleDrift_centered (θ : ℝ) {n : ℕ} (z : Fin n → ℝ)
    (hz : Function.Injective z) (i : Fin n) :
    glLogParticleDrift θ z i =
      (θ - (n : ℝ)) / 2 + ∑ j, centeredLogInteraction (z i - z j) := by
  have hi : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
  have hs := Finset.sum_erase_add Finset.univ (fun j => centeredLogInteraction (z i - z j)) hi
  simp only [sub_self, centeredLogInteraction_zero, add_zero] at hs
  have hp (j : Fin n) (hj : j ∈ Finset.univ.erase i) :
      centeredLogInteraction (z i - z j) = (Real.exp (z i - z j) - 1)⁻¹ + 1 / 2 := by
    rw [centeredLogInteraction, ite_eq_right]
    exact sub_ne_zero.mpr (fun he => (Finset.mem_erase.mp hj).1 (hz he).symm)
  have hcard : ((Finset.univ.erase i).card : ℝ) = (n : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem hi, Finset.card_univ, Fintype.card_fin, Nat.cast_sub]
    · norm_num
    · exact Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt i.isLt)
  unfold glLogParticleDrift
  rw [← hs, Finset.sum_congr rfl hp, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
  ring

/-- The interaction is dissipative for two ordered simple rows. This is
the algebra behind contraction for paths driven by the same additive noise. -/
theorem glLogParticleDrift_dissipative (θ : ℝ) {n : ℕ} (x y : Fin n → ℝ)
    (hx : StrictMono x) (hy : StrictMono y) :
    ∑ i, (x i - y i) * (glLogParticleDrift θ x i - glLogParticleDrift θ y i) ≤ 0 := by
  let d : Fin n → ℝ := fun i => x i - y i
  let a : Fin n → Fin n → ℝ := fun i j =>
    centeredLogInteraction (x i - x j) - centeredLogInteraction (y i - y j)
  have hant (i j : Fin n) : a j i = -a i j := by
    dsimp [a]
    rw [show x j - x i = -(x i - x j) by ring,
      show y j - y i = -(y i - y j) by ring, centeredLogInteraction_neg, centeredLogInteraction_neg]
    ring
  have he (i : Fin n) :
      glLogParticleDrift θ x i - glLogParticleDrift θ y i = ∑ j, a i j := by
    rw [glLogParticleDrift_centered θ x hx.injective, glLogParticleDrift_centered θ y hy.injective,
      add_sub_add_left_eq_sub, Finset.sum_sub_distrib]
  change ∑ i, d i * (glLogParticleDrift θ x i - glLogParticleDrift θ y i) ≤ 0
  simp_rw [he, Finset.mul_sum]
  have hswap : (∑ i, ∑ j, d j * a i j) = -(∑ i, ∑ j, d i * a i j) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [hant, mul_neg]
  have hp (i j : Fin n) : (d i - d j) * a i j ≤ 0 := by
    have hcalc : d i - d j = (x i - x j) - (y i - y j) := by dsimp [d]; ring
    rw [hcalc]
    dsimp [a]
    rcases lt_trichotomy i j with hij | rfl | hji
    · have h (u v : ℝ) (hu : u < 0) (hv : v < 0) :
          (u - v) * (centeredLogInteraction u - centeredLogInteraction v) ≤ 0 := by
        rcases le_total u v with huv | hvu
        · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr huv)
            (sub_nonneg.mpr (centeredLogInteraction_antitone_neg hu hv huv))
        · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hvu)
            (sub_nonpos.mpr (centeredLogInteraction_antitone_neg hv hu hvu))
      exact h _ _ (sub_neg.mpr (hx hij)) (sub_neg.mpr (hy hij))
    · simp
    · have h (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
          (u - v) * (centeredLogInteraction u - centeredLogInteraction v) ≤ 0 := by
        rcases le_total u v with huv | hvu
        · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr huv)
            (sub_nonneg.mpr (centeredLogInteraction_antitone_pos hu hv huv))
        · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hvu)
            (sub_nonpos.mpr (centeredLogInteraction_antitone_pos hv hu hvu))
      exact h _ _ (sub_pos.mpr (hx hji)) (sub_pos.mpr (hy hji))
  have hh : ∑ i, ∑ j, (d i - d j) * a i j ≤ 0 :=
    Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => hp i j
  simp only [sub_mul, Finset.sum_sub_distrib, hswap] at hh
  linarith

end GLNSpde
