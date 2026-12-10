module

public import GLNSpde.Draft.States
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-! Finite positive configurations approximate every enhanced positive
state, preserving the enhanced mass at each rank. -/

@[expose] public section

open Filter
open scoped BigOperators Topology

namespace GLNSpde

open Draft

/-- Enhanced mass remaining after truncation to rank `n + 1`. -/
noncomputable def positiveApproximationExcess (v : UpsilonPlus) (n : ℕ) : ℝ :=
  v.1.2 - ∑ i : Fin (n + 1), v.1.1 i.val

private theorem positiveApproximationExcess_nonneg (v : UpsilonPlus) (n : ℕ) :
    0 ≤ positiveApproximationExcess v n := by
  unfold positiveApproximationExcess
  apply sub_nonneg.mpr
  rw [Fin.sum_univ_eq_sum_range v.1.1]
  exact (v.2.2.1.sum_le_tsum _ (fun i _ => v.2.1.2 i)).trans v.2.2.2

/-- After the rank normalization, retain the leading coordinates and add
the same share of the remaining mass to each coordinate. -/
noncomputable def positiveApproximation (v : UpsilonPlus) (n : ℕ) : WPlus (n + 1) :=
  ⟨fun i => ((n + 1 : ℕ) : ℝ) * v.1.1 i.val + positiveApproximationExcess v n, by
    constructor
    · intro i j hij
      exact add_le_add_left (mul_le_mul_of_nonneg_left (v.2.1.1 hij) (by positivity)) _
    · intro i
      exact add_nonneg (mul_nonneg (by positivity) (v.2.1.2 i.val))
        (positiveApproximationExcess_nonneg v n)⟩

private theorem scaled_positiveApproximation (v : UpsilonPlus) (n : ℕ) (i : Fin (n + 1)) :
    scaledRow (positiveApproximation v n).val i =
      v.1.1 i.val + positiveApproximationExcess v n / ((n + 1 : ℕ) : ℝ) := by
  change (((n + 1 : ℕ) : ℝ) * v.1.1 i.val + positiveApproximationExcess v n) /
    ((n + 1 : ℕ) : ℝ) = _
  rw [add_div, mul_div_cancel_left₀ _ (by positivity)]

theorem sum_scaled_positiveApproximation (v : UpsilonPlus) (n : ℕ) :
    (∑ i, scaledRow (positiveApproximation v n).val i) = v.1.2 := by
  simp_rw [scaled_positiveApproximation]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel₀ _ (by positivity)]
  unfold positiveApproximationExcess
  ring

/-- The approximation converges in the actual coordinate-plus-mass product
topology used in the finite-to-boundary hypothesis. -/
theorem tendsto_positiveApproximation (v : UpsilonPlus) :
    Tendsto (fun n => positiveEmbedding (positiveApproximation v n).val) atTop (𝓝 v.val) := by
  have hm : Tendsto (fun n => ∑ i, scaledRow (positiveApproximation v n).val i)
      atTop (𝓝 v.1.2) := by simp_rw [sum_scaled_positiveApproximation]; exact tendsto_const_nhds
  have hsmall : Tendsto (fun n => positiveApproximationExcess v n / ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 0) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat v.1.2).comp (tendsto_add_atTop_nat 1)
    apply squeeze_zero (fun n => div_nonneg (positiveApproximationExcess_nonneg v n) (by positivity)) _ h
    intro n
    exact div_le_div_of_nonneg_right
      (sub_le_self _ (Finset.sum_nonneg (fun i _ => v.2.1.2 i.val))) (by positivity)
  have hr : Tendsto (fun n => zeroPad (scaledRow (positiveApproximation v n).val))
      atTop (𝓝 v.1.1) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have h := hsmall.const_add (v.1.1 i)
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop i] with n hn
    rw [zeroPad, dite_eq_left (Nat.lt_succ_of_le hn), scaled_positiveApproximation]
  exact hr.prodMk_nhds hm

end GLNSpde
