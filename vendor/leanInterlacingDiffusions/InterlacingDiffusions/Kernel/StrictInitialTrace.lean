module

public import InterlacingDiffusions.Kernel.StrictInitialOffDiagonal
public import InterlacingDiffusions.Analysis.BlockAbsoluteEnvelope
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic

/-! A noncircular initial-trace reduction on the strict starting carrier:
the only non-diagonal terms are uniformly bounded by a separated entry. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Matrix
open scoped BigOperators Topology

namespace InterlacingDiffusions

/-- The actual signed compact test differs from its identity-permutation
product by the off-diagonal scalar bounds, integrated against `|f|`. -/
theorem abs_signed_det_action_sub_diagonal_le
    {A K : Type*} [MeasurableSpace A] [Fintype K] [LinearOrder K]
    (μ : Measure A) (z : K → ℝ) (w : A → K → ℝ) (hw : ∀ q, Monotone (w q))
    (δ : ℝ) (hGap : ∀ i j, i < j → 2 * δ < z j - z i)
    (M : A → Matrix K K ℝ) (f : A → ℝ) (hf : Integrable f μ)
    (hMD : AEStronglyMeasurable (fun a => f a * (M a).det) μ)
    (hMP : AEStronglyMeasurable (fun a => f a * ∏ i, M a i i) μ)
    {R S : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hEntry : ∀ a i j, |M a i j| ≤ R)
    (hSeparated : ∀ a i j,
      ((i < j ∧ z i + δ < w a j) ∨ (j < i ∧ w a j < z i - δ)) → |M a i j| ≤ S) :
    |(∫ a, f a * (M a).det ∂μ) - ∫ a, f a * (∏ i, M a i i) ∂μ| ≤
      ((Fintype.card K).factorial * (R ^ (Fintype.card K - 1) * S)) * ∫ a, |f a| ∂μ := by
  have hiD := Analysis.integrable_signed_det_action μ M f hf hMD hR hEntry
  have hiP : Integrable (fun a => f a * ∏ i, M a i i) μ := by
    apply (hf.norm.const_mul (R ^ Fintype.card K)).mono' hMP
    apply Eventually.of_forall
    intro a
    rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod, Real.norm_eq_abs, mul_comm]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    simpa only [Finset.prod_const, Finset.card_univ] using
      Finset.prod_le_prod₀ (s := (Finset.univ : Finset K)) (fun i _ => abs_nonneg (M a i i))
        (fun i _ => hEntry a i i)
  let C : ℝ := (Fintype.card K).factorial * (R ^ (Fintype.card K - 1) * S)
  have hiB : Integrable (fun a => C * |f a|) μ := hf.abs.const_mul _
  have hb : ∀ᵐ a ∂μ, ‖f a * (M a).det - f a * ∏ i, M a i i‖ ≤ C * |f a| := by
    apply Eventually.of_forall
    intro a
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_det_sub_diagonal_le_forbidden_gap
      z (w a) (hw a) δ hGap (M a) hR hS (hEntry a) (hSeparated a)) (abs_nonneg _)
  rw [← integral_sub hiD hiP]
  simpa only [Real.norm_eq_abs, integral_const_mul] using norm_integral_le_of_norm_le hiB hb

/-- On strict starting states the identity-permutation approximate identity
suffices once the separated scalar entries decay faster than the remaining
entrywise bounds grow. The finite number of determinant terms is accounted
for explicitly. -/
theorem tendsto_signed_det_action_of_strict_diagonal
    {A K : Type*} [MeasurableSpace A] [Fintype K] [LinearOrder K]
    (μ : Measure A) (z : K → ℝ) (w : A → K → ℝ) (hw : ∀ q, Monotone (w q))
    (δ : ℝ) (hGap : ∀ i j, i < j → 2 * δ < z j - z i)
    (M : ℝ → A → Matrix K K ℝ) (f : A → ℝ) (hf : Integrable f μ)
    (hMD : ∀ t, AEStronglyMeasurable (fun a => f a * (M t a).det) μ)
    (hMP : ∀ t, AEStronglyMeasurable (fun a => f a * ∏ i, M t a i i) μ)
    (R S : ℝ → ℝ)
    (hBound : ∀ᶠ t in 𝓝[>] 0, 0 ≤ R t ∧ 0 ≤ S t ∧
      (∀ a i j, |M t a i j| ≤ R t) ∧
      (∀ a i j, ((i < j ∧ z i + δ < w a j) ∨ (j < i ∧ w a j < z i - δ)) →
        |M t a i j| ≤ S t))
    (hDecay : Tendsto (fun t => R t ^ (Fintype.card K - 1) * S t) (𝓝[>] 0) (𝓝 0))
    {target : ℝ}
    (hDiag : Tendsto (fun t => ∫ a, f a * (∏ i, M t a i i) ∂μ) (𝓝[>] 0) (𝓝 target)) :
    Tendsto (fun t => ∫ a, f a * (M t a).det ∂μ) (𝓝[>] 0) (𝓝 target) := by
  let d : ℝ → ℝ := fun t => (∫ a, f a * (M t a).det ∂μ) - ∫ a, f a * (∏ i, M t a i i) ∂μ
  have hErr : Tendsto d (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hTo : Tendsto (fun t => ((Fintype.card K).factorial : ℝ) *
        (R t ^ (Fintype.card K - 1) * S t) * (∫ a, |f a| ∂μ)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using
        (hDecay.const_mul ((Fintype.card K).factorial : ℝ)).mul_const (∫ a, |f a| ∂μ)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTo
      (Eventually.of_forall fun _ => abs_nonneg _)
    filter_upwards [hBound] with t ht
    exact abs_signed_det_action_sub_diagonal_le μ z w hw δ hGap (M t) f hf (hMD t) (hMP t)
      ht.1 ht.2.1 ht.2.2.1 ht.2.2.2
  have h := hErr.add hDiag
  convert h using 1
  · funext t
    dsimp [d]
    ring
  · simp

end InterlacingDiffusions
