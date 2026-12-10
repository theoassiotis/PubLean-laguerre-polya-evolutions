module

public import InterlacingDiffusions.Reflection.Stopped
public import Mathlib.MeasureTheory.VectorMeasure.IntegrationByParts

/-! Actual finite-variation calculus for the regulator measures.
Reuse provenance: Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679,
`MeasureTheory.VectorMeasure.BoundedVariation` and `IntegrationByParts`.
The adapters use continuous paths and their actual Stieltjes/vector measures;
no absolute-continuity-with-respect-to-time assumption is introduced. -/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped NNReal ENNReal Topology BigOperators

namespace InterlacingDiffusions.Reflection

theorem boundedVariationOn_sub_real {α : Type*} [LinearOrder α]
    {f g : α → ℝ} {s : Set α} (hf : BoundedVariationOn f s) (hg : BoundedVariationOn g s) :
    BoundedVariationOn (fun t => f t - g t) s := by
  apply ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf, hg⟩)
  unfold eVariationOn
  apply iSup_le
  rintro ⟨n, ⟨u, hu, hus⟩⟩
  calc
    _ ≤ ∑ i ∈ Finset.range n,
        (edist (f (u (i + 1))) (f (u i)) + edist (g (u (i + 1))) (g (u i))) := by
      apply Finset.sum_le_sum
      intro i _
      have h := ENNReal.ofReal_le_ofReal
        (dist_sub_sub_le (f (u (i + 1))) (g (u (i + 1))) (f (u i)) (g (u i)))
      simpa only [edist_dist, ENNReal.ofReal_add (dist_nonneg) (dist_nonneg)] using h
    _ = (∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))) +
        (∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i))) := Finset.sum_add_distrib
    _ ≤ _ := add_le_add (eVariationOn.sum_le hu hus) (eVariationOn.sum_le hu hus)

theorem boundedVariationOn_stoppedStieltjes (k : StieltjesFunction ℝ≥0) (T : ℝ≥0) :
    BoundedVariationOn (stoppedStieltjes k T) univ := by
  apply ((stoppedStieltjes k T).mono.monotoneOn (s := univ)).boundedVariationOn
    (C := max |k 0| |k T|)
  intro t _
  change |k (min t T)| ≤ max |k 0| |k T|
  apply abs_le.mpr
  have hlo : k 0 ≤ k (min t T) := k.mono (show 0 ≤ min t T from zero_le)
  have hhi : k (min t T) ≤ k T := k.mono (min_le_right _ _)
  have hl0 := neg_abs_le (k 0)
  have hhT := le_abs_self (k T)
  have hm0 := le_max_left |k 0| |k T|
  have hmT := le_max_right |k 0| |k T|
  constructor <;> linarith

theorem TwoWallSolution.net_boundedVariationOn {z l r : C(ℝ≥0, ℝ)}
    (S : TwoWallSolution z l r) (T : ℝ≥0) : BoundedVariationOn S.net (Icc 0 T) := by
  have hL := (S.lowerPush.mono.monotoneOn (s := univ)).locallyBoundedVariationOn
    0 T (mem_univ _) (mem_univ _)
  have hU := (S.upperPush.mono.monotoneOn (s := univ)).locallyBoundedVariationOn
    0 T (mem_univ _) (mem_univ _)
  simp only [univ_inter] at hL hU
  exact boundedVariationOn_sub_real hL hU

theorem TwoWallSolution.stoppedNet_boundedVariationOn {z l r : C(ℝ≥0, ℝ)}
    (S : TwoWallSolution z l r) (T : ℝ≥0) :
    BoundedVariationOn (fun t => S.net (min t T)) univ :=
  boundedVariationOn_sub_real (boundedVariationOn_stoppedStieltjes S.lowerPush T)
    (boundedVariationOn_stoppedStieltjes S.upperPush T)

theorem vectorMeasure_eq_toSignedMeasure_of_continuous_stieltjes
    (k : StieltjesFunction ℝ≥0) (hk : Continuous k)
    (hBV : BoundedVariationOn k univ) [IsFiniteMeasure k.measure] :
    hBV.vectorMeasure = k.measure.toSignedMeasure := by
  apply VectorMeasure.ext_of_Icc
  intro a b hab
  rw [hBV.vectorMeasure_Icc hab, Measure.toSignedMeasure_apply_measurable measurableSet_Icc,
    Measure.real, k.measure_Icc,
    hk.continuousAt.continuousWithinAt.rightLim_eq,
    hk.continuousAt.continuousWithinAt.leftLim_eq,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (k.mono hab))]

/-- The actual bounded-variation vector measure of the stopped net correction
is the difference of the two actual regulator measures restricted to the prefix. -/
theorem TwoWallSolution.stoppedNet_vectorMeasure {z l r : C(ℝ≥0, ℝ)}
    (S : TwoWallSolution z l r) (T : ℝ≥0) :
    (S.stoppedNet_boundedVariationOn T).vectorMeasure =
      ((stoppedStieltjes S.lowerPush T).measure.toSignedMeasure -
        (stoppedStieltjes S.upperPush T).measure.toSignedMeasure) := by
  apply VectorMeasure.ext_of_Icc
  intro a b hab
  have hc : Continuous (fun t => S.net (min t T)) :=
    (S.continuous_lower.sub S.continuous_upper).comp (continuous_id.min continuous_const)
  rw [BoundedVariationOn.vectorMeasure_Icc _ hab,
    hc.continuousAt.continuousWithinAt.rightLim_eq,
    hc.continuousAt.continuousWithinAt.leftLim_eq,
    _root_.sub_apply,
    Measure.toSignedMeasure_apply_measurable measurableSet_Icc,
    Measure.toSignedMeasure_apply_measurable measurableSet_Icc]
  have hL := continuous_stoppedStieltjes S.lowerPush S.continuous_lower T
  have hU := continuous_stoppedStieltjes S.upperPush S.continuous_upper T
  rw [Measure.real, Measure.real, StieltjesFunction.measure_Icc, StieltjesFunction.measure_Icc,
    hL.continuousAt.continuousWithinAt.leftLim_eq,
    hU.continuousAt.continuousWithinAt.leftLim_eq,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ((stoppedStieltjes S.lowerPush T).mono hab)),
    ENNReal.toReal_ofReal (sub_nonneg.mpr ((stoppedStieltjes S.upperPush T).mono hab))]
  simp only [stoppedStieltjes_apply, TwoWallSolution.net]
  ring

theorem TwoWallSolution.stoppedNet_vectorMeasure_apply {z l r : C(ℝ≥0, ℝ)}
    (S : TwoWallSolution z l r) (T : ℝ≥0) (s : Set ℝ≥0) (hs : MeasurableSet s) :
    (S.stoppedNet_boundedVariationOn T).vectorMeasure s =
      (S.lowerPush.measure.restrict (Iic T)).real s -
        (S.upperPush.measure.restrict (Iic T)).real s := by
  rw [S.stoppedNet_vectorMeasure T, _root_.sub_apply,
    Measure.toSignedMeasure_apply_measurable hs, Measure.toSignedMeasure_apply_measurable hs]
  simp only [stoppedStieltjes_measure]

theorem real_lsmul_flip :
    (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).flip = ContinuousLinearMap.lsmul ℝ ℝ := by
  apply ContinuousLinearMap.ext
  intro a
  apply ContinuousLinearMap.ext
  intro b
  exact mul_comm b a

/-- Quadratic chain rule for a continuous bounded-variation path and its actual vector measure. -/
theorem continuous_bv_quadratic {f : ℝ≥0 → ℝ} (hc : Continuous f)
    (hf : BoundedVariationOn f univ) {a b : ℝ≥0} (hab : a ≤ b) :
    f b ^ 2 - f a ^ 2 = 2 * ∫ᵛ s in Icc a b, f s ∂•hf.vectorMeasure := by
  have hleft : Function.leftLim f = f := funext fun t =>
    hc.continuousAt.continuousWithinAt.leftLim_eq
  have hright : Function.rightLim f = f := funext fun t =>
    hc.continuousAt.continuousWithinAt.rightLim_eq
  have h := hf.setIntegral_Icc_leftLim_vectorMeasure_eq_sub hf
    (B := ContinuousLinearMap.lsmul ℝ ℝ) hab
  rw [hleft, hright, real_lsmul_flip] at h
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul] at h
  nlinarith

/-- Continuous bounded-variation integration by parts with actual vector measures. -/
theorem continuous_bv_integration_by_parts {f g : ℝ≥0 → ℝ}
    (hcf : Continuous f) (hcg : Continuous g)
    (hf : BoundedVariationOn f univ) (hg : BoundedVariationOn g univ)
    {a b : ℝ≥0} (hab : a ≤ b) :
    f b * g b - f a * g a =
      (∫ᵛ s in Icc a b, f s ∂•hg.vectorMeasure) +
        (∫ᵛ s in Icc a b, g s ∂•hf.vectorMeasure) := by
  have hleft : Function.leftLim f = f := funext fun t =>
    hcf.continuousAt.continuousWithinAt.leftLim_eq
  have hright : Function.rightLim g = g := funext fun t =>
    hcg.continuousAt.continuousWithinAt.rightLim_eq
  have hrF : Function.rightLim f = f := funext fun t =>
    hcf.continuousAt.continuousWithinAt.rightLim_eq
  have hlG : Function.leftLim g = g := funext fun t =>
    hcg.continuousAt.continuousWithinAt.leftLim_eq
  have h := hf.setIntegral_Icc_leftLim_vectorMeasure_eq_sub hg
    (B := ContinuousLinearMap.lsmul ℝ ℝ) hab
  rw [hleft, hright, hrF, hlG, real_lsmul_flip] at h
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul] at h
  linarith

theorem integral_real_toSignedMeasure (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (f : ℝ≥0 → ℝ) (s : Set ℝ≥0) (hs : MeasurableSet s) :
    (∫ᵛ t in s, f t ∂•μ.toSignedMeasure) = ∫ t in s, f t ∂μ := by
  simpa only [real_lsmul_flip] using
    (VectorMeasure.setIntegral_toSignedMeasure (μ := μ) (f := f) hs)

theorem integral_stoppedStieltjes_prefix (k : StieltjesFunction ℝ≥0)
    (T : ℝ≥0) (f : ℝ≥0 → ℝ) :
    (∫ t in Icc 0 T, f (min t T) ∂(stoppedStieltjes k T).measure) =
      ∫ t in Icc 0 T, f t ∂k.measure := by
  rw [stoppedStieltjes_measure, Measure.restrict_restrict measurableSet_Icc]
  have hset : Icc (0 : ℝ≥0) T ∩ Iic T = Icc 0 T := inter_eq_left.mpr
    (fun _ ht => ht.2)
  rw [hset]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  simp only [min_eq_left ht.2]

/-- The quadratic Stieltjes chain rule on a finite prefix, without a time-density assumption. -/
theorem continuous_stieltjes_quadratic (k : StieltjesFunction ℝ≥0) (hk : Continuous k)
    (T : ℝ≥0) :
    k T ^ 2 - k 0 ^ 2 = 2 * ∫ t in Icc 0 T, k t ∂k.measure := by
  have hc := continuous_stoppedStieltjes k hk T
  have hBV := boundedVariationOn_stoppedStieltjes k T
  have h := continuous_bv_quadratic hc hBV (show (0 : ℝ≥0) ≤ T from zero_le)
  rw [vectorMeasure_eq_toSignedMeasure_of_continuous_stieltjes _ hc hBV,
    integral_real_toSignedMeasure _ _ _ measurableSet_Icc] at h
  have hi : (∫ t in Icc 0 T, stoppedStieltjes k T t ∂(stoppedStieltjes k T).measure) =
      ∫ t in Icc 0 T, k t ∂k.measure := by
    rw [stoppedStieltjes_measure, Measure.restrict_restrict measurableSet_Icc]
    have hset : Icc (0 : ℝ≥0) T ∩ Iic T = Icc 0 T := inter_eq_left.mpr
      (fun _ ht => ht.2)
    rw [hset]
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    simp only [stoppedStieltjes_apply, min_eq_left ht.2]
  rw [hi] at h
  simpa using h

/-- Quadratic chain rule for the actual stopped net regulator vector measure. -/
theorem TwoWallSolution.stoppedNet_quadratic {z l r : C(ℝ≥0, ℝ)}
    (S : TwoWallSolution z l r) (T : ℝ≥0) :
    S.net T ^ 2 - S.net 0 ^ 2 =
      2 * ∫ᵛ t in Icc 0 T, S.net (min t T) ∂•(S.stoppedNet_boundedVariationOn T).vectorMeasure := by
  have hc : Continuous (fun t => S.net (min t T)) :=
    (S.continuous_lower.sub S.continuous_upper).comp (continuous_id.min continuous_const)
  simpa using continuous_bv_quadratic hc (S.stoppedNet_boundedVariationOn T)
    (show (0 : ℝ≥0) ≤ T from zero_le)

/-- The actual quadratic chain rule for the net regulator, written entirely as
Bochner integrals against the two original Stieltjes regulator measures. -/
theorem TwoWallSolution.net_quadratic {z l r : C(ℝ≥0, ℝ)}
    (S : TwoWallSolution z l r) (T : ℝ≥0) :
    S.net T ^ 2 - S.net 0 ^ 2 = 2 *
      ((∫ t in Icc 0 T, S.net t ∂S.lowerPush.measure) -
        (∫ t in Icc 0 T, S.net t ∂S.upperPush.measure)) := by
  have h := S.stoppedNet_quadratic T
  rw [S.stoppedNet_vectorMeasure T] at h
  let f : ℝ≥0 → ℝ := fun t => S.net (min t T)
  have hIL : ((stoppedStieltjes S.lowerPush T).measure.toSignedMeasure).Integrable f := by
    change Integrable f ((stoppedStieltjes S.lowerPush T).measure.toSignedMeasure).variation
    rw [Measure.variation_toSignedMeasure]
    exact (S.stoppedNet_boundedVariationOn T).integrable
  have hIU : ((stoppedStieltjes S.upperPush T).measure.toSignedMeasure).Integrable f := by
    change Integrable f ((stoppedStieltjes S.upperPush T).measure.toSignedMeasure).variation
    rw [Measure.variation_toSignedMeasure]
    exact (S.stoppedNet_boundedVariationOn T).integrable
  have hsplit : (∫ᵛ t in Icc 0 T, f t ∂•
      ((stoppedStieltjes S.lowerPush T).measure.toSignedMeasure -
        (stoppedStieltjes S.upperPush T).measure.toSignedMeasure)) =
      (∫ t in Icc 0 T, S.net t ∂S.lowerPush.measure) -
        (∫ t in Icc 0 T, S.net t ∂S.upperPush.measure) := by
    calc
      _ = (∫ᵛ t in Icc 0 T, f t ∂•(stoppedStieltjes S.lowerPush T).measure.toSignedMeasure) -
          (∫ᵛ t in Icc 0 T, f t ∂•(stoppedStieltjes S.upperPush T).measure.toSignedMeasure) := by
        change VectorMeasure.integral (VectorMeasure.restrict (_ - _) _) _ _ = _
        rw [VectorMeasure.restrict_sub]
        exact VectorMeasure.integral_sub_vectorMeasure hIL.restrict hIU.restrict
      _ = _ := by
        rw [integral_real_toSignedMeasure _ _ _ measurableSet_Icc,
          integral_real_toSignedMeasure _ _ _ measurableSet_Icc,
          integral_stoppedStieltjes_prefix, integral_stoppedStieltjes_prefix]
  exact h.trans (congrArg (fun x : ℝ => 2 * x) hsplit)

theorem TwoWallSolution.net_integration_by_parts
    {z l r z' l' r' : C(ℝ≥0, ℝ)}
    (S : TwoWallSolution z l r) (R : TwoWallSolution z' l' r') (T : ℝ≥0) :
    S.net T * R.net T - S.net 0 * R.net 0 =
      (∫ᵛ t in Icc 0 T, S.net (min t T) ∂•(R.stoppedNet_boundedVariationOn T).vectorMeasure) +
        (∫ᵛ t in Icc 0 T, R.net (min t T) ∂•(S.stoppedNet_boundedVariationOn T).vectorMeasure) := by
  have hcS : Continuous (fun t => S.net (min t T)) :=
    (S.continuous_lower.sub S.continuous_upper).comp (continuous_id.min continuous_const)
  have hcR : Continuous (fun t => R.net (min t T)) :=
    (R.continuous_lower.sub R.continuous_upper).comp (continuous_id.min continuous_const)
  simpa using continuous_bv_integration_by_parts hcS hcR
    (S.stoppedNet_boundedVariationOn T) (R.stoppedNet_boundedVariationOn T)
    (show (0 : ℝ≥0) ≤ T from zero_le)

end InterlacingDiffusions.Reflection
