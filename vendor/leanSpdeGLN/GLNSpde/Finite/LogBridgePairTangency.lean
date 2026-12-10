module

public import GLNSpde.Finite.LogBridgeWindowTangency

/-! Pairwise null tangencies for independent Brownian bridges with
strictly separated endpoint data. -/

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal

namespace GLNSpde
open Draft

theorem continuous_brownianBridge_path (a b : Time) (x y : ℝ) :
    Continuous (brownianBridge a b x y) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hfrac : Continuous (bridgeFraction a b) := by unfold bridgeFraction; fun_prop
  have htime : Continuous (fun q : Path ℝ × Window a b => q.2.val-a) := by fun_prop
  have hleft : Continuous (fun q : Path ℝ × Window a b => q.1 (q.2.val-a)) :=
    continuous_eval.comp (continuous_fst.prodMk htime)
  have hright : Continuous (fun q : Path ℝ × Window a b => q.1 (b-a)) :=
    (continuous_eval_const _).comp continuous_fst
  exact (continuous_const.add ((hfrac.comp continuous_snd).mul continuous_const)).add hleft |>.sub
    ((hfrac.comp continuous_snd).mul hright)

private theorem brownianBridge_left_eval {a b : Time} (hab : a ≤ b)
    (x y : ℝ) (p : Path ℝ) :
    brownianBridge a b x y p ⟨a, le_rfl, hab⟩ = x + p 0 := by
  change x + (((a : ℝ)-a)/((b : ℝ)-a))*(y-x) + p (a-a) -
    (((a : ℝ)-a)/((b : ℝ)-a))*p (b-a) = _
  simp

private theorem brownianBridge_right_eval {a b : Time} (hab : a < b)
    (x y : ℝ) (p : Path ℝ) :
    brownianBridge a b x y p ⟨b, hab.le, le_rfl⟩ = y := by
  have hd : (b : ℝ) - (a : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hab.ne')
  change x + (((b : ℝ)-a)/((b : ℝ)-a))*(y-x) + p (b-a) -
    (((b : ℝ)-a)/((b : ℝ)-a))*p (b-a) = _
  rw [div_self hd]
  ring

/-- Two independent standard bridges with strict endpoint inequalities
almost surely do not touch while staying weakly ordered. -/
theorem brownianBridge_pair_tangency_null (W : ProbabilityMeasure (Path ℝ))
    (hW : IsBrownianReal (fun t p => p t) (W : Measure (Path ℝ)))
    {a b : Time} (hab : a < b) {x₁ x₂ y₁ y₂ : ℝ} (hx : x₂ < x₁) (hy : y₂ < y₁) :
    (W : Measure (Path ℝ)).prod (W : Measure (Path ℝ))
      {p | brownianBridge a b x₁ y₁ p.1 - brownianBridge a b x₂ y₂ p.2 ∈
        bridgeWindowTouchesZero} = 0 := by
  let E : Set (Path ℝ × Path ℝ) :=
    {p | brownianBridge a b x₁ y₁ p.1 - brownianBridge a b x₂ y₂ p.2 ∈
      bridgeWindowTouchesZero}
  have hC : Measurable (fun p : Path ℝ × Path ℝ =>
      brownianBridge a b x₁ y₁ p.1 - brownianBridge a b x₂ y₂ p.2) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    exact ((ContinuousMap.measurable_eval u).comp
      ((continuous_brownianBridge_path a b x₁ y₁).measurable.comp measurable_fst)).sub
        ((ContinuousMap.measurable_eval u).comp
          ((continuous_brownianBridge_path a b x₂ y₂).measurable.comp measurable_snd))
  have hE : MeasurableSet E := (measurableSet_bridgeWindowTouchesZero hab.le).preimage hC
  apply Measure.measure_prod_null_of_ae_null hE
  filter_upwards [hW.toIsPreBrownianReal.eval_zero_ae_eq_zero] with p hp
  have hp₀ : x₂ < brownianBridge a b x₁ y₁ p ⟨a, le_rfl, hab.le⟩ := by
    rw [brownianBridge_left_eval hab.le, hp, add_zero]
    exact hx
  have hp₁ : y₂ < brownianBridge a b x₁ y₁ p ⟨b, hab.le, le_rfl⟩ := by
    rw [brownianBridge_right_eval hab]
    exact hy
  exact brownianBridge_upperWall_tangency_null (B := id) hW measurable_id hab
    x₂ y₂ (brownianBridge a b x₁ y₁ p) hp₀ hp₁

end GLNSpde
