module

public import InterlacingDiffusions.Reflection.Stopped

/-! Actual deterministic concatenation of continuous two-wall solutions,
including their Stieltjes contact measures. No global existence claim is made. -/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped NNReal ENNReal Topology

namespace InterlacingDiffusions.Reflection

/-- The time-shifted Stieltjes function is constant before the joining time. -/
def shiftStieltjes (k : StieltjesFunction ℝ≥0) (T : ℝ≥0) : StieltjesFunction ℝ≥0 where
  toFun t := k (t - T)
  mono' := k.mono.comp (fun _ _ h => tsub_le_tsub_right (α := ℝ≥0) h T)
  right_continuous' t := by
    have hc : ContinuousWithinAt (fun s : ℝ≥0 => s - T) (Ici t) t :=
      (continuous_id.sub continuous_const).continuousAt.continuousWithinAt
    exact (k.right_continuous (t - T)).comp (f := fun s : ℝ≥0 => s - T) (x := t) hc
      (fun s hs => show t - T ≤ s - T from tsub_le_tsub_right (α := ℝ≥0) hs T)

@[simp] theorem shiftStieltjes_apply (k : StieltjesFunction ℝ≥0) (T t : ℝ≥0) :
    shiftStieltjes k T t = k (t - T) := rfl

theorem continuous_shiftStieltjes (k : StieltjesFunction ℝ≥0) (hk : Continuous k) (T : ℝ≥0) :
    Continuous (shiftStieltjes k T) := hk.comp (continuous_id.sub continuous_const)

theorem shiftStieltjes_measure (k : StieltjesFunction ℝ≥0) (hk : Continuous k) (T : ℝ≥0) :
    (shiftStieltjes k T).measure = k.measure.map (fun s => T + s) := by
  apply Measure.ext_of_Icc
  intro a b hab
  have hc := continuous_shiftStieltjes k hk T
  have hm : Measurable (fun s : ℝ≥0 => T + s) := by fun_prop
  rw [Measure.map_apply hm measurableSet_Icc]
  by_cases hTb : T ≤ b
  · have hpre : (fun s : ℝ≥0 => T + s) ⁻¹' Icc a b = Icc (a - T) (b - T) := by
      ext s
      simp only [mem_preimage, mem_Icc]
      exact and_congr tsub_le_iff_left.symm (le_tsub_iff_left hTb).symm
    rw [hpre, StieltjesFunction.measure_Icc, StieltjesFunction.measure_Icc,
      hc.continuousAt.continuousWithinAt.leftLim_eq,
      hk.continuousAt.continuousWithinAt.leftLim_eq]
    rfl
  · have hbT : b ≤ T := (le_of_not_ge hTb)
    have haT : a ≤ T := hab.trans hbT
    have hpre : (fun s : ℝ≥0 => T + s) ⁻¹' Icc a b = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro s hs
      exact hTb ((le_add_of_nonneg_right (show 0 ≤ s from zero_le)).trans hs.2)
    rw [hpre, measure_empty, StieltjesFunction.measure_Icc,
      hc.continuousAt.continuousWithinAt.leftLim_eq]
    simp [tsub_eq_zero_of_le haT, tsub_eq_zero_of_le hbT]

def glueStieltjes (k₁ k₂ : StieltjesFunction ℝ≥0) (T : ℝ≥0) : StieltjesFunction ℝ≥0 :=
  stoppedStieltjes k₁ T + shiftStieltjes k₂ T

@[simp] theorem glueStieltjes_apply (k₁ k₂ : StieltjesFunction ℝ≥0) (T t : ℝ≥0) :
    glueStieltjes k₁ k₂ T t = k₁ (min t T) + k₂ (t - T) := rfl

theorem continuous_glueStieltjes (k₁ k₂ : StieltjesFunction ℝ≥0)
    (h₁ : Continuous k₁) (h₂ : Continuous k₂) (T : ℝ≥0) :
    Continuous (glueStieltjes k₁ k₂ T) :=
  (continuous_stoppedStieltjes k₁ h₁ T).add (continuous_shiftStieltjes k₂ h₂ T)

theorem glueStieltjes_measure (k₁ k₂ : StieltjesFunction ℝ≥0)
    (h₂ : Continuous k₂) (T : ℝ≥0) :
    (glueStieltjes k₁ k₂ T).measure =
      k₁.measure.restrict (Iic T) + k₂.measure.map (fun s => T + s) := by
  rw [glueStieltjes, StieltjesFunction.measure_add, stoppedStieltjes_measure,
    shiftStieltjes_measure k₂ h₂]

/-- A continuous gluing formula. Under endpoint compatibility it agrees with
the first path before T and with the translated tail after T. -/
def glueContinuous (f g : C(ℝ≥0, ℝ)) (T : ℝ≥0) : C(ℝ≥0, ℝ) where
  toFun t := f (min t T) + g (t - T) - g 0
  continuous_toFun := ((f.continuous.comp (continuous_id.min continuous_const)).add
    (g.continuous.comp (continuous_id.sub continuous_const))).sub continuous_const

theorem glueContinuous_before (f g : C(ℝ≥0, ℝ)) {T t : ℝ≥0} (ht : t ≤ T) :
    glueContinuous f g T t = f t := by
  simp [glueContinuous, min_eq_left ht, tsub_eq_zero_of_le ht]

theorem glueContinuous_after (f g : C(ℝ≥0, ℝ)) {T t : ℝ≥0} (ht : T ≤ t)
    (hcompat : f T = g 0) : glueContinuous f g T t = g (t - T) := by
  simp [glueContinuous, min_eq_right ht, hcompat]

theorem glue_contact_null (k₁ k₂ : StieltjesFunction ℝ≥0) (hk₂ : Continuous k₂)
    (f₁ f₂ g₁ g₂ : C(ℝ≥0, ℝ)) (T : ℝ≥0)
    (hf : f₁ T = f₂ 0) (hg : g₁ T = g₂ 0)
    (h₁ : k₁.measure {t | f₁ t < g₁ t} = 0)
    (h₂ : k₂.measure {t | f₂ t < g₂ t} = 0) :
    (glueStieltjes k₁ k₂ T).measure
      {t | glueContinuous f₁ f₂ T t < glueContinuous g₁ g₂ T t} = 0 := by
  let G : Set ℝ≥0 := {t | glueContinuous f₁ f₂ T t < glueContinuous g₁ g₂ T t}
  have hG : MeasurableSet G :=
    (isOpen_lt (glueContinuous f₁ f₂ T).continuous (glueContinuous g₁ g₂ T).continuous).measurableSet
  change (glueStieltjes k₁ k₂ T).measure G = 0
  have hm : Measurable (fun s : ℝ≥0 => T + s) := by fun_prop
  rw [glueStieltjes_measure _ _ hk₂, Measure.add_apply,
    Measure.restrict_apply hG, Measure.map_apply hm hG]
  have hfirst : k₁.measure (G ∩ Iic T) = 0 := by
    apply measure_mono_null _ h₁
    intro t ht
    have h := ht.1
    change glueContinuous f₁ f₂ T t < glueContinuous g₁ g₂ T t at h
    rw [glueContinuous_before _ _ ht.2, glueContinuous_before _ _ ht.2] at h
    exact h
  have htail : k₂.measure ((fun s => T + s) ⁻¹' G) = 0 := by
    apply measure_mono_null _ h₂
    intro s hs
    change glueContinuous f₁ f₂ T (T + s) < glueContinuous g₁ g₂ T (T + s) at hs
    rw [glueContinuous_after _ _ (le_add_of_nonneg_right (show 0 ≤ s from zero_le)) hf,
      glueContinuous_after _ _ (le_add_of_nonneg_right (show 0 ≤ s from zero_le)) hg,
      add_tsub_cancel_left] at hs
    exact hs
  rw [hfirst, htail, zero_add]

/-- Concatenate actual solutions whose path and wall endpoints agree. -/
def TwoWallSolution.concatenate {z₁ z₂ l₁ l₂ r₁ r₂ : C(ℝ≥0, ℝ)}
    (S : TwoWallSolution z₁ l₁ r₁) (R : TwoWallSolution z₂ l₂ r₂) (T : ℝ≥0)
    (hpath : S.path T = R.path 0) (hl : l₁ T = l₂ 0) (hr : r₁ T = r₂ 0) :
    TwoWallSolution (glueContinuous z₁ z₂ T) (glueContinuous l₁ l₂ T)
      (glueContinuous r₁ r₂ T) where
  path := glueContinuous S.path R.path T
  lowerPush := glueStieltjes S.lowerPush R.lowerPush T
  upperPush := glueStieltjes S.upperPush R.upperPush T
  continuous_lower := continuous_glueStieltjes _ _ S.continuous_lower R.continuous_lower T
  continuous_upper := continuous_glueStieltjes _ _ S.continuous_upper R.continuous_upper T
  lower_zero := by simp [S.lower_zero, R.lower_zero]
  upper_zero := by simp [S.upper_zero, R.upper_zero]
  decomposition t := by
    change S.path (min t T) + R.path (t - T) - R.path 0 = _
    rw [S.decomposition, R.decomposition, R.path_zero]
    simp only [glueContinuous, ContinuousMap.coe_mk, glueStieltjes_apply]
    ring
  lower_bound t := by
    by_cases ht : t ≤ T
    · rw [glueContinuous_before _ _ ht, glueContinuous_before _ _ ht]
      exact S.lower_bound t
    · have ht' := le_of_not_ge ht
      rw [glueContinuous_after _ _ ht' hl, glueContinuous_after _ _ ht' hpath]
      exact R.lower_bound (t - T)
  upper_bound t := by
    by_cases ht : t ≤ T
    · rw [glueContinuous_before _ _ ht, glueContinuous_before _ _ ht]
      exact S.upper_bound t
    · have ht' := le_of_not_ge ht
      rw [glueContinuous_after _ _ ht' hr, glueContinuous_after _ _ ht' hpath]
      exact R.upper_bound (t - T)
  lower_contact := glue_contact_null _ _ R.continuous_lower l₁ l₂ S.path R.path T
    hl hpath S.lower_contact R.lower_contact
  upper_contact := glue_contact_null _ _ R.continuous_upper S.path R.path r₁ r₂ T
    hpath hr S.upper_contact R.upper_contact

theorem TwoWallSolution.concatenate_path_before {z₁ z₂ l₁ l₂ r₁ r₂ : C(ℝ≥0, ℝ)}
    (S : TwoWallSolution z₁ l₁ r₁) (R : TwoWallSolution z₂ l₂ r₂) (T : ℝ≥0)
    (hp : S.path T = R.path 0) (hl : l₁ T = l₂ 0) (hr : r₁ T = r₂ 0)
    {t : ℝ≥0} (ht : t ≤ T) : (S.concatenate R T hp hl hr).path t = S.path t :=
  glueContinuous_before _ _ ht

theorem TwoWallSolution.concatenate_path_after {z₁ z₂ l₁ l₂ r₁ r₂ : C(ℝ≥0, ℝ)}
    (S : TwoWallSolution z₁ l₁ r₁) (R : TwoWallSolution z₂ l₂ r₂) (T : ℝ≥0)
    (hp : S.path T = R.path 0) (hl : l₁ T = l₂ 0) (hr : r₁ T = r₂ 0)
    {t : ℝ≥0} (ht : T ≤ t) :
    (S.concatenate R T hp hl hr).path t = R.path (t - T) :=
  glueContinuous_after _ _ ht hp

theorem TwoWallSolution.concatenate_lower_measure {z₁ z₂ l₁ l₂ r₁ r₂ : C(ℝ≥0, ℝ)}
    (S : TwoWallSolution z₁ l₁ r₁) (R : TwoWallSolution z₂ l₂ r₂) (T : ℝ≥0)
    (hp : S.path T = R.path 0) (hl : l₁ T = l₂ 0) (hr : r₁ T = r₂ 0) :
    (S.concatenate R T hp hl hr).lowerPush.measure =
      S.lowerPush.measure.restrict (Iic T) + R.lowerPush.measure.map (fun s => T + s) :=
  glueStieltjes_measure _ _ R.continuous_lower T

theorem TwoWallSolution.concatenate_upper_measure {z₁ z₂ l₁ l₂ r₁ r₂ : C(ℝ≥0, ℝ)}
    (S : TwoWallSolution z₁ l₁ r₁) (R : TwoWallSolution z₂ l₂ r₂) (T : ℝ≥0)
    (hp : S.path T = R.path 0) (hl : l₁ T = l₂ 0) (hr : r₁ T = r₂ 0) :
    (S.concatenate R T hp hl hr).upperPush.measure =
      S.upperPush.measure.restrict (Iic T) + R.upperPush.measure.map (fun s => T + s) :=
  glueStieltjes_measure _ _ R.continuous_upper T

end InterlacingDiffusions.Reflection
