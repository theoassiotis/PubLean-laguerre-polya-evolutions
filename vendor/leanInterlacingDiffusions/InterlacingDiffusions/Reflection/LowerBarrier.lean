module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Algebra.Order.Group.Pointwise.Interval
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic

/-! Deterministic running-maximum construction for one continuous lower wall.
This is a preliminary reflection component, not a two-wall Skorokhod theorem
or an existence theorem for reflected SDEs. The correction's actual Stieltjes
measure is proved to charge only contact times. -/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped NNReal ENNReal Topology

namespace InterlacingDiffusions.Reflection

def positiveDeficit (z l : C(ℝ≥0, ℝ)) (t : ℝ≥0) : ℝ := max 0 (l t - z t)

theorem continuous_positiveDeficit (z l : C(ℝ≥0, ℝ)) : Continuous (positiveDeficit z l) :=
  continuous_const.max (l.continuous.sub z.continuous)

def lowerRegulator (z l : C(ℝ≥0, ℝ)) (t : ℝ≥0) : ℝ :=
  sSup (positiveDeficit z l '' Icc 0 t)

def lowerPath (z l : C(ℝ≥0, ℝ)) (t : ℝ≥0) : ℝ := z t + lowerRegulator z l t

private theorem deficit_nonempty (z l : C(ℝ≥0, ℝ)) (t : ℝ≥0) :
    (positiveDeficit z l '' Icc 0 t).Nonempty :=
  (nonempty_Icc.mpr (show 0 ≤ t from zero_le)).image _

private theorem deficit_bddAbove (z l : C(ℝ≥0, ℝ)) (t : ℝ≥0) :
    BddAbove (positiveDeficit z l '' Icc 0 t) :=
  (isCompact_Icc.image (continuous_positiveDeficit z l)).bddAbove

theorem deficit_le_lowerRegulator (z l : C(ℝ≥0, ℝ)) {s t : ℝ≥0} (hst : s ≤ t) :
    positiveDeficit z l s ≤ lowerRegulator z l t := by
  exact le_csSup (deficit_bddAbove z l t) ⟨s, ⟨zero_le, hst⟩, rfl⟩

theorem lowerRegulator_nonneg (z l : C(ℝ≥0, ℝ)) (t : ℝ≥0) :
    0 ≤ lowerRegulator z l t :=
  (le_max_left _ _).trans (deficit_le_lowerRegulator z l le_rfl)

theorem le_lowerPath (z l : C(ℝ≥0, ℝ)) (t : ℝ≥0) : l t ≤ lowerPath z l t := by
  have h := (le_max_right 0 (l t - z t)).trans (deficit_le_lowerRegulator z l le_rfl)
  dsimp [lowerPath]
  linarith

theorem monotone_lowerRegulator (z l : C(ℝ≥0, ℝ)) : Monotone (lowerRegulator z l) := by
  intro s t hst
  apply csSup_le (deficit_nonempty z l s)
  rintro a ⟨u, hu, rfl⟩
  exact deficit_le_lowerRegulator z l (hu.2.trans hst)

theorem lowerRegulator_zero (z l : C(ℝ≥0, ℝ)) (h : l 0 ≤ z 0) :
    lowerRegulator z l 0 = 0 := by
  simp [lowerRegulator, positiveDeficit, max_eq_left (sub_nonpos.mpr h)]

/-- Minimality among all nonnegative increasing corrections keeping the input above the wall. -/
theorem lowerRegulator_le (z l : C(ℝ≥0, ℝ)) (g : ℝ≥0 → ℝ)
    (hg : Monotone g) (hg0 : 0 ≤ g 0) (hwall : ∀ s, l s ≤ z s + g s) (t : ℝ≥0) :
    lowerRegulator z l t ≤ g t := by
  apply csSup_le (deficit_nonempty z l t)
  rintro a ⟨s, hs, rfl⟩
  apply max_le
  · exact hg0.trans (hg (show 0 ≤ t from zero_le))
  · have h := hwall s
    have hmono := hg hs.2
    linarith

/-- Only the input and wall up to the present time determine the correction. -/
theorem lowerRegulator_nonanticipative (z l z' l' : C(ℝ≥0, ℝ)) (t : ℝ≥0)
    (hz : ∀ s, s ≤ t → z s = z' s) (hl : ∀ s, s ≤ t → l s = l' s) :
    lowerRegulator z l t = lowerRegulator z' l' t := by
  unfold lowerRegulator
  congr 1
  apply image_congr
  intro s hs
  simp [positiveDeficit, hz s hs.2, hl s hs.2]

/-- Continuity of the running supremum, using the fixed compact parameter interval [0,1]. -/
theorem continuous_lowerRegulator (z l : C(ℝ≥0, ℝ)) : Continuous (lowerRegulator z l) := by
  have hprefix (t : ℝ≥0) : (fun u : ℝ≥0 => t * u) '' Icc 0 1 = Icc 0 t := by
    simpa using Set.image_mul_left_Icc (show 0 ≤ t from zero_le)
      (show (0 : ℝ≥0) ≤ 1 by norm_num)
  have heq (t : ℝ≥0) : positiveDeficit z l '' Icc 0 t =
      (fun u => positiveDeficit z l (t * u)) '' Icc 0 1 := by
    rw [← hprefix t, Set.image_image]
  have hc : Continuous (fun p : ℝ≥0 × ℝ≥0 => positiveDeficit z l (p.1 * p.2)) :=
    (continuous_positiveDeficit z l).comp (continuous_fst.mul continuous_snd)
  have h := isCompact_Icc.continuous_sSup
    (K := Icc (0 : ℝ≥0) 1) (f := fun t u => positiveDeficit z l (t * u)) hc
  change Continuous (fun t => sSup (positiveDeficit z l '' Icc 0 t))
  simp_rw [heq]
  exact h

theorem continuous_lowerPath (z l : C(ℝ≥0, ℝ)) : Continuous (lowerPath z l) :=
  z.continuous.add (continuous_lowerRegulator z l)

/-- The correction cannot increase on an interval throughout which the path is strictly above
the wall. This is the deterministic support property, before introducing any Stieltjes measure. -/
theorem lowerRegulator_eq_of_strict_above_on (z l : C(ℝ≥0, ℝ))
    {a b : ℝ≥0} (hab : a ≤ b)
    (hgap : ∀ t ∈ Icc a b, l t < lowerPath z l t) :
    lowerRegulator z l a = lowerRegulator z l b := by
  apply le_antisymm (monotone_lowerRegulator z l hab)
  by_contra hle
  have hlt : lowerRegulator z l a < lowerRegulator z l b := lt_of_not_ge hle
  obtain ⟨s, hs, hmax, _⟩ := isCompact_Icc.exists_sSup_image_eq_and_ge
    (nonempty_Icc.mpr (show 0 ≤ b from zero_le))
    (continuous_positiveDeficit z l).continuousOn
  change lowerRegulator z l b = positiveDeficit z l s at hmax
  have has : a < s := by
    by_contra h
    have hd := deficit_le_lowerRegulator z l (le_of_not_gt h)
    linarith
  have hks : lowerRegulator z l s = lowerRegulator z l b := by
    apply le_antisymm (monotone_lowerRegulator z l hs.2)
    rw [hmax]
    exact deficit_le_lowerRegulator z l le_rfl
  have hpos : 0 < positiveDeficit z l s := by
    rw [← hmax]
    exact (lowerRegulator_nonneg z l a).trans_lt hlt
  have hdef : positiveDeficit z l s = l s - z s := by
    unfold positiveDeficit at hpos ⊢
    rcases lt_max_iff.mp hpos with hzero | hdiff
    · exact (lt_irrefl 0 hzero).elim
    · exact max_eq_right hdiff.le
  have hg := hgap s ⟨has.le, hs.2⟩
  dsimp [lowerPath] at hg
  rw [hks, hmax, hdef] at hg
  linarith

/-- In a neighborhood of every strict noncontact point, the correction is constant. -/
theorem lowerRegulator_locally_constant_of_strict_above (z l : C(ℝ≥0, ℝ))
    {t : ℝ≥0} (ht : l t < lowerPath z l t) :
    ∀ᶠ s in 𝓝 t, lowerRegulator z l s = lowerRegulator z l t := by
  have hnb : {s | l s < lowerPath z l s} ∈ 𝓝 t :=
    (isOpen_lt l.continuous (continuous_lowerPath z l)).mem_nhds ht
  obtain ⟨a, b, htI, hI, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds hnb
  have hat : lowerRegulator z l a = lowerRegulator z l t :=
    lowerRegulator_eq_of_strict_above_on z l htI.1
      (fun s hs => hsub ⟨hs.1, hs.2.trans htI.2⟩)
  filter_upwards [hI] with s hs
  exact (lowerRegulator_eq_of_strict_above_on z l hs.1
    (fun u hu => hsub ⟨hu.1, hu.2.trans hs.2⟩)).symm.trans hat

/-- The continuous increasing correction, bundled for its actual Stieltjes measure. -/
def lowerRegulatorStieltjes (z l : C(ℝ≥0, ℝ)) : StieltjesFunction ℝ≥0 where
  toFun := lowerRegulator z l
  mono' := monotone_lowerRegulator z l
  right_continuous' _t := (continuous_lowerRegulator z l).continuousAt.continuousWithinAt

/-- The Stieltjes measure induced by the running-maximum correction. -/
def lowerRegulatorMeasure (z l : C(ℝ≥0, ℝ)) : Measure ℝ≥0 :=
  (lowerRegulatorStieltjes z l).measure

theorem lowerRegulatorMeasure_Icc (z l : C(ℝ≥0, ℝ)) (a b : ℝ≥0) :
    lowerRegulatorMeasure z l (Icc a b) =
      ENNReal.ofReal (lowerRegulator z l b - lowerRegulator z l a) := by
  rw [lowerRegulatorMeasure, StieltjesFunction.measure_Icc]
  have hleft : Function.leftLim (lowerRegulatorStieltjes z l) a = lowerRegulator z l a :=
    ((continuous_lowerRegulator z l).continuousAt.continuousWithinAt).leftLim_eq
  rw [hleft]
  rfl

/-- The actual regulator measure charges only contact times. -/
theorem lowerRegulatorMeasure_noncontact (z l : C(ℝ≥0, ℝ)) :
    lowerRegulatorMeasure z l {t | l t < lowerPath z l t} = 0 := by
  apply measure_mono_null (t := (lowerRegulatorMeasure z l).supportᶜ) _
    Measure.measure_compl_support
  intro t ht
  apply Measure.notMem_support_iff_exists.mpr
  obtain ⟨a, b, htI, hI, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds
    (lowerRegulator_locally_constant_of_strict_above z l ht)
  refine ⟨Icc a b, hI, ?_⟩
  rw [lowerRegulatorMeasure_Icc]
  have ha : lowerRegulator z l a = lowerRegulator z l t :=
    hsub ⟨le_rfl, htI.1.trans htI.2⟩
  have hb : lowerRegulator z l b = lowerRegulator z l t :=
    hsub ⟨htI.1.trans htI.2, le_rfl⟩
  rw [ha, hb, sub_self, ENNReal.ofReal_zero]

/-- Stieltjes complementarity for the actual one-wall regulator. -/
theorem lowerRegulator_complementarity (z l : C(ℝ≥0, ℝ)) :
    (∫⁻ t, {s | l s < lowerPath z l s}.indicator (fun _ => (1 : ℝ≥0∞)) t
      ∂lowerRegulatorMeasure z l) = 0 := by
  rw [lintegral_indicator (isOpen_lt l.continuous (continuous_lowerPath z l)).measurableSet,
    setLIntegral_one, lowerRegulatorMeasure_noncontact]

end InterlacingDiffusions.Reflection
