module

public import InterlacingDiffusions.Reflection.LowerBarrier
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.ContinuousMap.Algebra

/-! Deterministic stability, uniqueness, and upper-wall reflection for the actual
one-wall running-maximum construction. No two-wall or stochastic claim is made. -/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped NNReal ENNReal Topology

namespace InterlacingDiffusions.Reflection

theorem lowerRegulator_le_add_error (z l z' l' : C(ℝ≥0, ℝ)) (t : ℝ≥0)
    {ε : ℝ} (hε : 0 ≤ ε)
    (herr : ∀ s, s ≤ t → l s - z s ≤ l' s - z' s + ε) :
    lowerRegulator z l t ≤ lowerRegulator z' l' t + ε := by
  apply csSup_le
    ((nonempty_Icc.mpr (show 0 ≤ t from zero_le)).image (positiveDeficit z l))
  rintro a ⟨s, hs, rfl⟩
  apply max_le
  · exact add_nonneg (lowerRegulator_nonneg z' l' t) hε
  · have hd : l' s - z' s ≤ lowerRegulator z' l' t :=
      (le_max_right _ _).trans (deficit_le_lowerRegulator z' l' hs.2)
    have he := herr s hs.2
    linarith

/-- Prefix-uniform input and wall errors bound the regulator error. -/
theorem lowerRegulator_stability (z l z' l' : C(ℝ≥0, ℝ)) (t : ℝ≥0)
    {εz εl : ℝ} (hεz : 0 ≤ εz) (hεl : 0 ≤ εl)
    (hz : ∀ s, s ≤ t → |z s - z' s| ≤ εz)
    (hl : ∀ s, s ≤ t → |l s - l' s| ≤ εl) :
    |lowerRegulator z l t - lowerRegulator z' l' t| ≤ εz + εl := by
  have hleft := lowerRegulator_le_add_error z l z' l' t (add_nonneg hεz hεl)
    (fun s hs => by
      have hzs := abs_le.mp (hz s hs)
      have hls := abs_le.mp (hl s hs)
      linarith)
  have hright := lowerRegulator_le_add_error z' l' z l t (add_nonneg hεz hεl)
    (fun s hs => by
      have hzs := abs_le.mp (hz s hs)
      have hls := abs_le.mp (hl s hs)
      linarith)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem lowerPath_stability (z l z' l' : C(ℝ≥0, ℝ)) (t : ℝ≥0)
    {εz εl : ℝ} (hεz : 0 ≤ εz) (hεl : 0 ≤ εl)
    (hz : ∀ s, s ≤ t → |z s - z' s| ≤ εz)
    (hl : ∀ s, s ≤ t → |l s - l' s| ≤ εl) :
    |lowerPath z l t - lowerPath z' l' t| ≤ 2 * εz + εl := by
  calc
    _ = |(z t - z' t) + (lowerRegulator z l t - lowerRegulator z' l' t)| := by
      congr 1
      unfold lowerPath
      ring
    _ ≤ |z t - z' t| + |lowerRegulator z l t - lowerRegulator z' l' t| := abs_add_le _ _
    _ ≤ εz + (εz + εl) := add_le_add (hz t le_rfl)
      (lowerRegulator_stability z l z' l' t hεz hεl hz hl)
    _ = _ := by ring

theorem lowerPath_nonanticipative (z l z' l' : C(ℝ≥0, ℝ)) (t : ℝ≥0)
    (hz : ∀ s, s ≤ t → z s = z' s) (hl : ∀ s, s ≤ t → l s = l' s) :
    lowerPath z l t = lowerPath z' l' t := by
  rw [lowerPath, lowerPath, hz t le_rfl, lowerRegulator_nonanticipative z l z' l' t hz hl]

/-- The actual Stieltjes function associated to a candidate continuous increasing correction. -/
def continuousCorrectionStieltjes (k : C(ℝ≥0, ℝ)) (hk : Monotone k) : StieltjesFunction ℝ≥0 where
  toFun := k
  mono' := hk
  right_continuous' _t := k.continuous.continuousAt.continuousWithinAt

/-- Uniqueness of the one-lower-wall correction from its actual contact-support condition. -/
theorem lowerRegulator_unique_at (z l k : C(ℝ≥0, ℝ)) (hk : Monotone k)
    (hk0 : k 0 = 0) (hwall : ∀ t, l t ≤ z t + k t)
    (hsupport : (continuousCorrectionStieltjes k hk).measure {t | l t < z t + k t} = 0)
    (t : ℝ≥0) : k t = lowerRegulator z l t := by
  have hmin := lowerRegulator_le z l k hk (by rw [hk0]) hwall t
  apply le_antisymm _ hmin
  by_contra hle
  have hlt : lowerRegulator z l t < k t := lt_of_not_ge hle
  obtain ⟨c, hRc, hck⟩ := exists_between hlt
  have hc0 : 0 ≤ c := (lowerRegulator_nonneg z l t).trans hRc.le
  have hc : c ∈ Icc (k 0) (k t) := ⟨by simpa [hk0] using hc0, hck.le⟩
  obtain ⟨a, ha, hka⟩ := intermediate_value_Icc
    (show (0 : ℝ≥0) ≤ t from zero_le) k.continuous.continuousOn hc
  have hsub : Ioc a t ⊆ {s | l s < z s + k s} := by
    intro s hs
    change l s < z s + k s
    have hks : c ≤ k s := by rw [← hka]; exact hk hs.1.le
    have hd : l s - z s ≤ lowerRegulator z l t :=
      (le_max_right _ _).trans (deficit_le_lowerRegulator z l hs.2)
    linarith
  have hzero := measure_mono_null hsub hsupport
  rw [StieltjesFunction.measure_Ioc] at hzero
  change ENNReal.ofReal (k t - k a) = 0 at hzero
  have hle' := ENNReal.ofReal_eq_zero.mp hzero
  rw [hka] at hle'
  linarith

theorem lowerRegulator_unique (z l k : C(ℝ≥0, ℝ)) (hk : Monotone k)
    (hk0 : k 0 = 0) (hwall : ∀ t, l t ≤ z t + k t)
    (hsupport : (continuousCorrectionStieltjes k hk).measure {t | l t < z t + k t} = 0) :
    (k : ℝ≥0 → ℝ) = lowerRegulator z l :=
  funext (lowerRegulator_unique_at z l k hk hk0 hwall hsupport)

/-- Nonnegative magnitude of the downward upper-wall correction. -/
def upperRegulator (z u : C(ℝ≥0, ℝ)) : ℝ≥0 → ℝ := lowerRegulator (-z) (-u)

/-- The signed upper-wall correction is nonpositive and nonincreasing. -/
def upperCorrection (z u : C(ℝ≥0, ℝ)) (t : ℝ≥0) : ℝ := -upperRegulator z u t

def upperPath (z u : C(ℝ≥0, ℝ)) (t : ℝ≥0) : ℝ := z t + upperCorrection z u t

theorem upperPath_eq_neg_lowerPath (z u : C(ℝ≥0, ℝ)) (t : ℝ≥0) :
    upperPath z u t = -lowerPath (-z) (-u) t := by
  simp [upperPath, upperCorrection, upperRegulator, lowerPath, add_comm]

theorem monotone_upperRegulator (z u : C(ℝ≥0, ℝ)) : Monotone (upperRegulator z u) :=
  monotone_lowerRegulator (-z) (-u)

theorem antitone_upperCorrection (z u : C(ℝ≥0, ℝ)) : Antitone (upperCorrection z u) :=
  (monotone_upperRegulator z u).neg

theorem upperCorrection_nonpos (z u : C(ℝ≥0, ℝ)) (t : ℝ≥0) : upperCorrection z u t ≤ 0 :=
  neg_nonpos.mpr (lowerRegulator_nonneg (-z) (-u) t)

theorem upperPath_le (z u : C(ℝ≥0, ℝ)) (t : ℝ≥0) : upperPath z u t ≤ u t := by
  rw [upperPath_eq_neg_lowerPath]
  have h := le_lowerPath (-z) (-u) t
  simpa using neg_le_neg h

theorem continuous_upperRegulator (z u : C(ℝ≥0, ℝ)) : Continuous (upperRegulator z u) :=
  continuous_lowerRegulator (-z) (-u)

theorem continuous_upperCorrection (z u : C(ℝ≥0, ℝ)) : Continuous (upperCorrection z u) :=
  (continuous_upperRegulator z u).neg

theorem continuous_upperPath (z u : C(ℝ≥0, ℝ)) : Continuous (upperPath z u) :=
  z.continuous.add (continuous_upperCorrection z u)

theorem upperRegulator_zero (z u : C(ℝ≥0, ℝ)) (h : z 0 ≤ u 0) :
    upperRegulator z u 0 = 0 :=
  lowerRegulator_zero (-z) (-u) (by simpa using neg_le_neg h)

theorem upperPath_nonanticipative (z u z' u' : C(ℝ≥0, ℝ)) (t : ℝ≥0)
    (hz : ∀ s, s ≤ t → z s = z' s) (hu : ∀ s, s ≤ t → u s = u' s) :
    upperPath z u t = upperPath z' u' t := by
  rw [upperPath_eq_neg_lowerPath, upperPath_eq_neg_lowerPath]
  congr 1
  exact lowerPath_nonanticipative (-z) (-u) (-z') (-u') t
    (fun s hs => by simp [hz s hs]) (fun s hs => by simp [hu s hs])

theorem upperRegulator_stability (z u z' u' : C(ℝ≥0, ℝ)) (t : ℝ≥0)
    {εz εu : ℝ} (hεz : 0 ≤ εz) (hεu : 0 ≤ εu)
    (hz : ∀ s, s ≤ t → |z s - z' s| ≤ εz)
    (hu : ∀ s, s ≤ t → |u s - u' s| ≤ εu) :
    |upperRegulator z u t - upperRegulator z' u' t| ≤ εz + εu := by
  apply lowerRegulator_stability (-z) (-u) (-z') (-u') t hεz hεu
  · intro s hs
    simpa only [ContinuousMap.neg_apply, neg_sub_neg, abs_sub_comm] using hz s hs
  · intro s hs
    simpa only [ContinuousMap.neg_apply, neg_sub_neg, abs_sub_comm] using hu s hs

theorem upperPath_stability (z u z' u' : C(ℝ≥0, ℝ)) (t : ℝ≥0)
    {εz εu : ℝ} (hεz : 0 ≤ εz) (hεu : 0 ≤ εu)
    (hz : ∀ s, s ≤ t → |z s - z' s| ≤ εz)
    (hu : ∀ s, s ≤ t → |u s - u' s| ≤ εu) :
    |upperPath z u t - upperPath z' u' t| ≤ 2 * εz + εu := by
  rw [upperPath_eq_neg_lowerPath, upperPath_eq_neg_lowerPath, neg_sub_neg, abs_sub_comm]
  apply lowerPath_stability (-z) (-u) (-z') (-u') t hεz hεu
  · intro s hs
    simpa only [ContinuousMap.neg_apply, neg_sub_neg, abs_sub_comm] using hz s hs
  · intro s hs
    simpa only [ContinuousMap.neg_apply, neg_sub_neg, abs_sub_comm] using hu s hs

/-- Positive Stieltjes measure of the upper correction magnitude; the signed
correction entering the reflected path is its negative. -/
def upperRegulatorMeasure (z u : C(ℝ≥0, ℝ)) : Measure ℝ≥0 :=
  lowerRegulatorMeasure (-z) (-u)

theorem upperRegulatorMeasure_noncontact (z u : C(ℝ≥0, ℝ)) :
    upperRegulatorMeasure z u {t | upperPath z u t < u t} = 0 := by
  have heq : {t | upperPath z u t < u t} =
      {t | (-u) t < lowerPath (-z) (-u) t} := by
    ext t
    simp only [Set.mem_ofPred_eq, upperPath_eq_neg_lowerPath, ContinuousMap.neg_apply]
    constructor <;> intro h <;> linarith
  rw [heq]
  exact lowerRegulatorMeasure_noncontact (-z) (-u)

theorem upperRegulator_complementarity (z u : C(ℝ≥0, ℝ)) :
    (∫⁻ t, {s | upperPath z u s < u s}.indicator (fun _ => (1 : ℝ≥0∞)) t
      ∂upperRegulatorMeasure z u) = 0 := by
  rw [lintegral_indicator (isOpen_lt (continuous_upperPath z u) u.continuous).measurableSet,
    setLIntegral_one, upperRegulatorMeasure_noncontact]

/-- Uniqueness of the nonnegative upper-wall correction magnitude. -/
theorem upperRegulator_unique_at (z u k : C(ℝ≥0, ℝ)) (hk : Monotone k)
    (hk0 : k 0 = 0) (hwall : ∀ t, z t - k t ≤ u t)
    (hsupport : (continuousCorrectionStieltjes k hk).measure {t | z t - k t < u t} = 0)
    (t : ℝ≥0) : k t = upperRegulator z u t := by
  apply lowerRegulator_unique_at (-z) (-u) k hk hk0
  · intro s
    simp only [ContinuousMap.neg_apply]
    have h := hwall s
    linarith
  · have heq : {s | (-u) s < (-z) s + k s} = {s | z s - k s < u s} := by
      ext s
      simp only [Set.mem_ofPred_eq, ContinuousMap.neg_apply]
      constructor <;> intro h <;> linarith
    rw [heq]
    exact hsupport

theorem upperRegulator_unique (z u k : C(ℝ≥0, ℝ)) (hk : Monotone k)
    (hk0 : k 0 = 0) (hwall : ∀ t, z t - k t ≤ u t)
    (hsupport : (continuousCorrectionStieltjes k hk).measure {t | z t - k t < u t} = 0) :
    (k : ℝ≥0 → ℝ) = upperRegulator z u :=
  funext (upperRegulator_unique_at z u k hk hk0 hwall hsupport)

end InterlacingDiffusions.Reflection
