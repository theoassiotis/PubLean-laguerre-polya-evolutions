module

public import InterlacingDiffusions.Analysis.YWModulusEnvelope

/-! Literal compact cutoffs for the continuous reciprocal envelope. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal
namespace InterlacingDiffusions.Analysis
namespace YWModulusData

/-- Continuous clipping to `[0,1]`. -/
def unitClip (t : ℝ) : ℝ := max 0 (min 1 t)

lemma unitClip_continuous : Continuous unitClip :=
  continuous_const.max (continuous_const.min continuous_id)

lemma unitClip_nonneg (t : ℝ) : 0 ≤ unitClip t := le_max_left _ _
lemma unitClip_le_one (t : ℝ) : unitClip t ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

lemma unitClip_eq_zero {t : ℝ} (ht : t ≤ 0) : unitClip t = 0 :=
  max_eq_left ((min_le_right _ _).trans ht)

lemma unitClip_eq_one {t : ℝ} (ht : 1 ≤ t) : unitClip t = 1 := by
  rw [unitClip, min_eq_left ht, max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]

/-- Equals one on `[a,b]`, vanishes outside `(a/2,2b)`, and takes values in
`[0,1]` when `0<a<b`. -/
def reciprocalCutoff (a b x : ℝ) : ℝ :=
  unitClip (2 * x / a - 1) * unitClip (2 - x / b)

lemma reciprocalCutoff_continuous (a b : ℝ) : Continuous (reciprocalCutoff a b) :=
  (unitClip_continuous.comp ((continuous_const.mul continuous_id).div_const a |>.sub continuous_const)).mul
    (unitClip_continuous.comp (continuous_const.sub (continuous_id.div_const b)))

lemma reciprocalCutoff_nonneg (a b x : ℝ) : 0 ≤ reciprocalCutoff a b x :=
  mul_nonneg (unitClip_nonneg _) (unitClip_nonneg _)

lemma reciprocalCutoff_le_one (a b x : ℝ) : reciprocalCutoff a b x ≤ 1 := by
  exact (mul_le_mul (unitClip_le_one _) (unitClip_le_one _)
    (unitClip_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).trans (by norm_num)

lemma reciprocalCutoff_zero_left {a b x : ℝ} (ha : 0 < a) (hx : x ≤ a / 2) :
    reciprocalCutoff a b x = 0 := by
  have ht : 2 * x / a - 1 ≤ 0 := by
    rw [sub_nonpos, div_le_one ha]
    linarith
  rw [reciprocalCutoff, unitClip_eq_zero ht, zero_mul]

lemma reciprocalCutoff_zero_right {a b x : ℝ} (hb : 0 < b) (hx : 2 * b ≤ x) :
    reciprocalCutoff a b x = 0 := by
  have ht : 2 - x / b ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ hb]
    exact hx
  rw [reciprocalCutoff, unitClip_eq_zero ht, mul_zero]

lemma reciprocalCutoff_one {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : x ∈ Icc a b) : reciprocalCutoff a b x = 1 := by
  have ht : 1 ≤ 2 * x / a - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ ha]
    linarith [hx.1]
  have hu : 1 ≤ 2 - x / b := by
    rw [le_sub_iff_add_le]
    have hdiv : x / b ≤ 1 := (div_le_one hb).mpr hx.2
    linarith
  rw [reciprocalCutoff, unitClip_eq_one ht, unitClip_eq_one hu, mul_one]

/-- Globally continuous, compactly supported, unnormalized positive curvature.
The auxiliary clipped envelope agrees with the real one wherever the cutoff
can be nonzero. -/
def rawCurvature (ρ : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  reciprocalCutoff a b x * clippedEnvelope ρ (a / 2) x

variable {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
include hρ

lemma rawCurvature_continuous {a b : ℝ} (ha : 0 < a) :
    Continuous (rawCurvature ρ a b) :=
  (reciprocalCutoff_continuous a b).mul (hρ.clippedEnvelope_continuous (by positivity))

lemma rawCurvature_eq {a b x : ℝ} (ha : 0 < a) (hx : a / 2 ≤ x) :
    rawCurvature ρ a b x = reciprocalCutoff a b x * reciprocalEnvelope ρ x := by
  rw [rawCurvature, hρ.clippedEnvelope_eq (by positivity) hx]

lemma rawCurvature_zero_left {a b x : ℝ} (ha : 0 < a) (hx : x ≤ a / 2) :
    rawCurvature ρ a b x = 0 := by
  rw [rawCurvature, reciprocalCutoff_zero_left ha hx, zero_mul]

lemma rawCurvature_zero_right {a b x : ℝ} (hb : 0 < b) (hx : 2 * b ≤ x) :
    rawCurvature ρ a b x = 0 := by
  rw [rawCurvature, reciprocalCutoff_zero_right hb hx, zero_mul]

lemma rawCurvature_nonneg {a b : ℝ} (ha : 0 < a) (x : ℝ) :
    0 ≤ rawCurvature ρ a b x := by
  by_cases hx : x ≤ a / 2
  · rw [hρ.rawCurvature_zero_left ha hx]
  · rw [hρ.rawCurvature_eq ha (le_of_not_ge hx)]
    exact mul_nonneg (reciprocalCutoff_nonneg a b x)
      (hρ.reciprocalEnvelope_pos (by linarith)).le

lemma rawCurvature_budget {a b : ℝ} (ha : 0 < a) (x : ℝ) (hx : 0 < x) :
    rawCurvature ρ a b x * ρ x ≤ 1 := by
  by_cases hxa : x ≤ a / 2
  · rw [hρ.rawCurvature_zero_left ha hxa, zero_mul]
    norm_num
  · rw [hρ.rawCurvature_eq ha (le_of_not_ge hxa)]
    have hg := hρ.reciprocalEnvelope_budget hx
    have hg0 := mul_nonneg (hρ.reciprocalEnvelope_pos hx).le (hρ.positive x hx).le
    calc
      reciprocalCutoff a b x * reciprocalEnvelope ρ x * ρ x =
          reciprocalCutoff a b x * (reciprocalEnvelope ρ x * ρ x) := by ring
      _ ≤ 1 * (reciprocalEnvelope ρ x * ρ x) :=
        mul_le_mul_of_nonneg_right (reciprocalCutoff_le_one a b x) hg0
      _ ≤ 1 := by simpa using hg

lemma rawCurvature_plateau {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Icc a b) :
    rawCurvature ρ a b x = reciprocalEnvelope ρ x := by
  rw [hρ.rawCurvature_eq ha (by linarith [hx.1]), reciprocalCutoff_one ha hb hx, one_mul]

lemma rawCurvature_mass_lower {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (∫ x in a..b, reciprocalEnvelope ρ x) ≤ ∫ x in (0 : ℝ)..2 * b, rawCurvature ρ a b x := by
  have hb : 0 < b := ha.trans hab
  have heq : (∫ x in a..b, reciprocalEnvelope ρ x) = ∫ x in a..b, rawCurvature ρ a b x := by
    apply intervalIntegral.integral_congr
    intro x hx
    exact (hρ.rawCurvature_plateau ha hb (uIcc_of_le hab.le ▸ hx)).symm
  rw [heq]
  exact intervalIntegral.integral_mono_interval ha.le hab.le (by linarith)
    (Filter.Eventually.of_forall fun x => hρ.rawCurvature_nonneg ha x)
    ((hρ.rawCurvature_continuous ha).intervalIntegrable (μ := volume) 0 (2 * b))

end YWModulusData
end InterlacingDiffusions.Analysis
