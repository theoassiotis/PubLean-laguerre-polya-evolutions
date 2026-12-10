module

public import InterlacingDiffusions.Analysis.YWModulus

/-! A continuous reciprocal envelope for a possibly discontinuous source YW
modulus. Positive-interval averaging preserves the reciprocal bound and the
near-zero divergent integral. No continuity of ρ is assumed. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal
namespace InterlacingDiffusions.Analysis
namespace YWModulusData

variable {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
include hρ

lemma reciprocal_antitone : AntitoneOn (fun x => 1 / ρ x) (Ioi 0) := by
  intro x hx y hy hxy
  exact one_div_le_one_div_of_le (hρ.positive x hx) (hρ.monotone hx hy hxy)

lemma reciprocal_intervalIntegrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun x => 1 / ρ x) volume a b := by
  apply AntitoneOn.intervalIntegrable
  apply hρ.reciprocal_antitone.mono
  intro x hx
  exact lt_of_lt_of_le (lt_min ha hb) hx.1

/-- Averaging over `[x,2x]` gives a continuous reciprocal minorant on the
strict positive half-line, including when ρ has jump discontinuities. -/
def reciprocalEnvelope (ρ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ u in x..2 * x, 1 / ρ u) / x

lemma reciprocalEnvelope_bounds {x : ℝ} (hx : 0 < x) :
    1 / ρ (2 * x) ≤ reciprocalEnvelope ρ x ∧ reciprocalEnvelope ρ x ≤ 1 / ρ x := by
  have hi := hρ.reciprocal_intervalIntegrable hx (by positivity : 0 < 2 * x)
  have hlow := intervalIntegral.integral_mono_on (μ := volume) (show x ≤ 2 * x by linarith)
    (continuous_const.intervalIntegrable x (2 * x)) hi
    (fun u (hu : u ∈ Icc x (2 * x)) =>
      hρ.reciprocal_antitone (hx.trans_le hu.1) (show 0 < 2 * x by positivity) hu.2)
  have hupp := intervalIntegral.integral_mono_on (μ := volume) (show x ≤ 2 * x by linarith)
    hi (continuous_const.intervalIntegrable x (2 * x))
    (fun u (hu : u ∈ Icc x (2 * x)) =>
      hρ.reciprocal_antitone hx (hx.trans_le hu.1) hu.1)
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hlow hupp
  constructor
  · rw [reciprocalEnvelope, le_div_iff₀ hx]
    nlinarith
  · rw [reciprocalEnvelope, div_le_iff₀ hx]
    nlinarith

lemma reciprocalEnvelope_pos {x : ℝ} (hx : 0 < x) : 0 < reciprocalEnvelope ρ x :=
  (one_div_pos.mpr (hρ.positive (2 * x) (by positivity))).trans_le
    (hρ.reciprocalEnvelope_bounds hx).1

lemma reciprocalEnvelope_budget {x : ℝ} (hx : 0 < x) :
    reciprocalEnvelope ρ x * ρ x ≤ 1 := by
  have h := mul_le_mul_of_nonneg_right (hρ.reciprocalEnvelope_bounds hx).2
    (hρ.positive x hx).le
  simpa [ne_of_gt (hρ.positive x hx)] using h

lemma reciprocalEnvelope_continuousAt {x : ℝ} (hx : 0 < x) :
    ContinuousAt (reciprocalEnvelope ρ) x := by
  let a := x / 2
  have ha : 0 < a := by dsimp [a]; positivity
  let f : ℝ → ℝ := fun u => 1 / ρ (max a u)
  have hf : Antitone f := by
    intro u v huv
    exact hρ.reciprocal_antitone (ha.trans_le (le_max_left _ _))
      (ha.trans_le (le_max_left _ _)) (max_le_max_left a huv)
  have hi : ∀ u v, IntervalIntegrable f volume u v := fun u v => hf.intervalIntegrable
  have hF : Continuous (fun u => ∫ v in (0 : ℝ)..u, f v) :=
    intervalIntegral.continuous_primitive hi 0
  have hnum : Continuous (fun u => ∫ v in u..2 * u, f v) := by
    have heq : (fun u => ∫ v in u..2 * u, f v) =
        fun u => (∫ v in (0 : ℝ)..2 * u, f v) - ∫ v in (0 : ℝ)..u, f v := by
      funext u
      have h := intervalIntegral.integral_add_adjacent_intervals (hi 0 u) (hi u (2 * u))
      linarith
    rw [heq]
    exact (hF.comp (continuous_const.mul continuous_id)).sub hF
  have hc : ContinuousAt (fun u => (∫ v in u..2 * u, f v) / u) x :=
    hnum.continuousAt.div continuousAt_id hx.ne'
  apply hc.congr_of_eventuallyEq
  filter_upwards [eventually_ge_nhds (show a < x by dsimp [a]; linarith)] with u hu
  dsimp [reciprocalEnvelope]
  congr 1
  apply intervalIntegral.integral_congr
  intro v hv
  have hu0 : 0 ≤ u := ha.le.trans hu
  have hvu : u ≤ v := (uIcc_of_le (show u ≤ 2 * u by linarith) ▸ hv).1
  dsimp [f]
  rw [max_eq_right (hu.trans hvu)]

lemma reciprocalEnvelope_continuousOn : ContinuousOn (reciprocalEnvelope ρ) (Ioi 0) :=
  fun _ hx => (hρ.reciprocalEnvelope_continuousAt hx).continuousWithinAt

lemma reciprocalEnvelope_intervalIntegrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (reciprocalEnvelope ρ) volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply hρ.reciprocalEnvelope_continuousOn.mono
  intro x hx
  exact lt_of_lt_of_le (lt_min ha hb) hx.1

lemma reciprocalEnvelope_diverges {b : ℝ} (hb : 0 < b) (M : ℝ) :
    ∃ a, 0 < a ∧ a < b ∧ M < ∫ x in a..b, reciprocalEnvelope ρ x := by
  obtain ⟨a, ha, hab, hM⟩ := hρ.reciprocal_diverges (2 * b) (by positivity) (2 * M)
  refine ⟨a / 2, by positivity, by linarith, ?_⟩
  have hf : IntervalIntegrable (fun x => 1 / ρ (2 * x)) volume (a / 2) b := by
    apply AntitoneOn.intervalIntegrable
    intro x hx y hy hxy
    have hx0 : 0 < x := lt_of_lt_of_le (lt_min (by positivity : 0 < a / 2) hb) hx.1
    have hy0 : 0 < y := lt_of_lt_of_le (lt_min (by positivity : 0 < a / 2) hb) hy.1
    exact hρ.reciprocal_antitone (by change 0 < 2 * x; positivity)
      (by change 0 < 2 * y; positivity) (by linarith)
  have hle := intervalIntegral.integral_mono_on (μ := volume) (show a / 2 ≤ b by linarith)
    hf (hρ.reciprocalEnvelope_intervalIntegrable (by positivity) hb)
    (fun x (hx : x ∈ Icc (a / 2) b) =>
      (hρ.reciprocalEnvelope_bounds (show 0 < x by linarith [hx.1])).1)
  have heq := intervalIntegral.integral_comp_mul_left (fun x => 1 / ρ x)
    (a := a / 2) (b := b) (by norm_num : (2 : ℝ) ≠ 0)
  norm_num at heq
  rw [show 2 * (a / 2) = a by ring] at heq
  simp only [one_div] at hle hM
  rw [heq] at hle
  nlinarith

/-- A globally continuous extension of the reciprocal envelope above any
positive cutoff. The clipping affects only the auxiliary extension. -/
def clippedEnvelope (ρ : ℝ → ℝ) (a x : ℝ) : ℝ :=
  (∫ u in x..2 * x, 1 / ρ (max a u)) / max a x

lemma clippedEnvelope_continuous {a : ℝ} (ha : 0 < a) :
    Continuous (clippedEnvelope ρ a) := by
  let f : ℝ → ℝ := fun u => 1 / ρ (max a u)
  have hf : Antitone f := by
    intro u v huv
    exact hρ.reciprocal_antitone (ha.trans_le (le_max_left _ _))
      (ha.trans_le (le_max_left _ _)) (max_le_max_left a huv)
  have hi : ∀ u v, IntervalIntegrable f volume u v := fun u v => hf.intervalIntegrable
  have hF : Continuous (fun u => ∫ v in (0 : ℝ)..u, f v) :=
    intervalIntegral.continuous_primitive hi 0
  have hnum : Continuous (fun u => ∫ v in u..2 * u, f v) := by
    have heq : (fun u => ∫ v in u..2 * u, f v) =
        fun u => (∫ v in (0 : ℝ)..2 * u, f v) - ∫ v in (0 : ℝ)..u, f v := by
      funext u
      have h := intervalIntegral.integral_add_adjacent_intervals (hi 0 u) (hi u (2 * u))
      linarith
    rw [heq]
    exact (hF.comp (continuous_const.mul continuous_id)).sub hF
  exact hnum.div (continuous_const.max continuous_id)
    (fun x => ne_of_gt (ha.trans_le (le_max_left a x)))

lemma clippedEnvelope_eq {a x : ℝ} (ha : 0 < a) (hx : a ≤ x) :
    clippedEnvelope ρ a x = reciprocalEnvelope ρ x := by
  have hx0 : 0 < x := ha.trans_le hx
  dsimp [clippedEnvelope, reciprocalEnvelope]
  rw [max_eq_right hx]
  congr 1
  apply intervalIntegral.integral_congr
  intro u hu
  have hxu : x ≤ u := (uIcc_of_le (show x ≤ 2 * x by linarith) ▸ hu).1
  dsimp only
  rw [max_eq_right (hx.trans hxu)]

end YWModulusData
end InterlacingDiffusions.Analysis
