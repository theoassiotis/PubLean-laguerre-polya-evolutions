module

public import InterlacingDiffusions.Analysis.ScalarDiffusionStopped
public import InterlacingDiffusions.Analysis.ScalarDiffusionC2Extension

/-! Exact preservation of the actual bounded first-exit clock by inverse scale,
using only agreement on the stopped compact prefix. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal
open LaguerreGeneral.Internal
namespace InterlacingDiffusions
namespace Stochastic

/-- Two continuous sensors with equivalent nonpositive events through the
first sensor's actual exit have exactly the same bounded first exit. Nothing
is required of the second sensor beyond that prefix. -/
theorem boundedClosedExitTime_eq_of_prefix {Ω : Type*}
    (f g : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω)
    (hf : Continuous (fun t => f t ω)) (hg : Continuous (fun t => g t ω))
    (heq : ∀ t, t ≤ boundedClosedExitTime f T ω → (f t ω ≤ 0 ↔ g t ω ≤ 0)) :
    boundedClosedExitTime f T ω = boundedClosedExitTime g T ω := by
  apply le_antisymm
  · by_contra h
    have hgf : boundedClosedExitTime g T ω < boundedClosedExitTime f T ω := lt_of_not_ge h
    have hgt : boundedClosedExitTime g T ω < T := hgf.trans_le (boundedClosedExitTime_le f T ω)
    have hg0 := boundedClosedExitTime_touch g T ω hg hgt
    have hf0 := (heq _ hgf.le).mpr hg0
    exact (not_le_of_gt (boundedClosedExitTime_before f T ω _ hgf)) hf0
  · by_cases hft : boundedClosedExitTime f T ω < T
    · apply csInf_le ⟨0, fun _ _ => bot_le⟩
      exact Or.inl ⟨(boundedClosedExitTime_le f T ω),
        (heq _ le_rfl).mp (boundedClosedExitTime_touch f T ω hf hft)⟩
    · exact (boundedClosedExitTime_le g T ω).trans (le_of_not_gt hft)

end Stochastic

namespace ScalarDiffusionRegularOn
variable {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
include R

/-- Positivity of the literal interior sensor is preserved by the actual
inverse-scale map on the actual scale image. -/
theorem inverseScale_sensor_pos_iff {c k l u z : ℝ} (hc : c ∈ I) (hk : 0 < k)
    (hl : l ∈ I) (hu : u ∈ I) (hz : z ∈ scalarScalePrimitive a b c k '' I) :
    0 < min (scalarScaleInverse a b I c k z-l) (u-scalarScaleInverse a b I c k z) ↔
      0 < min (z-scalarScalePrimitive a b c k l) (scalarScalePrimitive a b c k u-z) := by
  have hx := scaleInverse_mem hz
  have hm := R.scalePrimitive_strictMonoOn hc hk
  have he := scale_scaleInverse hz
  have hleft := hm.lt_iff_lt hl hx
  have hright := hm.lt_iff_lt hx hu
  rw [he] at hleft hright
  simpa only [lt_min_iff, sub_pos] using (hleft.symm.and hright.symm)

/-- A globally smooth inverse extension has precisely the original spatial
exit clock, as soon as it agrees with inverse scale through the scale exit. -/
theorem inverseScale_exit_eq {Ω : Type*} (Z : ℝ≥0 → Ω → ℝ)
    (hZc : ∀ ω, Continuous (fun t => Z t ω))
    {c k l u : ℝ} (hc : c ∈ I) (hk : 0 < k) (hl : l ∈ I) (hu : u ∈ I)
    (g : ℝ → ℝ) (hgc : Continuous g) (T : ℝ≥0)
    (hprefix : ∀ ω t, t ≤ Stochastic.scalarInteriorExit Z
      (scalarScalePrimitive a b c k l) (scalarScalePrimitive a b c k u) T ω →
      Z t ω ∈ scalarScalePrimitive a b c k '' I ∧
        g (Z t ω) = scalarScaleInverse a b I c k (Z t ω)) :
    ∀ ω, Stochastic.scalarInteriorExit Z (scalarScalePrimitive a b c k l)
        (scalarScalePrimitive a b c k u) T ω =
      Stochastic.scalarInteriorExit (fun t ω => g (Z t ω)) l u T ω := by
  intro ω
  apply Stochastic.boundedClosedExitTime_eq_of_prefix _ _ T ω
    (Stochastic.scalarInteriorSensor_continuous _ _ _ ω (hZc ω))
    (Stochastic.scalarInteriorSensor_continuous _ _ _ ω (hgc.comp (hZc ω)))
  intro t ht
  obtain ⟨hz, hgz⟩ := hprefix ω t ht
  have hpos := R.inverseScale_sensor_pos_iff hc hk hl hu hz
  dsimp only [Stochastic.scalarInteriorSensor]
  rw [hgz]
  simpa only [not_lt] using (not_congr hpos).symm

end ScalarDiffusionRegularOn
end InterlacingDiffusions
