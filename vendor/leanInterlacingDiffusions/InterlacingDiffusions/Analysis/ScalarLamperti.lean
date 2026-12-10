module

public import InterlacingDiffusions.Analysis.ScalarResolventPrimitive
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! The genuine local Lamperti primitive under exact scalar (R). -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped NNReal Topology Interval
namespace InterlacingDiffusions

def scalarLampertiSlope (a : ℝ → ℝ) (z : ℝ) : ℝ := (Real.sqrt (2*a z))⁻¹

def scalarLampertiPrimitive (a : ℝ → ℝ) (c z : ℝ) : ℝ := ∫r in c..z, scalarLampertiSlope a r

namespace ScalarDiffusionRegularOn
variable {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
include R

lemma lampertiSlope_contDiffOn : ContDiffOn ℝ 1 (scalarLampertiSlope a) I := by
  apply ContDiffOn.inv
  · apply ContDiffOn.sqrt (contDiffOn_const.mul R.diffusion)
    intro z hz
    exact (mul_pos (by norm_num) (R.positive z hz)).ne'
  · intro z hz
    exact (Real.sqrt_pos.mpr (mul_pos (by norm_num) (R.positive z hz))).ne'

theorem hasDerivAt_lampertiPrimitive {c z : ℝ} (hc : c∈I) (hz : z∈I) :
    HasDerivAt (scalarLampertiPrimitive a c) (scalarLampertiSlope a z) z := by
  have h := R.lampertiSlope_contDiffOn.continuousOn
  exact intervalIntegral.integral_hasDerivAt_right
    ((h.mono (R.ordConnected.uIcc_subset hc hz)).intervalIntegrable)
    (h.stronglyMeasurableAtFilter R.isOpen z hz) (h.continuousAt (R.isOpen.mem_nhds hz))

theorem lampertiPrimitive_contDiffOn {c : ℝ} (hc : c∈I) :
    ContDiffOn ℝ 2 (scalarLampertiPrimitive a c) I := by
  rw [show (2:WithTop ℕ∞)=1+1 from rfl,contDiffOn_succ_iff_deriv_of_isOpen R.isOpen]
  refine ⟨fun z hz => (R.hasDerivAt_lampertiPrimitive hc hz).differentiableAt.differentiableWithinAt,
    by norm_num,?_⟩
  exact R.lampertiSlope_contDiffOn.congr (fun z hz => (R.hasDerivAt_lampertiPrimitive hc hz).deriv)

theorem lampertiPrimitive_normalizes_noise {c z : ℝ} (hc : c∈I) (hz : z∈I) :
    deriv (scalarLampertiPrimitive a c) z * Real.sqrt (2*a z)=1 := by
  rw [(R.hasDerivAt_lampertiPrimitive hc hz).deriv]
  exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (mul_pos (by norm_num) (R.positive z hz))).ne'

/-- The transformed drift is actually continuous, hence bounded on every
compact interval in the source domain. No a″ or drift derivative is used. -/
theorem lamperti_generator_continuousOn {c : ℝ} (hc : c∈I) :
    ContinuousOn (scalarDiffusionGenerator a b (scalarLampertiPrimitive a c)) I := by
  have hφ := R.lampertiPrimitive_contDiffOn hc
  have hd : ContDiffOn ℝ 1 (deriv (scalarLampertiPrimitive a c)) I :=
    (contDiffOn_succ_iff_deriv_of_isOpen R.isOpen).mp hφ |>.2.2
  exact (R.diffusion.continuousOn.mul (hd.continuousOn_deriv_of_isOpen R.isOpen le_rfl)).add
    (R.drift.mul hd.continuousOn)

theorem exists_lamperti_generator_bound {c l u : ℝ} (hc : c∈I) (hseg : Icc l u⊆I) :
    ∃ D : ℝ≥0, ∀z∈Icc l u, |scalarDiffusionGenerator a b (scalarLampertiPrimitive a c) z|≤(D:ℝ) := by
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn ((R.lamperti_generator_continuousOn hc).mono hseg)
  exact ⟨⟨max D 0,le_max_right _ _⟩,fun z hz => (hD z hz).trans (le_max_left _ _)⟩

end ScalarDiffusionRegularOn
end InterlacingDiffusions
