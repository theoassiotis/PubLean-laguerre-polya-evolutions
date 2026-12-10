module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Interior scale and speed from Definition 2.1 of arXiv:1607.07182v3,
pp. 5–6. The domain is an arbitrary open interval, including unbounded ones.
Only (R) is used. These are deterministic analytic constructions; no transition
law, endpoint classification, or boundary-domain assertion is made. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped Topology
namespace InterlacingDiffusions

/-- The exact interior regularity assumption (R), expressed on an open interval. -/
structure ScalarDiffusionRegularOn (a b : ℝ → ℝ) (I : Set ℝ) : Prop where
  isOpen : IsOpen I
  ordConnected : OrdConnected I
  diffusion : ContDiffOn ℝ 1 a I
  positive : ∀ x ∈ I, 0 < a x
  drift : ContinuousOn b I

/-- A positive multiplicative normalization is kept explicit. -/
def scalarScaleDensity (a b : ℝ → ℝ) (c k x : ℝ) : ℝ :=
  k * Real.exp (-(∫ y in c..x, b y / a y))

/-- Source speed density, with the convention `L = a ∂² + b ∂`. -/
def scalarSpeedDensity (a b : ℝ → ℝ) (c k x : ℝ) : ℝ :=
  1 / (a x * scalarScaleDensity a b c k x)

/-- Primitives vanish at the chosen interior basepoint. -/
def scalarScalePrimitive (a b : ℝ → ℝ) (c k x : ℝ) : ℝ :=
  ∫ y in c..x, scalarScaleDensity a b c k y

def scalarSpeedPrimitive (a b : ℝ → ℝ) (c k x : ℝ) : ℝ :=
  ∫ y in c..x, scalarSpeedDensity a b c k y

@[simp] theorem scalarScaleDensity_base (a b : ℝ → ℝ) (c k : ℝ) :
    scalarScaleDensity a b c k c = k := by simp [scalarScaleDensity]

@[simp] theorem scalarScalePrimitive_base (a b : ℝ → ℝ) (c k : ℝ) :
    scalarScalePrimitive a b c k c = 0 := by simp [scalarScalePrimitive]

@[simp] theorem scalarSpeedPrimitive_base (a b : ℝ → ℝ) (c k : ℝ) :
    scalarSpeedPrimitive a b c k c = 0 := by simp [scalarSpeedPrimitive]

theorem scalarScaleDensity_pos (a b : ℝ → ℝ) (c : ℝ) {k : ℝ} (hk : 0 < k) (x : ℝ) :
    0 < scalarScaleDensity a b c k x := mul_pos hk (Real.exp_pos _)

namespace ScalarDiffusionRegularOn
variable {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
include R

theorem ratio_continuousOn : ContinuousOn (fun x => b x / a x) I :=
  R.drift.div R.diffusion.continuousOn (fun x hx => (R.positive x hx).ne')

theorem hasDerivAt_ratioPrimitive {c x : ℝ} (hc : c ∈ I) (hx : x ∈ I) :
    HasDerivAt (fun u => ∫ y in c..u, b y / a y) (b x / a x) x := by
  have hcont := R.ratio_continuousOn.continuousAt (R.isOpen.mem_nhds hx)
  exact intervalIntegral.integral_hasDerivAt_right
    ((R.ratio_continuousOn.mono (R.ordConnected.uIcc_subset hc hx)).intervalIntegrable)
    (ContinuousOn.stronglyMeasurableAtFilter R.isOpen R.ratio_continuousOn x hx) hcont

theorem hasDerivAt_scaleDensity {c x : ℝ} (hc : c ∈ I) (hx : x ∈ I) (k : ℝ) :
    HasDerivAt (scalarScaleDensity a b c k)
      (-(b x / a x) * scalarScaleDensity a b c k x) x := by
  unfold scalarScaleDensity
  convert ((R.hasDerivAt_ratioPrimitive hc hx).neg.exp.const_mul k) using 1
  dsimp
  ring

theorem scaleDensity_continuousOn {c : ℝ} (hc : c ∈ I) (k : ℝ) :
    ContinuousOn (scalarScaleDensity a b c k) I :=
  fun _x hx => (R.hasDerivAt_scaleDensity hc hx k).continuousAt.continuousWithinAt

theorem speedDensity_pos {c k x : ℝ} (hk : 0 < k) (hx : x ∈ I) :
    0 < scalarSpeedDensity a b c k x :=
  one_div_pos.mpr (mul_pos (R.positive x hx) (scalarScaleDensity_pos a b c hk x))

theorem speedDensity_continuousOn {c : ℝ} (hc : c ∈ I) {k : ℝ} (hk : 0 < k) :
    ContinuousOn (scalarSpeedDensity a b c k) I := by
  apply continuousOn_const.div (R.diffusion.continuousOn.mul (R.scaleDensity_continuousOn hc k))
  intro x hx
  exact (mul_pos (R.positive x hx) (scalarScaleDensity_pos a b c hk x)).ne'

theorem hasDerivAt_scalePrimitive {c x : ℝ} (hc : c ∈ I) (hx : x ∈ I) (k : ℝ) :
    HasDerivAt (scalarScalePrimitive a b c k) (scalarScaleDensity a b c k x) x := by
  have hcont := (R.scaleDensity_continuousOn hc k).continuousAt (R.isOpen.mem_nhds hx)
  exact intervalIntegral.integral_hasDerivAt_right
    (((R.scaleDensity_continuousOn hc k).mono
      (R.ordConnected.uIcc_subset hc hx)).intervalIntegrable)
    (ContinuousOn.stronglyMeasurableAtFilter R.isOpen (R.scaleDensity_continuousOn hc k) x hx) hcont

theorem hasDerivAt_speedPrimitive {c x : ℝ} (hc : c ∈ I) (hx : x ∈ I)
    {k : ℝ} (hk : 0 < k) :
    HasDerivAt (scalarSpeedPrimitive a b c k) (scalarSpeedDensity a b c k x) x := by
  have hcont := (R.speedDensity_continuousOn hc hk).continuousAt (R.isOpen.mem_nhds hx)
  exact intervalIntegral.integral_hasDerivAt_right
    (((R.speedDensity_continuousOn hc hk).mono
      (R.ordConnected.uIcc_subset hc hx)).intervalIntegrable)
    (ContinuousOn.stronglyMeasurableAtFilter R.isOpen (R.speedDensity_continuousOn hc hk) x hx) hcont

theorem hasDerivAt_speedDensity {c x : ℝ} (hc : c ∈ I) (hx : x ∈ I)
    {k : ℝ} (hk : 0 < k) :
    HasDerivAt (scalarSpeedDensity a b c k)
      (-((deriv a x - b x) / a x) * scalarSpeedDensity a b c k x) x := by
  have ha := (R.diffusion.differentiableOn_one x hx).differentiableAt (R.isOpen.mem_nhds hx)
  have hs := R.hasDerivAt_scaleDensity hc hx k
  have hne : a x * scalarScaleDensity a b c k x ≠ 0 :=
    (mul_pos (R.positive x hx) (scalarScaleDensity_pos a b c hk x)).ne'
  unfold scalarSpeedDensity
  simp only [one_div]
  convert (ha.hasDerivAt.mul hs).inv hne using 1
  have ha0 := (R.positive x hx).ne'
  have hs0 := (scalarScaleDensity_pos a b c hk x).ne'
  simp only [Pi.mul_apply]
  field_simp
  ring

/-- Logarithmic derivative of the actual positive scale density. -/
theorem hasDerivAt_logScaleDensity {c x : ℝ} (hc : c ∈ I) (hx : x ∈ I)
    {k : ℝ} (hk : 0 < k) :
    HasDerivAt (fun u => Real.log (scalarScaleDensity a b c k u)) (-(b x / a x)) x := by
  convert (R.hasDerivAt_scaleDensity hc hx k).log
    (scalarScaleDensity_pos a b c hk x).ne' using 1
  field_simp [(R.positive x hx).ne', (scalarScaleDensity_pos a b c hk x).ne']

/-- The dual logarithmic derivative has drift `a′-b`. -/
theorem hasDerivAt_logSpeedDensity {c x : ℝ} (hc : c ∈ I) (hx : x ∈ I)
    {k : ℝ} (hk : 0 < k) :
    HasDerivAt (fun u => Real.log (scalarSpeedDensity a b c k u))
      (-((deriv a x - b x) / a x)) x := by
  convert (R.hasDerivAt_speedDensity hc hx hk).log (R.speedDensity_pos hk hx).ne' using 1
  field_simp [(R.positive x hx).ne', (R.speedDensity_pos hk hx).ne']

/-- (R) is preserved by the interior dual drift. -/
theorem dual : ScalarDiffusionRegularOn a (fun x => deriv a x - b x) I where
  isOpen := R.isOpen
  ordConnected := R.ordConnected
  diffusion := R.diffusion
  positive := R.positive
  drift := (R.diffusion.continuousOn_deriv_of_isOpen R.isOpen le_rfl).sub R.drift

/-- The actual scale density is C¹ under (R), with no stronger smoothness assumed. -/
theorem scaleDensity_contDiffOn {c : ℝ} (hc : c ∈ I) (k : ℝ) :
    ContDiffOn ℝ 1 (scalarScaleDensity a b c k) I := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen R.isOpen]
  refine ⟨fun x hx => (R.hasDerivAt_scaleDensity hc hx k).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  rw [contDiffOn_zero]
  apply (R.ratio_continuousOn.neg.mul (R.scaleDensity_continuousOn hc k)).congr
  intro x hx
  exact (R.hasDerivAt_scaleDensity hc hx k).deriv

/-- Integrating the genuine logarithmic derivative fixes the dual normalization. -/
theorem integral_dualRatio {c x : ℝ} (hc : c ∈ I) (hx : x ∈ I)
    {k : ℝ} (hk : 0 < k) :
    -(∫ y in c..x, (deriv a y - b y) / a y) =
      Real.log (scalarSpeedDensity a b c k x) - Real.log (scalarSpeedDensity a b c k c) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y hy => R.hasDerivAt_logSpeedDensity hc (R.ordConnected.uIcc_subset hc hx hy) hk)
    ((R.dual.ratio_continuousOn.neg.mono (R.ordConnected.uIcc_subset hc hx)).intervalIntegrable)
  simpa only [intervalIntegral.integral_neg] using h

/-- With the compatible basepoint multiplier, the dual scale density is
exactly the original speed density. A unit multiplier on both sides would
incorrectly omit the factor `a c`. -/
theorem dual_scaleDensity {c x : ℝ} (hc : c ∈ I) (hx : x ∈ I)
    {k : ℝ} (hk : 0 < k) :
    scalarScaleDensity a (fun y => deriv a y - b y) c (1 / (a c * k)) x =
      scalarSpeedDensity a b c k x := by
  have hmc : scalarSpeedDensity a b c k c = 1 / (a c * k) := by
    simp [scalarSpeedDensity]
  unfold scalarScaleDensity
  rw [R.integral_dualRatio hc hx hk, Real.exp_sub,
    Real.exp_log (R.speedDensity_pos hk hx), Real.exp_log (R.speedDensity_pos hk hc), hmc]
  have h0 : 1 / (a c * k) ≠ 0 := (one_div_pos.mpr (mul_pos (R.positive c hc) hk)).ne'
  field_simp [(R.positive c hc).ne', hk.ne']

/-- The second compatible swap is exact, including multiplicative constants. -/
theorem dual_speedDensity {c x : ℝ} (hc : c ∈ I) (hx : x ∈ I)
    {k : ℝ} (hk : 0 < k) :
    scalarSpeedDensity a (fun y => deriv a y - b y) c (1 / (a c * k)) x =
      scalarScaleDensity a b c k x := by
  unfold scalarSpeedDensity
  rw [R.dual_scaleDensity hc hx hk]
  unfold scalarSpeedDensity
  field_simp [(R.positive x hx).ne', (scalarScaleDensity_pos a b c hk x).ne']

/-- Normalized dual scale and original speed primitives agree pointwise. -/
theorem dual_scalePrimitive {c x : ℝ} (hc : c ∈ I) (hx : x ∈ I)
    {k : ℝ} (hk : 0 < k) :
    scalarScalePrimitive a (fun y => deriv a y - b y) c (1 / (a c * k)) x =
      scalarSpeedPrimitive a b c k x := by
  apply intervalIntegral.integral_congr
  intro y hy
  exact R.dual_scaleDensity hc (R.ordConnected.uIcc_subset hc hx hy) hk

/-- Normalized dual speed and original scale primitives agree pointwise. -/
theorem dual_speedPrimitive {c x : ℝ} (hc : c ∈ I) (hx : x ∈ I)
    {k : ℝ} (hk : 0 < k) :
    scalarSpeedPrimitive a (fun y => deriv a y - b y) c (1 / (a c * k)) x =
      scalarScalePrimitive a b c k x := by
  apply intervalIntegral.integral_congr
  intro y hy
  exact R.dual_speedDensity hc (R.ordConnected.uIcc_subset hc hx hy) hk

end ScalarDiffusionRegularOn
end InterlacingDiffusions
