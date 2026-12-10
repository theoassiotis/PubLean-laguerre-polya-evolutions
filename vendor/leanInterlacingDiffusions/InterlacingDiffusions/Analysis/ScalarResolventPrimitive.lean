module

public import InterlacingDiffusions.Analysis.ScalarDiffusionScale
import Mathlib.Tactic

/-! Interior analytic steps of the resolvent argument for Siegmund duality
(arXiv:1607.07182v3, Appendix 6, pp.57–58). The integrated solution is the
actual speed primitive. The normalization and left flux term are explicit. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Interval

namespace InterlacingDiffusions

/-- The scalar differential expression, independently of the boundary domain. -/
def scalarDiffusionGenerator (a b u : ℝ → ℝ) (x : ℝ) : ℝ :=
  a x * deriv (deriv u) x + b x * deriv u x

def scalarScaleFlux (a b : ℝ → ℝ) (c k : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv u x / scalarScaleDensity a b c k x

def scalarSpeedIntegral (a b : ℝ → ℝ) (c k l : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in l..x, scalarSpeedDensity a b c k y * u y

namespace ScalarDiffusionRegularOn

variable {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
include R

theorem hasDerivAt_scaleFlux {u : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u I)
    {c k x : ℝ} (hc : c ∈ I) (hk : 0 < k) (hx : x ∈ I) :
    HasDerivAt (scalarScaleFlux a b c k u)
      (scalarSpeedDensity a b c k x * scalarDiffusionGenerator a b u x) x := by
  have h₂ : ContDiffAt ℝ 1 (deriv u) x :=
    (hu.contDiffAt (R.isOpen.mem_nhds hx)).derivWithin (by norm_num)
  have hda := R.hasDerivAt_scaleDensity hc hx k
  have hs := (scalarScaleDensity_pos a b c hk x).ne'
  have ha := (R.positive x hx).ne'
  convert (h₂.differentiableAt one_ne_zero).hasDerivAt.div hda hs using 1
  · rfl
  · unfold scalarSpeedDensity scalarDiffusionGenerator
    field_simp
    ring

theorem hasDerivAt_speedIntegral {u : ℝ → ℝ} (hu : ContinuousOn u I)
    {c k l x : ℝ} (hc : c ∈ I) (hk : 0 < k) (hl : l ∈ I) (hx : x ∈ I) :
    HasDerivAt (scalarSpeedIntegral a b c k l u) (scalarSpeedDensity a b c k x * u x) x := by
  have h := (R.speedDensity_continuousOn hc hk).mul hu
  exact intervalIntegral.integral_hasDerivAt_right
    ((h.mono (R.ordConnected.uIcc_subset hl hx)).intervalIntegrable)
    (h.stronglyMeasurableAtFilter R.isOpen x hx) (h.continuousAt (R.isOpen.mem_nhds hx))

/-- The dual differential expression of the speed primitive is the original
scale flux. The proof uses the actual differentiated speed density. -/
theorem dualGenerator_speedIntegral {u : ℝ → ℝ} (hu : ContDiffOn ℝ 1 u I)
    {c k l x : ℝ} (hc : c ∈ I) (hk : 0 < k) (hl : l ∈ I) (hx : x ∈ I) :
    scalarDiffusionGenerator a (fun y => deriv a y - b y)
      (scalarSpeedIntegral a b c k l u) x = scalarScaleFlux a b c k u x := by
  have hv : deriv (scalarSpeedIntegral a b c k l u) =ᶠ[𝓝 x]
      (fun y => scalarSpeedDensity a b c k y * u y) :=
    Filter.eventually_of_mem (R.isOpen.mem_nhds hx) fun _ hy => (R.hasDerivAt_speedIntegral hu.continuousOn hc hk hl hy).deriv
  have hd := (R.hasDerivAt_speedDensity hc hx hk).mul
    (((hu.contDiffAt (R.isOpen.mem_nhds hx)).differentiableAt one_ne_zero).hasDerivAt)
  have hd' : deriv (fun y => scalarSpeedDensity a b c k y * u y) x =
      (-((deriv a x - b x) / a x) * scalarSpeedDensity a b c k x) * u x +
        scalarSpeedDensity a b c k x * deriv u x := hd.deriv
  rw [scalarDiffusionGenerator, hv.deriv_eq, hd',
    (R.hasDerivAt_speedIntegral hu.continuousOn hc hk hl hx).deriv]
  simp only [scalarSpeedDensity, scalarScaleFlux]
  field_simp [(R.positive x hx).ne', (scalarScaleDensity_pos a b c hk x).ne']
  ring

/-- Scale derivative of the transformed function in the compatible dual
normalization. This is the Neumann trace of the transformed function. -/
theorem dualScaleFlux_speedIntegral {u : ℝ → ℝ} (hu : ContinuousOn u I)
    {c k l x : ℝ} (hc : c ∈ I) (hk : 0 < k) (hl : l ∈ I) (hx : x ∈ I) :
    scalarScaleFlux a (fun y => deriv a y - b y) c (1 / (a c * k))
      (scalarSpeedIntegral a b c k l u) x = u x := by
  rw [scalarScaleFlux, (R.hasDerivAt_speedIntegral hu hc hk hl hx).deriv,
    R.dual_scaleDensity hc hx hk]
  field_simp [(R.speedDensity_pos hk hx).ne']

theorem scaleFlux_sub_eq_speedIntegral {u f : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u I) (hf : ContinuousOn f I)
    {c k l x rate : ℝ} (hc : c ∈ I) (hk : 0 < k) (hl : l ∈ I) (hx : x ∈ I)
    (heq : ∀ y ∈ uIcc l x, scalarDiffusionGenerator a b u y - rate * u y = -f y) :
    scalarScaleFlux a b c k u x - scalarScaleFlux a b c k u l =
      rate * scalarSpeedIntegral a b c k l u x - scalarSpeedIntegral a b c k l f x := by
  have hI := R.ordConnected.uIcc_subset hl hx
  have hm := R.speedDensity_continuousOn hc hk
  have hmU : IntervalIntegrable (fun y => scalarSpeedDensity a b c k y * u y) volume l x :=
    ((hm.mul hu.continuousOn).mono hI).intervalIntegrable
  have hmF : IntervalIntegrable (fun y => scalarSpeedDensity a b c k y * f y) volume l x :=
    ((hm.mul hf).mono hI).intervalIntegrable
  have hd (y : ℝ) (hy : y ∈ uIcc l x) : HasDerivAt (scalarScaleFlux a b c k u)
      (rate * (scalarSpeedDensity a b c k y * u y) - scalarSpeedDensity a b c k y * f y) y := by
    convert R.hasDerivAt_scaleFlux hu hc hk (hI hy) using 1
    rw [show scalarDiffusionGenerator a b u y = rate * u y - f y by linarith [heq y hy] ]
    ring
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((hmU.const_mul rate).sub hmF)]
  rw [intervalIntegral.integral_sub (hmU.const_mul rate) hmF, intervalIntegral.integral_const_mul]
  rfl

/-- The speed primitive intertwines the two Poisson differential expressions
with the explicit left flux term. Its disappearance is precisely the left
reflecting condition. The interval is a segment of the interior domain. -/
theorem dualPoisson_speedIntegral {u f : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u I) (hf : ContinuousOn f I)
    {c k l x rate : ℝ} (hc : c ∈ I) (hk : 0 < k) (hl : l ∈ I) (hx : x ∈ I)
    (heq : ∀ y ∈ uIcc l x, scalarDiffusionGenerator a b u y - rate * u y = -f y) :
    scalarDiffusionGenerator a (fun y => deriv a y - b y) (scalarSpeedIntegral a b c k l u) x -
      rate * scalarSpeedIntegral a b c k l u x =
      scalarScaleFlux a b c k u l - scalarSpeedIntegral a b c k l f x := by
  rw [R.dualGenerator_speedIntegral (hu.of_le (by norm_num)) hc hk hl hx]
  linarith only [R.scaleFlux_sub_eq_speedIntegral hu hf hc hk hl hx heq]

end ScalarDiffusionRegularOn
end InterlacingDiffusions
