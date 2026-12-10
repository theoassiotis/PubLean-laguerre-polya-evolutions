module

public import InterlacingDiffusions.Analysis.ScalarPoissonEnergy
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! The explicit zero-discount Green kernel on a compact interior interval
with Dirichlet traces. The speed density is the reference measure density.
The result constructs the Poisson solution; an occupation law requires a
separate stochastic argument. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped Interval Topology

namespace InterlacingDiffusions

def scalarRelativeScale (a b : ℝ → ℝ) (c k l x : ℝ) : ℝ :=
  scalarScalePrimitive a b c k x - scalarScalePrimitive a b c k l

def scalarDirichletGreen (a b : ℝ → ℝ) (c k l r x y : ℝ) : ℝ :=
  scalarRelativeScale a b c k l (min x y) *
    (scalarRelativeScale a b c k l r - scalarRelativeScale a b c k l (max x y)) /
      scalarRelativeScale a b c k l r

theorem scalarDirichletGreen_comm (a b : ℝ → ℝ) (c k l r x y : ℝ) :
    scalarDirichletGreen a b c k l r x y = scalarDirichletGreen a b c k l r y x := by
  simp only [scalarDirichletGreen, min_comm x y, max_comm x y]

/-- The finite variation-of-constants formula for the Dirichlet potential. -/
def scalarDirichletPotential (a b : ℝ → ℝ) (c k l r : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  let p := scalarRelativeScale a b c k l
  let A := scalarSpeedIntegral a b c k l f
  let B := scalarSpeedIntegral a b c k l (fun y => p y * f y)
  p x * (A r - B r / p r - A x) + B x

namespace ScalarDiffusionRegularOn

variable {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
include R

theorem hasDerivAt_relativeScale {c k l x : ℝ} (hc : c ∈ I) (hx : x ∈ I) :
    HasDerivAt (scalarRelativeScale a b c k l) (scalarScaleDensity a b c k x) x :=
  (R.hasDerivAt_scalePrimitive hc hx k).sub_const _

theorem relativeScale_continuousOn {c k l : ℝ} (hc : c ∈ I) :
    ContinuousOn (scalarRelativeScale a b c k l) I :=
  fun _ hx => (R.hasDerivAt_relativeScale hc hx).continuousAt.continuousWithinAt

theorem relativeScale_strictMonoOn {c k l : ℝ} (hc : c ∈ I) (hk : 0 < k) :
    StrictMonoOn (scalarRelativeScale a b c k l) I := by
  apply strictMonoOn_of_deriv_pos R.ordConnected.convex (R.relativeScale_continuousOn hc)
  intro x hx
  rw [(R.hasDerivAt_relativeScale (k := k) (l := l) hc (interior_subset hx)).deriv]
  exact scalarScaleDensity_pos a b c hk x

theorem relativeScale_pos {c k l r : ℝ} (hc : c ∈ I) (hk : 0 < k)
    (hl : l ∈ I) (hr : r ∈ I) (hlr : l < r) :
    0 < scalarRelativeScale a b c k l r := by
  simpa only [scalarRelativeScale, sub_self] using
    R.relativeScale_strictMonoOn (l := l) hc hk hl hr hlr

theorem dirichletGreen_nonneg {c k l r x y : ℝ} (hc : c ∈ I) (hk : 0 < k)
    (hl : l ∈ I) (hr : r ∈ I) (hlr : l < r) (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) :
    0 ≤ scalarDirichletGreen a b c k l r x y := by
  have hI : Icc l r ⊆ I := R.ordConnected.out hl hr
  have hMin : min x y ∈ Icc l r := ⟨le_min hx.1 hy.1, (min_le_left _ _).trans hx.2⟩
  have hMax : max x y ∈ Icc l r := ⟨hx.1.trans (le_max_left _ _), max_le hx.2 hy.2⟩
  have hmono := (R.relativeScale_strictMonoOn (l := l) hc hk).monotoneOn
  have hp : 0 ≤ scalarRelativeScale a b c k l (min x y) := by
    simpa only [scalarRelativeScale, sub_self] using hmono hl (hI hMin) hMin.1
  exact div_nonneg (mul_nonneg hp (sub_nonneg.mpr (hmono (hI hMax) hr hMax.2)))
    (R.relativeScale_pos hc hk hl hr hlr).le

theorem hasDerivAt_dirichletPotential {f : ℝ → ℝ} (hf : ContinuousOn f I)
    {c k l r x : ℝ} (hc : c ∈ I) (hk : 0 < k) (hl : l ∈ I) (hx : x ∈ I) :
    HasDerivAt (scalarDirichletPotential a b c k l r f)
      (scalarScaleDensity a b c k x *
        (scalarSpeedIntegral a b c k l f r -
          scalarSpeedIntegral a b c k l (fun y => scalarRelativeScale a b c k l y * f y) r /
            scalarRelativeScale a b c k l r - scalarSpeedIntegral a b c k l f x)) x := by
  let p := scalarRelativeScale a b c k l
  let A := scalarSpeedIntegral a b c k l f
  let B := scalarSpeedIntegral a b c k l (fun y => p y * f y)
  have hP := R.hasDerivAt_relativeScale (k := k) (l := l) hc hx
  have hA := R.hasDerivAt_speedIntegral hf hc hk hl hx
  have hB := R.hasDerivAt_speedIntegral ((R.relativeScale_continuousOn (k := k) (l := l) hc).mul hf) hc hk hl hx
  have hd := (hP.mul (hA.const_sub (A r - B r / p r))).add hB
  convert hd using 1
  · rfl
  · simp only [p, A, B, Pi.mul_apply]
    ring

theorem dirichletPotential_contDiffOn {f : ℝ → ℝ} (hf : ContinuousOn f I)
    {c k l r : ℝ} (hc : c ∈ I) (hk : 0 < k) (hl : l ∈ I) :
    ContDiffOn ℝ 2 (scalarDirichletPotential a b c k l r f) I := by
  let p := scalarRelativeScale a b c k l
  let A := scalarSpeedIntegral a b c k l f
  let B := scalarSpeedIntegral a b c k l (fun y => p y * f y)
  let q := fun x => A r - B r / p r - A x
  have hA (x : ℝ) (hx : x ∈ I) := R.hasDerivAt_speedIntegral hf hc hk hl hx
  have hder (x : ℝ) (hx : x ∈ I) := R.hasDerivAt_dirichletPotential (r := r) hf hc hk hl hx
  have hq : ContDiffOn ℝ 1 q I := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen R.isOpen]
    have hd (x : ℝ) (hx : x ∈ I) :
        HasDerivAt q (-(scalarSpeedDensity a b c k x * f x)) x := by
      exact (hA x hx).const_sub (A r - B r / p r)
    refine ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact (((R.speedDensity_continuousOn hc hk).mul hf).neg).congr (fun x hx => (hd x hx).deriv)
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen R.isOpen]
  refine ⟨fun x hx => (hder x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  exact ((R.scaleDensity_contDiffOn hc k).mul hq).congr (fun x hx => (hder x hx).deriv)

theorem dirichletPotential_generator {f : ℝ → ℝ} (hf : ContinuousOn f I)
    {c k l r x : ℝ} (hc : c ∈ I) (hk : 0 < k) (hl : l ∈ I) (hx : x ∈ I) :
    scalarDiffusionGenerator a b (scalarDirichletPotential a b c k l r f) x = -f x := by
  let p := scalarRelativeScale a b c k l
  let A := scalarSpeedIntegral a b c k l f
  let B := scalarSpeedIntegral a b c k l (fun y => p y * f y)
  let q := fun x => A r - B r / p r - A x
  let u := scalarDirichletPotential a b c k l r f
  have he : scalarScaleFlux a b c k u =ᶠ[𝓝 x] q := by
    filter_upwards [R.isOpen.mem_nhds hx] with y hy
    rw [scalarScaleFlux, (R.hasDerivAt_dirichletPotential (r := r) hf hc hk hl hy).deriv]
    change scalarScaleDensity a b c k y * q y / scalarScaleDensity a b c k y = q y
    field_simp [(scalarScaleDensity_pos a b c hk y).ne']
  have hd : HasDerivAt q (-(scalarSpeedDensity a b c k x * f x)) x := by
    exact (R.hasDerivAt_speedIntegral hf hc hk hl hx).const_sub (A r - B r / p r)
  have hL := (R.hasDerivAt_scaleFlux (R.dirichletPotential_contDiffOn (r := r) hf hc hk hl) hc hk hx).deriv
  rw [he.deriv_eq, hd.deriv] at hL
  exact mul_left_cancel₀ (R.speedDensity_pos hk hx).ne'
    (by simpa only [mul_neg] using hL.symm)

theorem dirichletPotential_boundary {c k l r : ℝ} (hc : c ∈ I) (hk : 0 < k)
    (hl : l ∈ I) (hr : r ∈ I) (hlr : l < r) (f : ℝ → ℝ) :
    scalarDirichletPotential a b c k l r f l = 0 ∧ scalarDirichletPotential a b c k l r f r = 0 := by
  constructor
  · simp [scalarDirichletPotential, scalarRelativeScale, scalarSpeedIntegral]
  · unfold scalarDirichletPotential
    field_simp [(R.relativeScale_pos hc hk hl hr hlr).ne']
    ring

theorem dirichletGreen_continuousOn {c k l r x : ℝ} (hc : c ∈ I)
    (hl : l ∈ I) (hr : r ∈ I) (hx : x ∈ Icc l r) :
    ContinuousOn (scalarDirichletGreen a b c k l r x) (Icc l r) := by
  have hI : Icc l r ⊆ I := R.ordConnected.out hl hr
  have hp := R.relativeScale_continuousOn (k := k) (l := l) hc
  exact ((hp.comp (continuous_const.min continuous_id).continuousOn
      (fun _ hy => hI ⟨le_min hx.1 hy.1, (min_le_left _ _).trans hx.2⟩)).mul
    (continuousOn_const.sub (hp.comp (continuous_const.max continuous_id).continuousOn
      (fun _ hy => hI ⟨hx.1.trans (le_max_left _ _), max_le hx.2 hy.2⟩)))).div_const _

/-- The actual speed-kernel integral equals the solution of the compact
Dirichlet Poisson equation, including both endpoints. -/
theorem dirichletPotential_eq_integral_green {f : ℝ → ℝ} (hf : ContinuousOn f I)
    {c k l r x : ℝ} (hc : c ∈ I) (hk : 0 < k) (hl : l ∈ I) (hr : r ∈ I)
    (hlr : l < r) (hx : x ∈ Icc l r) :
    scalarDirichletPotential a b c k l r f x =
      ∫ y in l..r, scalarDirichletGreen a b c k l r x y *
        (scalarSpeedDensity a b c k y * f y) := by
  let p := scalarRelativeScale a b c k l
  let m := scalarSpeedDensity a b c k
  let A := scalarSpeedIntegral a b c k l f
  let B := scalarSpeedIntegral a b c k l (fun y => p y * f y)
  let g := fun y => scalarDirichletGreen a b c k l r x y * (m y * f y)
  have hI : Icc l r ⊆ I := R.ordConnected.out hl hr
  have hmf : ContinuousOn (fun y => m y * f y) (Icc l r) :=
    ((R.speedDensity_continuousOn hc hk).mul hf).mono hI
  have hpmf : ContinuousOn (fun y => p y * (m y * f y)) (Icc l r) :=
    ((R.relativeScale_continuousOn (k := k) (l := l) hc).mono hI).mul hmf
  have hgc : ContinuousOn g (Icc l r) := (R.dirichletGreen_continuousOn hc hl hr hx).mul hmf
  have subL : Icc l x ⊆ Icc l r := Icc_subset_Icc_right hx.2
  have subR : Icc x r ⊆ Icc l r := Icc_subset_Icc_left hx.1
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    ((hgc.mono subL).intervalIntegrable_of_Icc (μ := volume) hx.1)
    ((hgc.mono subR).intervalIntegrable_of_Icc hx.2)
  have hBint (d e : ℝ) :
      (∫ y in d..e, p y * (m y * f y)) = ∫ y in d..e, m y * (p y * f y) := by
    apply intervalIntegral.integral_congr
    intro y _
    ring
  have hleft : (∫ y in l..x, g y) = (p r - p x) / p r * B x := by
    rw [show B x = (∫ y in l..x, m y * (p y * f y)) from rfl,
      ← hBint, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hx.1] at hy
    simp only [g, scalarDirichletGreen, min_eq_right hy.2, max_eq_left hy.2, p]
    ring
  have hAr : (∫ y in x..r, m y * f y) = A r - A x := by
    have h := intervalIntegral.integral_add_adjacent_intervals
      ((hmf.mono subL).intervalIntegrable_of_Icc (μ := volume) hx.1)
      ((hmf.mono subR).intervalIntegrable_of_Icc hx.2)
    change A x + _ = A r at h
    linarith only [h]
  have hBr : (∫ y in x..r, p y * (m y * f y)) = B r - B x := by
    have h := intervalIntegral.integral_add_adjacent_intervals
      ((hpmf.mono subL).intervalIntegrable_of_Icc (μ := volume) hx.1)
      ((hpmf.mono subR).intervalIntegrable_of_Icc hx.2)
    rw [hBint l x, hBint l r] at h
    change B x + _ = B r at h
    linarith only [h]
  have hright : (∫ y in x..r, g y) =
      p x / p r * (p r * (A r - A x) - (B r - B x)) := by
    rw [← hAr, ← hBr, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub
        (((hmf.mono subR).intervalIntegrable_of_Icc hx.2).const_mul (p r))
        ((hpmf.mono subR).intervalIntegrable_of_Icc hx.2),
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hx.2] at hy
    simp only [g, scalarDirichletGreen, min_eq_left hy.1, max_eq_right hy.1, p]
    ring
  change p x * (A r - B r / p r - A x) + B x = ∫ y in l..r, g y
  rw [← hsplit, hleft, hright]
  have hp : p r ≠ 0 := (R.relativeScale_pos hc hk hl hr hlr).ne'
  field_simp
  <;> ring

end ScalarDiffusionRegularOn
end InterlacingDiffusions
