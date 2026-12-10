module

public import InterlacingDiffusions.Analysis.ScalarResolventPrimitive
import Mathlib.Tactic

/-! Green's identity, uniqueness and speed symmetry for the compact interior
Poisson problem. These statements concern the differential expression and
specified traces, separately from the construction of a diffusion resolvent. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped Interval

namespace InterlacingDiffusions.ScalarDiffusionRegularOn

variable {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
include R

theorem hasDerivAt_scaleFlux_pairing {u v : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u I) (hv : ContDiffOn ℝ 2 v I)
    {c k x : ℝ} (hc : c ∈ I) (hk : 0 < k) (hx : x ∈ I) :
    HasDerivAt (fun y => u y * scalarScaleFlux a b c k v y)
      (scalarScaleDensity a b c k x * scalarScaleFlux a b c k u x *
        scalarScaleFlux a b c k v x +
        scalarSpeedDensity a b c k x * u x * scalarDiffusionGenerator a b v x) x := by
  have hd := ((hu.differentiableOn (by norm_num) x hx).differentiableAt
    (R.isOpen.mem_nhds hx)).hasDerivAt
  convert hd.mul (R.hasDerivAt_scaleFlux hv hc hk hx) using 1
  unfold scalarScaleFlux
  field_simp [(scalarScaleDensity_pos a b c hk x).ne']

theorem generator_continuousOn {v : ℝ → ℝ} (hv : ContDiffOn ℝ 2 v I) :
    ContinuousOn (scalarDiffusionGenerator a b v) I := by
  have hd1 : ContDiffOn ℝ 1 (deriv v) I :=
    ((contDiffOn_succ_iff_deriv_of_isOpen R.isOpen).1 (show ContDiffOn ℝ (1 + 1) v I from hv)).2.2
  exact (R.diffusion.continuousOn.mul (hd1.continuousOn_deriv_of_isOpen R.isOpen le_rfl)).add
    (R.drift.mul hd1.continuousOn)

theorem scaleFlux_continuousOn {u : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u I)
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k) :
    ContinuousOn (scalarScaleFlux a b c k u) I :=
  fun _ hx => (R.hasDerivAt_scaleFlux hu hc hk hx).continuousAt.continuousWithinAt

/-- An exact weighted integration by parts on an interior segment. -/
theorem integral_scaleFlux_pairing {u v : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u I) (hv : ContDiffOn ℝ 2 v I)
    {c k l r : ℝ} (hc : c ∈ I) (hk : 0 < k) (hl : l ∈ I) (hr : r ∈ I) :
    (∫ x in l..r, scalarScaleDensity a b c k x * scalarScaleFlux a b c k u x *
        scalarScaleFlux a b c k v x +
        scalarSpeedDensity a b c k x * u x * scalarDiffusionGenerator a b v x) =
      u r * scalarScaleFlux a b c k v r - u l * scalarScaleFlux a b c k v l := by
  have hI := R.ordConnected.uIcc_subset hl hr
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ hx => R.hasDerivAt_scaleFlux_pairing hu hv hc hk (hI hx))
  have h₁ := ((R.scaleDensity_continuousOn hc k).mul (R.scaleFlux_continuousOn hu hc hk)).mul
    (R.scaleFlux_continuousOn hv hc hk)
  have h₂ := ((R.speedDensity_continuousOn hc hk).mul hu.continuousOn).mul
    (R.generator_continuousOn hv)
  exact ((h₁.add h₂).mono hI).intervalIntegrable

/-- Positive discount and zero boundary pairings give coercive uniqueness on
a genuine compact interior interval. -/
theorem eqOn_zero_of_homogeneousPoisson {u : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u I)
    {c k l r rate : ℝ} (hc : c ∈ I) (hk : 0 < k) (hl : l ∈ I) (hr : r ∈ I)
    (hlr : l < r) (hRate : 0 < rate)
    (heq : ∀ x ∈ Icc l r, scalarDiffusionGenerator a b u x = rate * u x)
    (hleft : u l * scalarScaleFlux a b c k u l = 0)
    (hright : u r * scalarScaleFlux a b c k u r = 0) :
    EqOn u (fun _ => 0) (Icc l r) := by
  let e : ℝ → ℝ := fun x =>
    scalarScaleDensity a b c k x * (scalarScaleFlux a b c k u x)^2 +
      rate * scalarSpeedDensity a b c k x * (u x)^2
  have hI : Icc l r ⊆ I := R.ordConnected.out hl hr
  have h₁ := (R.scaleDensity_continuousOn hc k).mul ((R.scaleFlux_continuousOn hu hc hk).pow 2)
  have h₂ := ((continuousOn_const : ContinuousOn (fun _ : ℝ => rate) I).mul (R.speedDensity_continuousOn hc hk)).mul (hu.continuousOn.pow 2)
  have hEc : ContinuousOn e (Icc l r) := (h₁.add h₂).mono hI
  have hint : (∫ x in l..r, e x) = 0 := by
    have hf := R.integral_scaleFlux_pairing hu hu hc hk hl hr
    rw [hleft, hright, sub_zero] at hf
    rw [← hf]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hlr.le] at hx
    dsimp only [e]
    rw [heq x hx]
    ring
  have hn (x : ℝ) (hx : x ∈ Icc l r) : 0 ≤ e x := add_nonneg
    (mul_nonneg (scalarScaleDensity_pos a b c hk x).le (sq_nonneg _))
    (mul_nonneg (mul_nonneg hRate.le (R.speedDensity_pos hk (hI hx)).le) (sq_nonneg _))
  intro x hx
  by_contra hux
  have hpos : 0 < e x := add_pos_of_nonneg_of_pos
    (mul_nonneg (scalarScaleDensity_pos a b c hk x).le (sq_nonneg _))
    (mul_pos (mul_pos hRate (R.speedDensity_pos hk (hI hx))) (sq_pos_of_ne_zero hux))
  have := intervalIntegral.integral_pos hlr hEc (fun y hy => hn y (Ioc_subset_Icc_self hy))
    ⟨x, hx, hpos⟩
  linarith only [hint, this]

/-- Matching trace pairings make the two compact Poisson solutions symmetric
with respect to the actual speed density. -/
theorem integral_speed_poisson_symmetry {u v f g : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u I) (hv : ContDiffOn ℝ 2 v I)
    {c k l r rate : ℝ} (hc : c ∈ I) (hk : 0 < k) (hl : l ∈ I) (hr : r ∈ I) (hlr : l ≤ r)
    (huEq : ∀ x ∈ Icc l r, scalarDiffusionGenerator a b u x = rate * u x - f x)
    (hvEq : ∀ x ∈ Icc l r, scalarDiffusionGenerator a b v x = rate * v x - g x)
    (hleft : u l * scalarScaleFlux a b c k v l = v l * scalarScaleFlux a b c k u l)
    (hright : u r * scalarScaleFlux a b c k v r = v r * scalarScaleFlux a b c k u r)
    (hf : ContinuousOn f (Icc l r)) (hg : ContinuousOn g (Icc l r)) :
    (∫ x in l..r, scalarSpeedDensity a b c k x * v x * f x) =
      ∫ x in l..r, scalarSpeedDensity a b c k x * u x * g x := by
  have h₁ := R.integral_scaleFlux_pairing hu hv hc hk hl hr
  have h₂ := R.integral_scaleFlux_pairing hv hu hc hk hl hr
  rw [hleft, hright, ← h₂] at h₁
  have hI : Icc l r ⊆ I := R.ordConnected.out hl hr
  have hs := (R.scaleDensity_continuousOn hc k).mono hI
  have hm := (R.speedDensity_continuousOn hc hk).mono hI
  have hqu := (R.scaleFlux_continuousOn hu hc hk).mono hI
  have hqv := (R.scaleFlux_continuousOn hv hc hk).mono hI
  have huC := hu.continuousOn.mono hI
  have hvC := hv.continuousOn.mono hI
  let E : ℝ → ℝ := fun x => scalarScaleDensity a b c k x * scalarScaleFlux a b c k u x *
      scalarScaleFlux a b c k v x + scalarSpeedDensity a b c k x * u x * rate * v x
  have hE : IntervalIntegrable E volume l r :=
    (((hs.mul hqu).mul hqv).add (((hm.mul huC).mul continuousOn_const).mul hvC)).intervalIntegrable_of_Icc hlr
  have hF : IntervalIntegrable (fun x => scalarSpeedDensity a b c k x * v x * f x) volume l r :=
    ((hm.mul hvC).mul hf).intervalIntegrable_of_Icc hlr
  have hG : IntervalIntegrable (fun x => scalarSpeedDensity a b c k x * u x * g x) volume l r :=
    ((hm.mul huC).mul hg).intervalIntegrable_of_Icc hlr
  have he₁ : (∫ x in l..r, scalarScaleDensity a b c k x * scalarScaleFlux a b c k u x *
        scalarScaleFlux a b c k v x +
        scalarSpeedDensity a b c k x * u x * scalarDiffusionGenerator a b v x) =
      (∫ x in l..r, E x) - ∫ x in l..r, scalarSpeedDensity a b c k x * u x * g x := by
    rw [← intervalIntegral.integral_sub hE hG]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hlr] at hx
    simp only [E, hvEq x hx]
    ring
  have he₂ : (∫ x in l..r, scalarScaleDensity a b c k x * scalarScaleFlux a b c k v x *
        scalarScaleFlux a b c k u x +
        scalarSpeedDensity a b c k x * v x * scalarDiffusionGenerator a b u x) =
      (∫ x in l..r, E x) - ∫ x in l..r, scalarSpeedDensity a b c k x * v x * f x := by
    rw [← intervalIntegral.integral_sub hE hF]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hlr] at hx
    simp only [E, huEq x hx]
    ring
  linarith only [h₁, he₁, he₂]

end InterlacingDiffusions.ScalarDiffusionRegularOn
