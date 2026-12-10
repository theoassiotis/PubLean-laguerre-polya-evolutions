module

public import InterlacingDiffusions.Analysis.CompactDirichletGreenBasis
import Mathlib.Tactic

/-! Variation of constants for the actual positive-discount compact
Dirichlet Green kernel. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Filter
open scoped Interval Topology

namespace InterlacingDiffusions.CompactDirichletGreenBasis

variable {a b : ℝ → ℝ} {l r A C rate : ℝ}
variable (G : CompactDirichletGreenBasis a b l r A C rate)

/-- The actual Green potential as its scalar value and scale flux. -/
def potentialFlux (f : ℝ → ℝ) (x : ℝ) : ℝ × ℝ :=
  (scalarSpeedIntegral a b l 1 l (fun y => (G.left y).1 * f y) x / G.wronskian l) • G.right x -
    (scalarSpeedIntegral a b l 1 r (fun y => (G.right y).1 * f y) x / G.wronskian l) • G.left x

theorem potentialFlux_left (f : ℝ → ℝ) : (G.potentialFlux f l).1 = 0 := by
  simp [potentialFlux, scalarSpeedIntegral, G.left_at_left]

theorem potentialFlux_right (f : ℝ → ℝ) : (G.potentialFlux f r).1 = 0 := by
  simp [potentialFlux, scalarSpeedIntegral, G.right_at_right]

private theorem left_continuousOn : ContinuousOn (fun x => (G.left x).1) (Icc A C) :=
  continuous_fst.comp_continuousOn (HasDerivWithinAt.continuousOn G.left_flux)

private theorem right_continuousOn : ContinuousOn (fun x => (G.right x).1) (Icc A C) :=
  continuous_fst.comp_continuousOn (HasDerivWithinAt.continuousOn G.right_flux)

/-- The Green candidate is continuous in its terminal argument on the
actual compact carrier. -/
theorem green_continuousOn (hAl : A ≤ l) (hrC : r ≤ C) {x : ℝ} (hx : x ∈ Icc l r) :
    ContinuousOn (G.green x) (Icc l r) :=
  ((G.left_continuousOn.comp (continuous_const.min continuous_id).continuousOn
      (fun _ hy => ⟨hAl.trans (le_min hx.1 hy.1), (min_le_left _ _).trans (hx.2.trans hrC)⟩)).mul
    (G.right_continuousOn.comp (continuous_const.max continuous_id).continuousOn
      (fun _ hy => ⟨hAl.trans (hx.1.trans (le_max_left _ _)), (max_le hx.2 hy.2).trans hrC⟩))).div_const _

/-- The genuine flux derivative of the Green potential on the open outer
segment. The Wronskian cancellation supplies the source term. -/
theorem hasDerivAt_potentialFlux
    (R : ScalarDiffusionRegularOn a b (Ioo A C))
    (hl : l ∈ Ioo A C) (hr : r ∈ Ioo A C) (hW : G.wronskian l ≠ 0)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Ioo A C)) {x : ℝ} (hx : x ∈ Ioo A C) :
    HasDerivAt (G.potentialFlux f) (scalarPoissonFluxField a b l 1 rate f x (G.potentialFlux f x)) x := by
  let J := scalarSpeedIntegral a b l 1 l (fun y => (G.left y).1 * f y)
  let K := scalarSpeedIntegral a b l 1 r (fun y => (G.right y).1 * f y)
  let W := G.wronskian l
  let s := scalarScaleDensity a b l 1
  let m := scalarSpeedDensity a b l 1
  have hJ : HasDerivAt J (m x * ((G.left x).1 * f x)) x :=
    R.hasDerivAt_speedIntegral ((G.left_continuousOn.mono Ioo_subset_Icc_self).mul hf)
      hl (by norm_num) hl hx
  have hK : HasDerivAt K (m x * ((G.right x).1 * f x)) x :=
    R.hasDerivAt_speedIntegral ((G.right_continuousOn.mono Ioo_subset_Icc_self).mul hf)
      hl (by norm_num) hr hx
  have hLeft := hasDerivAt_homogeneous G.left_flux hx
  have hRight := hasDerivAt_homogeneous G.right_flux hx
  have hd := ((hJ.div_const W).smul hRight).sub ((hK.div_const W).smul hLeft)
  have hw : (G.left x).2 * (G.right x).1 - (G.left x).1 * (G.right x).2 = W :=
    G.wronskian_eq hl hx
  apply hd.congr_deriv
  apply Prod.ext
  · change (J x / W) * (s x * (G.right x).2) +
      (m x * ((G.left x).1 * f x) / W) * (G.right x).1 -
      ((K x / W) * (s x * (G.left x).2) +
        (m x * ((G.right x).1 * f x) / W) * (G.left x).1) =
      s x * ((J x / W) * (G.right x).2 - (K x / W) * (G.left x).2)
    ring
  · change (J x / W) * (rate * m x * (G.right x).1) +
      (m x * ((G.left x).1 * f x) / W) * (G.right x).2 -
      ((K x / W) * (rate * m x * (G.left x).1) +
        (m x * ((G.right x).1 * f x) / W) * (G.left x).2) =
      rate * m x * ((J x / W) * (G.right x).1 - (K x / W) * (G.left x).1) - m x * f x
    have hFactor : (m x * f x) *
        ((G.left x).2 * (G.right x).1 - (G.left x).1 * (G.right x).2) / W =
        m x * f x := by rw [hw]; field_simp [show W ≠ 0 from hW]
    linear_combination -hFactor

/-- The actual interval integral of the compact speed Green kernel
equals the first coordinate of its flux potential. -/
theorem integral_green_eq_potentialFlux {I : Set ℝ}
    (R : ScalarDiffusionRegularOn a b I)
    (hAl : A ≤ l) (hrC : r ≤ C) (hseg : Icc A C ⊆ I)
    {f : ℝ → ℝ} (hf : ContinuousOn f I) {x : ℝ} (hx : x ∈ Icc l r) :
    (∫ y in l..r, G.green x y * (scalarSpeedDensity a b l 1 y * f y)) =
      (G.potentialFlux f x).1 := by
  let m := scalarSpeedDensity a b l 1
  let W := G.wronskian l
  let J := scalarSpeedIntegral a b l 1 l (fun y => (G.left y).1 * f y)
  let K := scalarSpeedIntegral a b l 1 r (fun y => (G.right y).1 * f y)
  let g := fun y => G.green x y * (m y * f y)
  have hsub : Icc l r ⊆ Icc A C := Icc_subset_Icc hAl hrC
  have hlI : l ∈ I := hseg (hsub ⟨le_rfl, hx.1.trans hx.2⟩)
  have hg : ContinuousOn g (Icc l r) := (G.green_continuousOn hAl hrC hx).mul
    (((R.speedDensity_continuousOn hlI (by norm_num)).mul hf).mono (hsub.trans hseg))
  have hsum := intervalIntegral.integral_add_adjacent_intervals
    ((hg.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc (μ := volume) hx.1)
    ((hg.mono (Icc_subset_Icc_left hx.1)).intervalIntegrable_of_Icc hx.2)
  have hleft : (∫ y in l..x, g y) = (G.right x).1 / W * J x := by
    change (∫ y in l..x, g y) = (G.right x).1 / W * ∫ y in l..x, m y * ((G.left y).1 * f y)
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hx.1] at hy
    simp only [g, green, min_eq_right hy.2, max_eq_left hy.2, W]
    ring
  have hright : (∫ y in x..r, g y) = (G.left x).1 / W * (-K x) := by
    change (∫ y in x..r, g y) = (G.left x).1 / W * -(∫ y in r..x, m y * ((G.right y).1 * f y))
    rw [← intervalIntegral.integral_symm r x, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hx.2] at hy
    simp only [g, green, min_eq_left hy.1, max_eq_right hy.1, W]
    ring
  change (∫ y in l..r, g y) = _
  rw [← hsum, hleft, hright]
  change (G.right x).1 / W * J x + (G.left x).1 / W * (-K x) =
    J x / W * (G.right x).1 - K x / W * (G.left x).1
  ring

end InterlacingDiffusions.CompactDirichletGreenBasis
