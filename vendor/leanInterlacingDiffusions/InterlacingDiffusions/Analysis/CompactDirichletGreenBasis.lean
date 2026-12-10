module

public import InterlacingDiffusions.Analysis.CompactDirichletResolvent
import Mathlib.Tactic

/-! Actual homogeneous flux solutions for the positive-discount compact
Dirichlet Green kernel. The Wronskian uses the derivative in scale. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped Interval Topology

namespace InterlacingDiffusions

/-- Boundary-normalized genuine homogeneous flux solutions. -/
structure CompactDirichletGreenBasis (a b : ℝ → ℝ) (l r A C rate : ℝ) where
  left : ℝ → ℝ × ℝ
  right : ℝ → ℝ × ℝ
  left_flux : IsScalarPoissonFluxSolution a b l 1 rate (fun _ => 0) A C left
  right_flux : IsScalarPoissonFluxSolution a b l 1 rate (fun _ => 0) A C right
  left_at_left : (left l).1 = 0
  left_at_right : (left r).1 = 1
  right_at_left : (right l).1 = 1
  right_at_right : (right r).1 = 0

namespace CompactDirichletGreenBasis

variable {a b : ℝ → ℝ} {l r A C rate : ℝ}

/-- Scale Wronskian of the two actual flux solutions. -/
def wronskian (G : CompactDirichletGreenBasis a b l r A C rate) (x : ℝ) : ℝ :=
  (G.left x).2 * (G.right x).1 - (G.left x).1 * (G.right x).2

/-- The actual compact Green candidate against source speed measure. -/
def green (G : CompactDirichletGreenBasis a b l r A C rate) (x y : ℝ) : ℝ :=
  (G.left (min x y)).1 * (G.right (max x y)).1 / G.wronskian l

theorem green_comm (G : CompactDirichletGreenBasis a b l r A C rate) (x y : ℝ) :
    G.green x y = G.green y x := by simp only [green, min_comm x y, max_comm x y]

/-- Actual interior derivatives of the homogeneous system. -/
theorem hasDerivAt_homogeneous {Y : ℝ → ℝ × ℝ}
    (hY : IsScalarPoissonFluxSolution a b l 1 rate (fun _ => 0) A C Y)
    {x : ℝ} (hx : x ∈ Ioo A C) :
    HasDerivAt Y
      (scalarScaleDensity a b l 1 x * (Y x).2, rate * scalarSpeedDensity a b l 1 x * (Y x).1) x := by
  have h := (hY x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  simpa only [scalarPoissonFluxField, compactLinearFluxField, mul_zero, sub_zero] using h

theorem hasDerivAt_wronskian (G : CompactDirichletGreenBasis a b l r A C rate)
    {x : ℝ} (hx : x ∈ Ioo A C) : HasDerivAt G.wronskian 0 x := by
  have hφ := hasDerivAt_homogeneous G.left_flux hx
  have hψ := hasDerivAt_homogeneous G.right_flux hx
  have hφ1 : HasDerivAt (fun t => (G.left t).1)
      (scalarScaleDensity a b l 1 x * (G.left x).2) x := hφ.fst
  have hφ2 : HasDerivAt (fun t => (G.left t).2)
      (rate * scalarSpeedDensity a b l 1 x * (G.left x).1) x := hφ.snd
  have hψ1 : HasDerivAt (fun t => (G.right t).1)
      (scalarScaleDensity a b l 1 x * (G.right x).2) x := hψ.fst
  have hψ2 : HasDerivAt (fun t => (G.right t).2)
      (rate * scalarSpeedDensity a b l 1 x * (G.right x).1) x := hψ.snd
  apply ((hφ2.mul hψ1).sub (hφ1.mul hψ2)).congr_deriv
  ring

theorem wronskian_eq (G : CompactDirichletGreenBasis a b l r A C rate)
    {x : ℝ} (hl : l ∈ Ioo A C) (hx : x ∈ Ioo A C) :
    G.wronskian x = G.wronskian l := by
  have hsub : uIcc l x ⊆ Ioo A C := ordConnected_Ioo.uIcc_subset hl hx
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => G.hasDerivAt_wronskian (hsub ht)) (intervalIntegrable_const (c := (0 : ℝ)))
  exact sub_eq_zero.mp (by simpa using h.symm)

end CompactDirichletGreenBasis

namespace ScalarDiffusionRegularOn

variable {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
include R

/-- The pair is constructed by the proved homogeneous boundary map. -/
theorem exists_compact_dirichlet_green_basis {A l r C rate : ℝ}
    (hAl : A < l) (hlr : l < r) (hrC : r < C) (hseg : Icc A C ⊆ I) (hRate : 0 < rate) :
    Nonempty (CompactDirichletGreenBasis a b l r A C rate) := by
  have hlI : l ∈ I := hseg ⟨hAl.le, (hlr.trans hrC).le⟩
  have hAC := hAl.trans (hlr.trans hrC)
  have h1 : (0 : ℝ) < 1 := by norm_num
  obtain ⟨Y,hY0,hY,-,_⟩ := R.exists_poisson_flux_ivp (rate := rate) hlI h1 hAC hseg
    (f := fun _ => 0) continuousOn_const (1,0)
  obtain ⟨Z,hZ0,hZ,-,_⟩ := R.exists_poisson_flux_ivp (rate := rate) hlI h1 hAC hseg
    (f := fun _ => 0) continuousOn_const (0,1)
  have hsurj := R.poissonFlux_boundary_surjective hlI h1 hAl hlr hrC hseg hRate hY0 hZ0 hY hZ
  obtain ⟨α,hα⟩ := hsurj (0,1)
  obtain ⟨β,hβ⟩ := hsurj (1,0)
  exact ⟨{
    left := fun t => α.1 • Y t + α.2 • Z t
    right := fun t => β.1 • Y t + β.2 • Z t
    left_flux := poissonFlux_homogeneous_combination hY hZ α.1 α.2
    right_flux := poissonFlux_homogeneous_combination hY hZ β.1 β.2
    left_at_left := congrArg Prod.fst hα
    left_at_right := congrArg Prod.snd hα
    right_at_left := congrArg Prod.fst hβ
    right_at_right := congrArg Prod.snd hβ }⟩

/-- Zero Wronskian would give zero primal value and scale flux at the
left boundary, contradicting the actual right boundary normalization. -/
theorem compact_dirichlet_wronskian_ne_zero {A l r C rate : ℝ}
    (G : CompactDirichletGreenBasis a b l r A C rate)
    (hAl : A < l) (hlr : l < r) (hrC : r < C) (hseg : Icc A C ⊆ I) :
    G.wronskian l ≠ 0 := by
  intro hw
  have hlJ : l ∈ Ioo A C := ⟨hAl, hlr.trans hrC⟩
  have hlI : l ∈ I := hseg (Ioo_subset_Icc_self hlJ)
  have hz : (G.left l).2 = 0 := by simpa [CompactDirichletGreenBasis.wronskian,
    G.left_at_left, G.right_at_left] using hw
  have h0 : G.left l = (0 : ℝ × ℝ) := Prod.ext G.left_at_left hz
  have hZ : IsScalarPoissonFluxSolution a b l 1 rate (fun _ => 0) A C (fun _ => 0) := by
    intro x hx
    have hz0 : scalarPoissonFluxField a b l 1 rate (fun _ => 0) x 0 = 0 := by
      ext <;> simp [scalarPoissonFluxField, compactLinearFluxField]
    change HasDerivWithinAt (fun _ : ℝ => (0 : ℝ × ℝ)) _ (Icc A C) x
    rw [hz0]
    exact hasDerivWithinAt_const x (Icc A C) 0
  have h := R.poissonFlux_unique hlI (by norm_num) hseg G.left_flux hZ hlJ h0
  have hr : (G.left r).1 = 0 := congrArg Prod.fst (h (show r ∈ Icc A C from
    ⟨(hAl.trans hlr).le,hrC.le⟩))
  rw [G.left_at_right] at hr
  exact one_ne_zero hr

end ScalarDiffusionRegularOn
end InterlacingDiffusions
