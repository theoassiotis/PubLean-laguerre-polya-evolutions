module

public import InterlacingDiffusions.Analysis.CompactDirichletGreenPotential
import Mathlib.Tactic

/-! Identification of the explicit positive-discount Green potential with
the constructed compact Dirichlet resolvent. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped Interval Topology

namespace InterlacingDiffusions.ScalarDiffusionRegularOn

variable {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)

include R in
/-- The actual compact Dirichlet resolvent is integration against the
literal positive-discount Green kernel and the source speed measure. -/
theorem compactDirichletResolvent_eq_integral_green {A l r C rate : ℝ}
    (hAl : A < l) (hlr : l < r) (hrC : r < C) (hseg : Icc A C ⊆ I) (hRate : 0 < rate)
    (G : CompactDirichletGreenBasis a b l r A C rate)
    (f : ℝ → ℝ) (hf : ContinuousOn f I) {x : ℝ} (hx : x ∈ Icc l r) :
    R.compactDirichletResolvent hAl hlr hrC hseg hRate f hf x =
      ∫ y in l..r, G.green x y * (scalarSpeedDensity a b l 1 y * f y) := by
  let J := Ioo A C
  have hJI : J ⊆ I := Ioo_subset_Icc_self.trans hseg
  let RJ : ScalarDiffusionRegularOn a b J :=
    { isOpen := isOpen_Ioo
      ordConnected := ordConnected_Ioo
      diffusion := R.diffusion.mono hJI
      positive := fun z hz => R.positive z (hJI hz)
      drift := R.drift.mono hJI }
  have hlJ : l ∈ J := ⟨hAl,hlr.trans hrC⟩
  have hrJ : r ∈ J := ⟨hAl.trans hlr,hrC⟩
  have hW := R.compact_dirichlet_wronskian_ne_zero G hAl hlr hrC hseg
  let L := (A+l)/2
  let U := (r+C)/2
  have hAL : A < L := by dsimp [L]; linarith
  have hLl : L < l := by dsimp [L]; linarith
  have hrU : r < U := by dsimp [U]; linarith
  have hUC : U < C := by dsimp [U]; linarith
  have hinner : Icc L U ⊆ J := fun z hz => ⟨hAL.trans_le hz.1,hz.2.trans_lt hUC⟩
  have hflux : IsScalarPoissonFluxSolution a b l 1 rate f L U (G.potentialFlux f) :=
    fun z hz => (G.hasDerivAt_potentialFlux RJ hlJ hrJ hW (hf.mono hJI) (hinner hz)).hasDerivWithinAt
  obtain ⟨hGC,hGE⟩ := R.poisson_of_flux (hJI hlJ) (by norm_num) (hinner.trans hJI)
    hf (G.potentialFlux f) hflux
  obtain ⟨hRC,hRE,hRl,hRr⟩ := R.compactDirichletResolvent_spec hAl hlr hrC hseg hRate f hf
  have hE := R.compact_dirichlet_poisson_unique hLl hlr hrU (hinner.trans hJI) hRate
    (hRC.mono (Ioo_subset_Icc_self.trans hinner)) hGC hRE
    (fun z hz => by linarith only [hGE z ⟨hLl.trans_le hz.1,hz.2.trans_lt hrU⟩])
    hRl hRr (G.potentialFlux_left f) (G.potentialFlux_right f)
  exact (hE hx).trans (G.integral_green_eq_potentialFlux R hAl.le hrC.le hseg hf hx).symm

include R in
/-- One actual constructed Green kernel represents the compact resolvent
for every continuous forcing. -/
theorem exists_compact_dirichlet_resolvent_green {A l r C rate : ℝ}
    (hAl : A < l) (hlr : l < r) (hrC : r < C) (hseg : Icc A C ⊆ I) (hRate : 0 < rate) :
    ∃ G : CompactDirichletGreenBasis a b l r A C rate,
      ∀ (f : ℝ → ℝ) (hf : ContinuousOn f I) (x : ℝ), x ∈ Icc l r →
        R.compactDirichletResolvent hAl hlr hrC hseg hRate f hf x =
          ∫ y in l..r, G.green x y * (scalarSpeedDensity a b l 1 y * f y) := by
  obtain ⟨G⟩ := R.exists_compact_dirichlet_green_basis hAl hlr hrC hseg hRate
  exact ⟨G,fun f hf _ hx => R.compactDirichletResolvent_eq_integral_green hAl hlr hrC hseg hRate G f hf hx⟩

end InterlacingDiffusions.ScalarDiffusionRegularOn
