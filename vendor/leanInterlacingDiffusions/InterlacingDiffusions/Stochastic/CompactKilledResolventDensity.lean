module

public import InterlacingDiffusions.Analysis.CompactDirichletGreenResolvent
public import InterlacingDiffusions.Kernel.SignedCompactTestIdentification
public import InterlacingDiffusions.Stochastic.ScalarDiscountedLifetimeMeasure
public import InterlacingDiffusions.Stochastic.CompactExitDynkinDiscountLimitResolvent
import Mathlib.Tactic

/-! The actual compact killed resolvent law has the explicit
positive-discount Green density. Positivity is derived from signed
compact tests against the actual finite path occupation. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology CompactlySupported Interval
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.CompactDirichletGreenBasis

variable {a b : ℝ → ℝ} {l r A C rate : ℝ}

/-- The Lebesgue density produced by the source speed Green kernel. -/
def lebesgueDensity (G : CompactDirichletGreenBasis a b l r A C rate) (x y : ℝ) : ℝ :=
  G.green x y * scalarSpeedDensity a b l 1 y

/-- Symmetry of the compact Green kernel gives weighted symmetry
for its actual Lebesgue density. -/
theorem lebesgueDensity_speed_symmetry (G : CompactDirichletGreenBasis a b l r A C rate)
    (x y : ℝ) :
    scalarSpeedDensity a b l 1 x * G.lebesgueDensity x y =
      scalarSpeedDensity a b l 1 y * G.lebesgueDensity y x := by
  unfold lebesgueDensity
  rw [G.green_comm y x]
  ring

end InterlacingDiffusions.CompactDirichletGreenBasis

namespace InterlacingDiffusions.Stochastic.ScalarCompactHorizonFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u x : ℝ}
  (F : ScalarCompactHorizonFamily P B hB ℱ hBa hind a b l u x)

/-- The actual discounted law of the common stopped diffusion, strictly
before its physical exit, has the displayed Green density on the interior.
The smooth compact problem and both sides of the measure equality are actual. -/
theorem exists_discounted_killed_resolvent_density
    {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {A C rate : ℝ} (hAl : A < l) (hlx : l < x) (hxu : x < u) (huC : u < C)
    (hseg : Icc A C ⊆ I) (hRate : 0 < rate) :
    ∃ (G : CompactDirichletGreenBasis a b l u A C rate) (Y : ℝ≥0 → Ω → ℝ),
      Measurable (Function.uncurry Y) ∧
      (∀ᵐ ω ∂P, ∀ t, Y t ω = F.path t ω) ∧
      (0 ≤ᵐ[volume.restrict (Ioo l u)] G.lebesgueDensity x) ∧
      scalarDiscountedLifetimeMeasure P Y F.exitTime rate =
        (volume.restrict (Ioo l u)).withDensity (fun y => ENNReal.ofReal (G.lebesgueDensity x y)) := by
  have hlu := hlx.trans hxu
  have hlocal : Icc l u ⊆ I := (Icc_subset_Icc hAl.le huC.le).trans hseg
  have hx : x ∈ Icc l u := ⟨hlx.le,hxu.le⟩
  have hlI : l ∈ I := hlocal ⟨le_rfl,hlu.le⟩
  obtain ⟨G,hGreen⟩ := R.exists_compact_dirichlet_resolvent_green hAl hlu huC hseg hRate
  have hτ : Measurable F.exitTime :=
    F.exitTime_isStoppingTime.measurable.mono F.exitTime_isStoppingTime.measurableSpace_le le_rfl
  obtain ⟨Y,hYm,hY,hFin,hTest⟩ := exists_scalarDiscountedLifetimeMeasure F.path
    (fun t => (F.path_adapted t).mono (ℱ.le t)) (F.path_continuous R hlx hxu hlocal)
      F.exitTime hτ rate hRate
  let ν := scalarDiscountedLifetimeMeasure P Y F.exitTime rate
  let : IsFiniteMeasure ν := hFin
  have hd : Integrable (G.lebesgueDensity x) (volume.restrict (Ioo l u)) := by
    have hc : ContinuousOn (G.lebesgueDensity x) (Icc l u) :=
      (G.green_continuousOn hAl.le huC.le hx).mul
        ((R.speedDensity_continuousOn hlI (by norm_num)).mono hlocal)
    exact (hc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hT (f : C_c(ℝ, ℝ)) : (∫ z, f z ∂ν) =
      ∫ y in Ioo l u, G.lebesgueDensity x y * f y := by
    have h1 := hTest f.toBoundedContinuousFunction
    have hf : ContinuousOn f I := f.continuous.continuousOn
    have h2 := F.discountOccupation_eq_compactDirichletResolvent R hAl hlx hxu huC hseg rate hRate f hf
    have h3 := hGreen f hf x hx
    change (∫ z, f z ∂ν) = ∫ y in Ioo l u, G.green x y * scalarSpeedDensity a b l 1 y * f y
    change (∫ z, f z ∂ν) = ∫ ω, F.discountOccupation rate f ω ∂P at h1
    rw [h1, h2.2, h3, intervalIntegral.integral_of_le hlu.le, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (Eventually.of_forall fun y => (mul_assoc _ _ _).symm)
  exact ⟨G,Y,hYm,hY,measure_identification_of_signed_compact_tests ν
    (volume.restrict (Ioo l u)) (G.lebesgueDensity x) hd hT⟩

end InterlacingDiffusions.Stochastic.ScalarCompactHorizonFamily
