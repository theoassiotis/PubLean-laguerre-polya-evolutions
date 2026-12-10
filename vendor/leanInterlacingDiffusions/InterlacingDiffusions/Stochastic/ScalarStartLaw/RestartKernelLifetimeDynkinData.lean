module

public import InterlacingDiffusions.Analysis.ScalarDiffusionCompactEscape
public import InterlacingDiffusions.Analysis.ScalarDiffusionLifetimeTrace
public import InterlacingDiffusions.Stochastic.CompactExitDynkinPrefix
public import Mathlib.Analysis.Calculus.Deriv.Support

/-! Compactly supported tests and bounded time occupation for actual interior
lifetime Dynkin evolution. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private theorem support_scalarGenerator_subset (a b f : ℝ → ℝ) :
    tsupport (scalarDiffusionGenerator a b f) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro y hy
  by_contra h
  have h' : y ∉ tsupport (deriv f) := fun h' => h (tsupport_deriv_subset h')
  have h₁ := deriv_of_notMem_tsupport h
  have h₂ := deriv_of_notMem_tsupport h'
  exact hy (by simp [scalarDiffusionGenerator,h₁,h₂])

/-- A compactly supported interior C² test has a continuous compactly
supported generator, with the same containing support. -/
theorem scalarGenerator_continuous_compactSupport {a b : ℝ → ℝ} {I : Set ℝ}
    (R : ScalarDiffusionRegularOn a b I) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hK : HasCompactSupport f) (hKI : tsupport f ⊆ I) :
    Continuous (scalarDiffusionGenerator a b f) ∧
      HasCompactSupport (scalarDiffusionGenerator a b f) ∧
      tsupport (scalarDiffusionGenerator a b f) ⊆ tsupport f := by
  have h₁ : Continuous (deriv f) := by
    simpa only [iteratedDeriv_one] using hf.continuous_iteratedDeriv 1 (by norm_num)
  have h₂ : Continuous (deriv (deriv f)) := by
    simpa only [show (2 : ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_zero]
      using hf.continuous_iteratedDeriv' 2
  have hGK := support_scalarGenerator_subset a b f
  refine ⟨?_, hK.of_isClosed_subset (isClosed_tsupport _) hGK, hGK⟩
  apply continuous_iff_continuousAt.mpr
  intro y
  by_cases hy : y ∈ I
  · exact ((R.diffusion.continuousOn.mul h₂.continuousOn).add (R.drift.mul h₁.continuousOn)).continuousAt
      (R.isOpen.mem_nhds hy)
  · have h0 : ContinuousAt (fun _ : ℝ => (0 : ℝ)) y := continuousAt_const
    refine h0.congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds (fun h => hy (hKI h))] with z hz
    exact image_eq_zero_of_notMem_tsupport (fun h => hz (hGK h))

/-- An explicit nonnegative global norm bound for a continuous compactly
supported real test. -/
theorem exists_nnreal_bound_of_compactSupport {f : ℝ → ℝ} (hf : Continuous f)
    (hK : HasCompactSupport f) : ∃ C : ℝ≥0, ∀ y, ‖f y‖ ≤ (C : ℝ) := by
  obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨D.toNNReal,fun y => ?_⟩
  by_cases hy : y ∈ tsupport f
  · exact (hD y hy).trans (Real.le_coe_toNNReal D)
  · rw [image_eq_zero_of_notMem_tsupport hy,norm_zero]
    exact NNReal.coe_nonneg _

section Occupation

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {g : ℝ → ℝ}

/-- Joint measurability of bounded-time integrands under a literal strict
survival event. -/
theorem measurable_occupation_integrand
    (hX : Measurable (fun p : ℝ≥0 × Ω => X p.1 p.2)) (hτ : Measurable τ)
    (hg : Measurable g) :
    Measurable (fun p : ℝ × Ω => scalarLifetimeCutoff τ X g p.1.toNNReal p.2) := by
  apply Measurable.ite
  · exact measurableSet_lt (WithTop.continuous_coe.measurable.comp
      (measurable_real_toNNReal.comp measurable_fst)) (hτ.comp measurable_snd)
  · exact hg.comp (hX.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd))
  · exact measurable_const

/-- On a bounded deterministic horizon, integrating an actual strict-killed
occupation first in time or first in sample gives the same expectation. -/
theorem integral_bounded_occupation_swap
    (hX : Measurable (fun p : ℝ≥0 × Ω => X p.1 p.2)) (hτ : Measurable τ)
    (hg : Measurable g) (C : ℝ≥0) (hC : ∀ y, ‖g y‖ ≤ (C : ℝ)) (t : ℝ≥0) :
    (∫ ω, (∫ r in Ioc (0 : ℝ) (t : ℝ), scalarLifetimeCutoff τ X g r.toNNReal ω) ∂P) =
      ∫ r in Ioc (0 : ℝ) (t : ℝ), ∫ ω, scalarLifetimeCutoff τ X g r.toNNReal ω ∂P := by
  let μ := volume.restrict (Ioc (0 : ℝ) (t : ℝ))
  let : IsFiniteMeasure μ := ⟨by dsimp only [μ]; rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  let G := fun p : ℝ × Ω => scalarLifetimeCutoff τ X g p.1.toNNReal p.2
  have hG : Measurable G := measurable_occupation_integrand hX hτ hg
  have hGi : Integrable G (μ.prod P) := Integrable.of_bound hG.aestronglyMeasurable C (by
    apply Eventually.of_forall
    intro p
    dsimp only [G,scalarLifetimeCutoff]
    split_ifs
    · exact hC _
    · simpa only [norm_zero] using C.coe_nonneg)
  exact (integral_integral_swap (f := fun (r : ℝ) (ω : Ω) => scalarLifetimeCutoff τ X g r.toNNReal ω) hGi).symm

/-- Including the finite exit endpoint in a bounded occupation changes no
Lebesgue integral. -/
theorem integral_strict_occupation_eq_stopped (Y : ℝ≥0 → ℝ) (g : ℝ → ℝ) (t q : ℝ≥0) :
    (∫ r in Ioc (0 : ℝ) (t : ℝ), if r.toNNReal < q then g (Y r.toNNReal) else 0) =
      ∫ r in Ioc (0 : ℝ) ((min t q : ℝ≥0) : ℝ), g (Y r.toNNReal) := by
  have hEq : (fun r : ℝ => if r.toNNReal < q then g (Y r.toNNReal) else 0) =ᵐ[
      volume.restrict (Ioc (0 : ℝ) (t : ℝ))]
      (Iic (q : ℝ)).indicator (fun r : ℝ => g (Y r.toNNReal)) := by
    filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume (q : ℝ)), ae_restrict_mem measurableSet_Ioc]
      with r hr hrt
    have he : r.toNNReal < q ↔ r ≤ (q : ℝ) := by
      rw [← NNReal.coe_lt_coe,Real.coe_toNNReal r hrt.1.le]
      exact lt_iff_le_and_ne.trans (and_iff_left hr)
    simp only [indicator_apply,mem_Iic,he]
  have hSet : Ioc (0 : ℝ) (t : ℝ) ∩ Iic (q : ℝ) = Ioc 0 (min (t : ℝ) (q : ℝ)) := by
    ext r
    simp only [mem_inter_iff,mem_Ioc,mem_Iic,le_min_iff]
    tauto
  rw [integral_congr_ae hEq, setIntegral_indicator measurableSet_Iic, NNReal.coe_min, hSet]

end Occupation
end InterlacingDiffusions.Stochastic.ScalarStartLaw
