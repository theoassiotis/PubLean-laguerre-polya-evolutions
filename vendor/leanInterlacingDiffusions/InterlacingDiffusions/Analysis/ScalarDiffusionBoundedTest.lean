module

public import InterlacingDiffusions.Analysis.ScalarDiffusionLifetimeTrace
public import InterlacingDiffusions.Analysis.DiffusionCoefficientApproximation

/-! Bounded continuous state-noise and generator cutoffs are actually
constructed under (R) for global C² tests whose first two jets vanish outside
an interior compact segment. The test hypotheses do not strengthen (R). -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace InterlacingDiffusions

private theorem bound_continuous_zero_off_segment (f : ℝ → ℝ) (hf : Continuous f)
    (p q : ℝ) (hz : ∀ y, y ∉ Icc p q → f y=0) :
    ∃ C : ℝ≥0, ∀ y, ‖f y‖ ≤ (C : ℝ) := by
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨Real.toNNReal D,fun y => ?_⟩
  by_cases hy : y ∈ Icc p q
  · exact (hD y hy).trans (Real.le_coe_toNNReal D)
  · rw [hz y hy,norm_zero]
    exact (Real.toNNReal D).coe_nonneg

theorem ScalarDiffusionRegularOn.exists_bounded_generator_test
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (p q : ℝ) (hpq : p≤q) (hI : Icc p q ⊆ I)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (hz₁ : ∀ y, y ∉ Icc p q → deriv f y=0)
    (hz₂ : ∀ y, y ∉ Icc p q → iteratedDeriv 2 f y=0) :
    ∃ C₁ C₂ : ℝ≥0, (∀ y, ‖deriv f y‖ ≤ (C₁ : ℝ)) ∧
      (∀ y, ‖iteratedDeriv 2 f y‖ ≤ (C₂ : ℝ)) ∧
      ∃ H G : ℝ → ℝ, Continuous H ∧ Continuous G ∧
        ∃ CH CG : ℝ≥0, (∀ y, ‖H y‖ ≤ (CH : ℝ)) ∧ (∀ y, ‖G y‖ ≤ (CG : ℝ)) ∧
          (∀ y ∈ I,H y=deriv f y*Real.sqrt (2*a y)) ∧
          (∀ y ∈ I,G y=scalarDiffusionGenerator a b f y) := by
  have hdf : Continuous (deriv f) := by
    simpa only [iteratedDeriv_one] using hf.continuous_iteratedDeriv 1 (by norm_num)
  have hddf : Continuous (iteratedDeriv 2 f) := hf.continuous_iteratedDeriv' 2
  obtain ⟨C₁,h₁⟩ := bound_continuous_zero_off_segment (deriv f) hdf p q hz₁
  obtain ⟨C₂,h₂⟩ := bound_continuous_zero_off_segment (iteratedDeriv 2 f) hddf p q hz₂
  let ae := Analysis.retractCoefficient a p q hpq
  let be := Analysis.retractCoefficient b p q hpq
  have hac : Continuous ae := (Analysis.retractCoefficient_uniformContinuous hpq
    (R.diffusion.continuousOn.mono hI)).continuous
  have hbc : Continuous be := (Analysis.retractCoefficient_uniformContinuous hpq (R.drift.mono hI)).continuous
  let H := fun y => deriv f y*Real.sqrt (2*ae y)
  let G := fun y => ae y*iteratedDeriv 2 f y+be y*deriv f y
  have hH : Continuous H := hdf.mul (Real.continuous_sqrt.comp (continuous_const.mul hac))
  have hG : Continuous G := (hac.mul hddf).add (hbc.mul hdf)
  have hHz : ∀ y, y ∉ Icc p q → H y=0 := by
    intro y hy
    simp only [H,hz₁ y hy,zero_mul]
  have hGz : ∀ y, y ∉ Icc p q → G y=0 := by
    intro y hy
    simp only [G,hz₁ y hy,hz₂ y hy,mul_zero,add_zero]
  obtain ⟨CH,hHb⟩ := bound_continuous_zero_off_segment H hH p q hHz
  obtain ⟨CG,hGb⟩ := bound_continuous_zero_off_segment G hG p q hGz
  refine ⟨C₁,C₂,h₁,h₂,H,G,hH,hG,CH,CG,hHb,hGb,?_,?_⟩
  · intro y hy
    by_cases hseg : y ∈ Icc p q
    · dsimp only [H,ae]
      rw [Analysis.retractCoefficient_eq hpq hseg]
    · rw [hHz y hseg,hz₁ y hseg,zero_mul]
  · intro y hy
    have htwo : iteratedDeriv 2 f=deriv (deriv f) := by
      rw [show (2 : ℕ)=1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one]
    by_cases hseg : y ∈ Icc p q
    · dsimp only [G,ae,be,scalarDiffusionGenerator]
      rw [Analysis.retractCoefficient_eq hpq hseg,Analysis.retractCoefficient_eq hpq hseg,htwo]
    · rw [hGz y hseg,scalarDiffusionGenerator,←htwo,hz₁ y hseg,hz₂ y hseg,mul_zero,mul_zero,add_zero]

end InterlacingDiffusions
