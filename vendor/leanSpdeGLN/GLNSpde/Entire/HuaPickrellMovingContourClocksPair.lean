import GLNSpde.Entire.HuaPickrellMovingContourClocksMartingale
import GLNSpde.Stochastic.StoppedIncrementProduct

/-! Select both martingale increments and their common mixed covariance
increment using an event observed at the initial clock. -/

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal

namespace GLNSpde

open Draft

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : Filtration Time mΩ}

/-- A preselected bounded stopped increment pair has the corresponding
preselected mixed compensator in the original filtration. -/
theorem martingale_huaPickrellSelectedStoppedIncrement_product_compensated
    {M N Q : Process Ω ℝ} (hM : Martingale M F P) (hN : Martingale N F P)
    (hMNQ : Martingale (fun t p => M t p * N t p - Q t p) F P)
    (hMc : ∀ p, Continuous (fun t => M t p)) (hNc : ∀ p, Continuous (fun t => N t p))
    (hQc : ∀ p, Continuous (fun t => Q t p))
    (C D : ℝ≥0) (hMb : ∀ t p, ‖M t p‖ ≤ (C : ℝ)) (hNb : ∀ t p, ‖N t p‖ ≤ (D : ℝ))
    {σ τ : Ω → WithTop Time} (hσ : IsStoppingTime F σ) (hτ : IsStoppingTime F τ) (hστ : σ ≤ τ)
    {A : Set Ω} (hA : MeasurableSet[hσ.measurableSpace] A) :
    let U := stoppedProcess M τ - stoppedProcess M σ
    let V := stoppedProcess N τ - stoppedProcess N σ
    Martingale (fun t => A.indicator (U t)) F P ∧
      Martingale (fun t => A.indicator (V t)) F P ∧
      Martingale (fun t p => (A.indicator (U t) p) * (A.indicator (V t) p) -
        A.indicator (stoppedProcess Q τ t - stoppedProcess Q σ t) p) F P := by
  classical
  refine ⟨martingale_huaPickrellSelectedStoppedIncrement hM hMc hσ hτ hστ hA,
    martingale_huaPickrellSelectedStoppedIncrement hN hNc hσ hτ hστ hA, ?_⟩
  let ρ := A.piecewise τ σ
  have hρ : IsStoppingTime F ρ := isStoppingTime_piecewise_of_measurable_at_start hσ hτ hστ hA
  have hσρ : σ ≤ ρ := by
    intro p
    by_cases hp : p ∈ A
    · simpa only [ρ, Set.piecewise_eq_of_mem _ _ _ hp] using hστ p
    · rw [show ρ p = σ p from Set.piecewise_eq_of_notMem _ _ _ hp]
  have h := (martingale_stoppedIncrement_product_compensated hM hN hMNQ hMc hNc hQc
    C D hMb hNb hσ hρ hσρ).2.2
  convert h using 1
  funext t p
  by_cases hp : p ∈ A
  · simp only [indicator_of_mem hp, Pi.sub_apply, stoppedProcess, ρ,
      Set.piecewise_eq_of_mem _ _ _ hp]
  · simp only [indicator_of_notMem hp, Pi.sub_apply, stoppedProcess, ρ,
      Set.piecewise_eq_of_notMem _ _ _ hp, sub_self, zero_mul]

end GLNSpde
