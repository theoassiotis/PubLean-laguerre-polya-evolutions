import GLNSpde.Stochastic.StoppedComplexQuotientCutoff
import GLNSpde.Stochastic.VectorItoResidualBounds
import GLNSpde.Stochastic.ContinuousMartingaleVectorItoProcess
import GLNSpde.Entire.HuaPickrellMovingContourClocksPair
import ISDE.Characteristic.ResidualLocalizationAugmented

/-! Selected starting and ending clocks for bounded smooth quotient Itô tests. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set LaguerreGeneral.Internal
open scoped Interval NNReal Topology BigOperators

namespace GLNSpde
open Draft

variable {Ω ι : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable [Fintype ι] [DecidableEq ι]
variable {F : Filtration Time mΩ} {X : Time → Ω → ι → ℝ}

/-- The actual increment between the two finite clocks, selected by the
initial event. Both sides of the increment cap at the observation time. -/
def selectedFiniteClockIncrement (E : Set Ω) (σ β : Ω → Time) (Y : Process Ω ℝ) : Process Ω ℝ :=
  fun t => E.indicator ((fun p => Y (min t (β p)) p) - (fun p => Y (min t (σ p)) p))

omit [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι] in
private theorem continuous_selectedFiniteClockIncrement
    (E : Set Ω) (σ β : Ω → Time) {Y : Process Ω ℝ} (p : Ω)
    (hY : Continuous (fun t => Y t p)) :
    Continuous (fun t => selectedFiniteClockIncrement E σ β Y t p) := by
  by_cases hp : p ∈ E
  · simp only [selectedFiniteClockIncrement, indicator_of_mem hp, Pi.sub_apply]
    exact (hY.comp (continuous_id.min continuous_const)).sub
      (hY.comp (continuous_id.min continuous_const))
  · simp only [selectedFiniteClockIncrement, indicator_of_notMem hp]
    exact continuous_const

omit [Fintype ι] [DecidableEq ι] in
private theorem martingale_cap_of_continuous {Y : Process Ω ℝ}
    (hY : Martingale Y F P) (hYc : ∀ p, Continuous (fun t => Y t p)) (T : Time) :
    Martingale (fun t p => Y (min t T) p) F P := by
  have hT : IsStoppingTime F (fun _ : Ω => (T : WithTop Time)) := isStoppingTime_const F T
  have h := martingale_stoppedProcess_of_ae_eq hY.stronglyAdapted hYc hY (ae_of_all P hYc)
    hT (fun _ => ae_eq_rfl)
  have he : stoppedProcess Y (fun _ => (T : WithTop Time)) = fun t p => Y (min t T) p := by
    funext t p
    exact ISDE.stoppedProcess_coeTime_apply Y (fun _ => T) t p
  rwa [he] at h

/-- The selected-window residuals are continuous martingales with the
literal mixed-bracket increment, for any globally bounded C² tests. -/
theorem martingale_vectorItoSelectedWindow_pair
    (D : BoundedContinuousSemimartingale F P X)
    (hXa : StronglyAdapted F X) (hXc : ∀ p, Continuous (fun t => X t p))
    (hDa : ∀ i, StronglyAdapted F (fun t p => ∫ r in (0 : ℝ)..(t : ℝ), D.drift i r p))
    (f g : (ι → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (F₀ F₁ F₂ G₀ G₁ G₂ : ℝ≥0)
    (hf₀ : ∀ x, ‖f x‖ ≤ (F₀ : ℝ)) (hf₁ : ∀ i x, ‖vectorPartial f i x‖ ≤ (F₁ : ℝ))
    (hf₂ : ∀ i j x, ‖vectorSecondPartial f i j x‖ ≤ (F₂ : ℝ))
    (hg₀ : ∀ x, ‖g x‖ ≤ (G₀ : ℝ)) (hg₁ : ∀ i x, ‖vectorPartial g i x‖ ≤ (G₁ : ℝ))
    (hg₂ : ∀ i j x, ‖vectorSecondPartial g i j x‖ ≤ (G₂ : ℝ))
    (T : Time) (σ β : Ω → Time)
    (hσ : IsStoppingTime F (fun p => (σ p : WithTop Time)))
    (hβ : IsStoppingTime F (fun p => (β p : WithTop Time)))
    (hσβ : ∀ p, σ p ≤ β p) (hβT : ∀ p, β p ≤ T)
    (E : Set Ω) (hE : MeasurableSet[hσ.measurableSpace] E) :
    let U := selectedFiniteClockIncrement E σ β (vectorItoResidual D f)
    let V := selectedFiniteClockIncrement E σ β (vectorItoResidual D g)
    let Q := selectedFiniteClockIncrement E σ β (vectorItoMixedBracket D f g)
    Martingale U F P ∧ Martingale V F P ∧ StronglyAdapted F Q ∧
      Martingale (fun t p => U t p * V t p - Q t p) F P ∧
      ∀ p, Continuous (fun t => U t p) ∧ Continuous (fun t => V t p) ∧ Continuous (fun t => Q t p) := by
  intro U V Q
  let M (t : Time) (p : Ω) := vectorItoResidual D f (min t T) p
  let N (t : Time) (p : Ω) := vectorItoResidual D g (min t T) p
  let C (t : Time) (p : Ω) := vectorItoMixedBracket D f g (min t T) p
  have hfc (p : Ω) := continuous_vectorItoResidual D f hf p (hXc p)
  have hgc (p : Ω) := continuous_vectorItoResidual D g hg p (hXc p)
  have hqc (p : Ω) := continuous_vectorItoMixedBracket D f g hf hg p (hXc p)
  have hMc (p : Ω) : Continuous (fun t => M t p) := (hfc p).comp (continuous_id.min continuous_const)
  have hNc (p : Ω) : Continuous (fun t => N t p) := (hgc p).comp (continuous_id.min continuous_const)
  have hCc (p : Ω) : Continuous (fun t => C t p) := (hqc p).comp (continuous_id.min continuous_const)
  have hM : Martingale M F P := martingale_cap_of_continuous
    (martingale_vectorItoResidual D hXa hXc hDa f hf F₁ F₂ hf₁ hf₂) hfc T
  have hN : Martingale N F P := martingale_cap_of_continuous
    (martingale_vectorItoResidual D hXa hXc hDa g hg G₁ G₂ hg₁ hg₂) hgc T
  have hMN : Martingale (fun t p => M t p * N t p - C t p) F P :=
    martingale_cap_of_continuous
      (martingale_vectorItoResidual_product_compensated D hXa hXc hDa f g hf hg F₁ F₂ G₁ G₂ hf₁ hf₂ hg₁ hg₂)
      (fun p => ((hfc p).mul (hgc p)).sub (hqc p)) T
  let cap (A B C : ℝ≥0) : ℝ≥0 :=
    (2 * (A : ℝ) + ((∑ i, (B : ℝ) * (D.driftBound i : ℝ)) +
      (1/2 : ℝ) * ∑ i, ∑ j, (C : ℝ) * (D.covarianceBound i j : ℝ)) * (T : ℝ)).toNNReal
  have hMb (t : Time) (p : Ω) : ‖M t p‖ ≤ (cap F₀ F₁ F₂ : ℝ) :=
    (norm_vectorItoResidual_min_le D f F₀ F₁ F₂ hf₀ hf₁ hf₂ t T p).trans (Real.le_coe_toNNReal _)
  have hNb (t : Time) (p : Ω) : ‖N t p‖ ≤ (cap G₀ G₁ G₂ : ℝ) :=
    (norm_vectorItoResidual_min_le D g G₀ G₁ G₂ hg₀ hg₁ hg₂ t T p).trans (Real.le_coe_toNNReal _)
  have h := martingale_huaPickrellSelectedStoppedIncrement_product_compensated
    hM hN hMN hMc hNc hCc (cap F₀ F₁ F₂) (cap G₀ G₁ G₂) hMb hNb hσ hβ
    (fun p => WithTop.coe_le_coe.mpr (hσβ p)) hE
  have he (Y : Process Ω ℝ) (ρ : Ω → Time) (hρ : ∀ p, ρ p ≤ T) :
      stoppedProcess (fun t p => Y (min t T) p) (fun p => (ρ p : WithTop Time)) =
        fun t p => Y (min t (ρ p)) p := by
    funext t p
    rw [ISDE.stoppedProcess_coeTime_apply]
    change Y (min (min t (ρ p)) T) p = _
    rw [min_eq_left ((min_le_right t (ρ p)).trans (hρ p))]
  have hσT (p : Ω) := (hσβ p).trans (hβT p)
  have hTest : Martingale U F P ∧ Martingale V F P ∧ Martingale (fun t p => U t p * V t p - Q t p) F P := by
    unfold U V Q selectedFiniteClockIncrement
    simpa only [M, N, C, he _ _ hβT, he _ _ hσT, Pi.sub_apply]
      using h
  refine ⟨hTest.1, hTest.2.1, ?_, hTest.2.2, ?_⟩
  · have ha : StronglyAdapted F (fun t p => U t p * V t p - (U t p * V t p - Q t p)) :=
      (hTest.1.stronglyAdapted.mul hTest.2.1.stronglyAdapted).sub hTest.2.2.stronglyAdapted
    simpa only [sub_sub_cancel] using ha
  · intro p
    exact ⟨continuous_selectedFiniteClockIncrement E σ β p (hfc p),
      continuous_selectedFiniteClockIncrement E σ β p (hgc p),
      continuous_selectedFiniteClockIncrement E σ β p (hqc p)⟩

/-- Choose smooth cutoff representatives for both complex observations
and obtain the actual martingale tests between the selected clocks. -/
theorem exists_stoppedComplexQuotientIto_selectedWindow_pair
    (D : BoundedContinuousSemimartingale F P X)
    (hXa : StronglyAdapted F X) (hXc : ∀ p, Continuous (fun t => X t p))
    (hDa : ∀ i, StronglyAdapted F (fun t p => ∫ r in (0 : ℝ)..(t : ℝ), D.drift i r p))
    (A B A' B' : (ι → ℝ) →L[ℝ] ℂ) (L L' : ℂ →L[ℝ] ℝ) (R δ : ℝ) (hδ : 0 < δ)
    (T : Time) (σ β : Ω → Time)
    (hσ : IsStoppingTime F (fun p => (σ p : WithTop Time)))
    (hβ : IsStoppingTime F (fun p => (β p : WithTop Time)))
    (hσβ : ∀ p, σ p ≤ β p) (hβT : ∀ p, β p ≤ T)
    (E : Set Ω) (hE : MeasurableSet[hσ.measurableSpace] E) :
    ∃ (f g : (ι → ℝ) → ℝ) (F₀ F₁ F₂ G₀ G₁ G₂ : ℝ≥0),
      (ContDiff ℝ 2 f ∧ (∀ x, ‖f x‖ ≤ (F₀ : ℝ)) ∧
        (∀ i x, ‖vectorPartial f i x‖ ≤ (F₁ : ℝ)) ∧
        (∀ i j x, ‖vectorSecondPartial f i j x‖ ≤ (F₂ : ℝ)) ∧
        (∀ x, ‖x‖ ≤ R → δ ≤ ‖B x‖ → f =ᶠ[𝓝 x] (fun y => L (A y / B y)))) ∧
      (ContDiff ℝ 2 g ∧ (∀ x, ‖g x‖ ≤ (G₀ : ℝ)) ∧
        (∀ i x, ‖vectorPartial g i x‖ ≤ (G₁ : ℝ)) ∧
        (∀ i j x, ‖vectorSecondPartial g i j x‖ ≤ (G₂ : ℝ)) ∧
        (∀ x, ‖x‖ ≤ R → δ ≤ ‖B' x‖ → g =ᶠ[𝓝 x] (fun y => L' (A' y / B' y)))) ∧
      (let U := selectedFiniteClockIncrement E σ β (vectorItoResidual D f)
       let V := selectedFiniteClockIncrement E σ β (vectorItoResidual D g)
       let Q := selectedFiniteClockIncrement E σ β (vectorItoMixedBracket D f g)
       Martingale U F P ∧ Martingale V F P ∧ StronglyAdapted F Q ∧
         Martingale (fun t p => U t p * V t p - Q t p) F P ∧
         ∀ p, Continuous (fun t => U t p) ∧ Continuous (fun t => V t p) ∧ Continuous (fun t => Q t p)) := by
  obtain ⟨f, F₀, F₁, F₂, hf, hf₀, hf₁, hf₂, hfEq⟩ := exists_stoppedComplexQuotientCutoff_with_valueBound A B L R δ hδ
  obtain ⟨g, G₀, G₁, G₂, hg, hg₀, hg₁, hg₂, hgEq⟩ := exists_stoppedComplexQuotientCutoff_with_valueBound A' B' L' R δ hδ
  exact ⟨f, g, F₀, F₁, F₂, G₀, G₁, G₂, ⟨hf, hf₀, hf₁, hf₂, hfEq⟩, ⟨hg, hg₀, hg₁, hg₂, hgEq⟩,
    martingale_vectorItoSelectedWindow_pair D hXa hXc hDa f g hf hg F₀ F₁ F₂ G₀ G₁ G₂
      hf₀ hf₁ hf₂ hg₀ hg₁ hg₂ T σ β hσ hβ hσβ hβT E hE⟩

end GLNSpde
