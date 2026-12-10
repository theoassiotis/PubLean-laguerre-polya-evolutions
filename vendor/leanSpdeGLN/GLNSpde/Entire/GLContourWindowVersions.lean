import GLNSpde.Entire.HuaPickrellContourWindowVersions
import GLNSpde.Entire.GLPositiveZeroResidual

/-! Continuous versions of the GL contour-window tests in the relative
filtration used to glue the moving contours. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open MatrixBougerol.RelativeNullAugmentation

namespace GLNSpde
open Draft

private theorem exists_relativeContinuousMartingaleVersions_of_maskedIncrements
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time mΩ} (a : Ω → Time) (b : Time → Ω → Time) (E : Set Ω)
    (hb : ∀ p, Continuous (fun t => b t p)) (Y₁ Y₂ A : Ω → Path ℝ)
    (U V W : Process Ω ℝ) (hU : Martingale U F P) (hV : Martingale V F P)
    (hW : Martingale W F P)
    (hExact : ∀ᵐ p ∂P, ∀ t,
      U t p = E.indicator (fun q => Y₁ q (b t q) - Y₁ q (a q)) p ∧
      V t p = E.indicator (fun q => Y₂ q (b t q) - Y₂ q (a q)) p ∧
      W t p = U t p * V t p - E.indicator (fun q => A q (b t q) - A q (a q)) p) :
    let F' := relativeFiltration P F
    ∃ U' V' W' : Ω → Path ℝ,
      Martingale (fun t p => U' p t) F' P ∧ Martingale (fun t p => V' p t) F' P ∧
      Martingale (fun t p => W' p t) F' P ∧ ∀ᵐ p ∂P, ∀ t,
        U' p t = E.indicator (fun q => Y₁ q (b t q) - Y₁ q (a q)) p ∧
        V' p t = E.indicator (fun q => Y₂ q (b t q) - Y₂ q (a q)) p ∧
        W' p t = U' p t * V' p t - E.indicator (fun q => A q (b t q) - A q (a q)) p := by
  have hIncrement (Y : Ω → Path ℝ) (p : Ω) :
      Continuous (fun t => E.indicator (fun q => Y q (b t q) - Y q (a q)) p) := by
    by_cases he : p ∈ E
    · simp only [indicator_of_mem he]
      exact ((Y p).continuous.comp (hb p)).sub continuous_const
    · simp only [indicator_of_notMem he, continuous_const]
  have hc : ∀ᵐ p ∂P, Continuous (fun t => U t p) ∧
      Continuous (fun t => V t p) ∧ Continuous (fun t => W t p) := by
    filter_upwards [hExact] with p he
    have hu : Continuous (fun t => U t p) := (hIncrement Y₁ p).congr fun t => (he t).1.symm
    have hv : Continuous (fun t => V t p) := (hIncrement Y₂ p).congr fun t => (he t).2.1.symm
    exact ⟨hu, hv, ((hu.mul hv).sub (hIncrement A p)).congr fun t => (he t).2.2.symm⟩
  obtain ⟨U', hU', heU⟩ := exists_relativeContinuousMartingaleVersion hU (hc.mono fun _ h => h.1)
  obtain ⟨V', hV', heV⟩ := exists_relativeContinuousMartingaleVersion hV (hc.mono fun _ h => h.2.1)
  obtain ⟨W', hW', heW⟩ := exists_relativeContinuousMartingaleVersion hW (hc.mono fun _ h => h.2.2)
  refine ⟨U', V', W', hU', hV', hW', ?_⟩
  filter_upwards [heU, heV, heW, hExact] with p hu hv hw hp t
  exact ⟨(hu t).trans (hp t).1, (hv t).trans (hp t).2.1, by rw [hw t, hu t, hv t, (hp t).2.2]⟩

/-- The real GL contour tests give continuous relative martingales for the
masked increments of the canonical zero residuals and their bracket. -/
theorem exists_glFixedContourRootTests_continuousVersions
    (θ : ℝ) {μ : PathLaw LPPlus} (i j : ℕ)
    (a : Path LPPlus → Time) (b : Time → Path LPPlus → Time) (E : Set (Path LPPlus))
    (hStrict : ∀ᵐ p ∂μ.toMeasure, ∀ t,
      strictPositive (positiveCanonicalHomeomorph.symm (p t)).val.1)
    (hb : ∀ p, Continuous (fun t => b t p)) (Y₁ Y₂ A : Path LPPlus → Path ℝ)
    (hVersions : ∀ᵐ p ∂μ.toMeasure, ∀ t,
      Y₁ p t = glPositiveZeroResidual θ i t p ∧ Y₂ p t = glPositiveZeroResidual θ j t p ∧
      A p t = glPositiveZeroBracket i j t p)
    (U V W : Process (Path LPPlus) ℝ)
    (hU : Martingale U pathFiltration μ.toMeasure) (hV : Martingale V pathFiltration μ.toMeasure)
    (hW : Martingale W pathFiltration μ.toMeasure)
    (hRaw : ∀ᵐ p ∂μ.toMeasure, ∀ t,
      U t p = glFixedContourRootResidual θ id i a b E t p ∧
      V t p = glFixedContourRootResidual θ id j a b E t p ∧
      W t p = U t p * V t p - glFixedContourRootCompensator id i j a b E t p) :
    let F := relativeFiltration μ.toMeasure pathFiltration
    ∃ U' V' W' : Path LPPlus → Path ℝ,
      Martingale (fun t p => U' p t) F μ.toMeasure ∧
      Martingale (fun t p => V' p t) F μ.toMeasure ∧
      Martingale (fun t p => W' p t) F μ.toMeasure ∧ ∀ᵐ p ∂μ.toMeasure, ∀ t,
        U' p t = E.indicator (fun q => Y₁ q (b t q) - Y₁ q (a q)) p ∧
        V' p t = E.indicator (fun q => Y₂ q (b t q) - Y₂ q (a q)) p ∧
        W' p t = U' p t * V' p t - E.indicator (fun q => A q (b t q) - A q (a q)) p := by
  apply exists_relativeContinuousMartingaleVersions_of_maskedIncrements a b E hb
    Y₁ Y₂ A U V W hU hV hW
  filter_upwards [hStrict, hVersions, hRaw] with p hp hY hR t
  obtain ⟨hU₀,hV₀,hW₀⟩ := hR t
  rw [glFixedContourRootResidual_eq_zeroIncrement θ hp i a b E t] at hU₀
  rw [glFixedContourRootResidual_eq_zeroIncrement θ hp j a b E t] at hV₀
  rw [glFixedContourRootCompensator_eq_zeroIncrement hp i j a b E t] at hW₀
  by_cases he : p ∈ E
  · simpa only [indicator_of_mem he, (hY (b t p)).1, (hY (a p)).1,
      (hY (b t p)).2.1, (hY (a p)).2.1, (hY (b t p)).2.2, (hY (a p)).2.2]
      using (show _ ∧ _ ∧ _ from ⟨hU₀,hV₀,hW₀⟩)
  · simpa only [indicator_of_notMem he] using (show _ ∧ _ ∧ _ from ⟨hU₀,hV₀,hW₀⟩)

end GLNSpde
