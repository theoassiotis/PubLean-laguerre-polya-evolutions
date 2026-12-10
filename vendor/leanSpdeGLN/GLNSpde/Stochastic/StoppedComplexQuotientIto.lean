import GLNSpde.Stochastic.StoppedComplexQuotientCutoff
import GLNSpde.Stochastic.ContinuousMartingaleVectorItoProcess
import ISDE.Finite.ContinuousClosedExitMartingale

/-! Transfer finite-vector Itô and its compensated product to the
unmodified complex quotient on a safe stopped chart. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology Interval

namespace GLNSpde
open LaguerreGeneral.Internal

local notation "Time" => ℝ≥0

variable {Ω ι : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
variable [Fintype ι] [DecidableEq ι]
variable {F : Filtration Time mΩ} {X : Time → Ω → ι → ℝ}

private theorem vectorItoResidual_eq_of_germs
    (D : BoundedContinuousSemimartingale F P X) {f g : (ι → ℝ) → ℝ} {p : Ω}
    (hEq : ∀ t, f =ᶠ[𝓝 (X t p)] g) (t : Time) :
    vectorItoResidual D f t p = vectorItoResidual D g t p := by
  have h₁ (u : Time) (i : ι) := (vectorPartials_eq_of_eventuallyEq (hEq u)).1 i
  have h₂ (u : Time) (i j : ι) := (vectorPartials_eq_of_eventuallyEq (hEq u)).2 i j
  simp only [vectorItoResidual, vectorItoDrift, (hEq t).eq_of_nhds, (hEq 0).eq_of_nhds, h₁, h₂]

private theorem vectorItoMixedBracket_eq_of_germs
    (D : BoundedContinuousSemimartingale F P X) {f₁ f₂ g₁ g₂ : (ι → ℝ) → ℝ} {p : Ω}
    (hf : ∀ t, f₁ =ᶠ[𝓝 (X t p)] g₁) (hg : ∀ t, f₂ =ᶠ[𝓝 (X t p)] g₂) (t : Time) :
    vectorItoMixedBracket D f₁ f₂ t p = vectorItoMixedBracket D g₁ g₂ t p := by
  have hf₁ (u : Time) (i : ι) := (vectorPartials_eq_of_eventuallyEq (hf u)).1 i
  have hg₁ (u : Time) (i : ι) := (vectorPartials_eq_of_eventuallyEq (hg u)).1 i
  simp only [vectorItoMixedBracket, hf₁, hg₁]

variable [IsProbabilityMeasure P]

private theorem martingale_indicator_initial {M : Time → Ω → ℝ}
    (hM : Martingale M F P) {E : Set Ω} (hE : MeasurableSet[F 0] E) :
    Martingale (fun t => E.indicator (M t)) F P := by
  have hEm : MeasurableSet E := F.le 0 E hE
  apply ISDE.Finite.martingale_of_setIntegral_eq F _
    (fun t => (hM.stronglyAdapted t).indicator (F.mono zero_le E hE))
    (fun t => (hM.integrable t).indicator hEm)
  intro s t hst C hC
  simp only [integral_indicator hEm, Measure.restrict_restrict hEm]
  exact (hM.setIntegral_eq hst ((F.mono zero_le E hE).inter hC)).symm

/-- At the chosen horizon, the true quotient residuals and the mixed
compensator are those of the C² vector Itô theorem on the safe chart. -/
theorem stoppedComplexQuotientIto_pair_fixedTime
    (D : BoundedContinuousSemimartingale F P X)
    (hXa : StronglyAdapted F X) (hXc : ∀ᵐ p ∂P, Continuous (fun t => X t p))
    (A B A' B' : (ι → ℝ) →L[ℝ] ℂ) (L L' : ℂ →L[ℝ] ℝ) (R δ : ℝ) (hδ : 0 < δ)
    (hChart : ∀ᵐ p ∂P, ∀ t, ‖X t p‖ ≤ R ∧ δ ≤ ‖B (X t p)‖ ∧ δ ≤ ‖B' (X t p)‖)
    (T : Time) :
    let g (x : ι → ℝ) := L (A x / B x)
    let g' (x : ι → ℝ) := L' (A' x / B' x)
    ∃ M N Q : Time → Ω → ℝ,
      Martingale M F P ∧ Martingale N F P ∧
      (∀ᵐ p ∂P, Continuous (fun t => M t p) ∧ Continuous (fun t => N t p)) ∧
      (∀ᵐ p ∂P, M 0 p = 0 ∧ N 0 p = 0) ∧
      M T =ᵐ[P] vectorItoResidual D g T ∧ N T =ᵐ[P] vectorItoResidual D g' T ∧
      StronglyAdapted F Q ∧
      (∀ᵐ p ∂P, ∀ t, Q t p = vectorItoMixedBracket D g g' (min t T) p) ∧
      Martingale (fun t p => M t p * N t p - Q t p) F P := by
  intro g g'
  obtain ⟨f, C₁, C₂, hf, h₁, h₂, hfEq⟩ := exists_stoppedComplexQuotientCutoff A B L R δ hδ
  obtain ⟨f', C₁', C₂', hf', h₁', h₂', hfEq'⟩ := exists_stoppedComplexQuotientCutoff A' B' L' R δ hδ
  obtain ⟨M, N, Q, hM, hN, hMc, hM₀, hMT, hNT, hQa, hQ, hProd⟩ :=
    continuous_martingale_vector_ito_C2_pair_fixedTime D hXa hXc f f' hf hf'
      C₁ C₂ C₁' C₂' h₁ h₂ h₁' h₂' T
  have hEq : ∀ᵐ p ∂P, (∀ t, f =ᶠ[𝓝 (X t p)] g) ∧ (∀ t, f' =ᶠ[𝓝 (X t p)] g') :=
    hChart.mono fun p hp => ⟨fun t => hfEq _ (hp t).1 (hp t).2.1,
      fun t => hfEq' _ (hp t).1 (hp t).2.2⟩
  refine ⟨M, N, Q, hM, hN, hMc, hM₀, ?_, ?_, hQa, ?_, hProd⟩
  · exact hMT.trans (hEq.mono fun _ hp => vectorItoResidual_eq_of_germs D hp.1 T)
  · exact hNT.trans (hEq.mono fun _ hp => vectorItoResidual_eq_of_germs D hp.2 T)
  · filter_upwards [hEq, hQ] with p hp hq t
    exact (hq t).trans (vectorItoMixedBracket_eq_of_germs D hp.1 hp.2 (min t T))

/-- On an initial safe event, the exact stopped quotient residuals have
continuous true martingale versions with their exact compensated product.
The versions vanish on the complement, where the chart may be unsafe. -/
theorem stoppedComplexQuotientIto_pair_on_initialEvent
    (D : BoundedContinuousSemimartingale F P X)
    (hXa : StronglyAdapted F X) (hXc : ∀ p, Continuous (fun t => X t p))
    (hDa : ∀ i, StronglyAdapted F (fun t p => ∫ r in (0 : ℝ)..(t : ℝ), D.drift i r p))
    (A B A' B' : (ι → ℝ) →L[ℝ] ℂ) (L L' : ℂ →L[ℝ] ℝ) (R δ : ℝ) (hδ : 0 < δ)
    (E : Set Ω) (hE : MeasurableSet[F 0] E)
    (hChart : ∀ᵐ p ∂P, p ∈ E → ∀ t, ‖X t p‖ ≤ R ∧ δ ≤ ‖B (X t p)‖ ∧ δ ≤ ‖B' (X t p)‖) :
    let g (x : ι → ℝ) := L (A x / B x)
    let g' (x : ι → ℝ) := L' (A' x / B' x)
    ∃ M N Q : Time → Ω → ℝ,
      Martingale M F P ∧ Martingale N F P ∧ StronglyAdapted F Q ∧
      Martingale (fun t p => M t p * N t p - Q t p) F P ∧
      (∀ p, Continuous (fun t => M t p) ∧ Continuous (fun t => N t p) ∧ Continuous (fun t => Q t p)) ∧
      (∀ p, M 0 p = 0 ∧ N 0 p = 0 ∧ Q 0 p = 0) ∧
      ∀ᵐ p ∂P, ∀ t,
        M t p = E.indicator (vectorItoResidual D g t) p ∧
        N t p = E.indicator (vectorItoResidual D g' t) p ∧
        Q t p = E.indicator (vectorItoMixedBracket D g g' t) p := by
  classical
  intro g g'
  obtain ⟨f, C₁, C₂, hf, h₁, h₂, hfEq⟩ := exists_stoppedComplexQuotientCutoff A B L R δ hδ
  obtain ⟨f', C₁', C₂', hf', h₁', h₂', hfEq'⟩ := exists_stoppedComplexQuotientCutoff A' B' L' R δ hδ
  let M (t : Time) := E.indicator (vectorItoResidual D f t)
  let N (t : Time) := E.indicator (vectorItoResidual D f' t)
  let Q (t : Time) := E.indicator (vectorItoMixedBracket D f f' t)
  have hM : Martingale M F P := martingale_indicator_initial
    (martingale_vectorItoResidual D hXa hXc hDa f hf C₁ C₂ h₁ h₂) hE
  have hN : Martingale N F P := martingale_indicator_initial
    (martingale_vectorItoResidual D hXa hXc hDa f' hf' C₁' C₂' h₁' h₂') hE
  have hQa : StronglyAdapted F Q := fun t =>
    (stronglyAdapted_vectorItoMixedBracket D hXa hXc f f' hf hf' t).indicator (F.mono zero_le E hE)
  have hProd : Martingale (fun t p => M t p * N t p - Q t p) F P := by
    have he : (fun t p => M t p * N t p - Q t p) = fun t => E.indicator
        (fun p => vectorItoResidual D f t p * vectorItoResidual D f' t p - vectorItoMixedBracket D f f' t p) := by
      funext t p
      by_cases hp : p ∈ E <;> simp [M, N, Q, hp]
    rw [he]
    exact martingale_indicator_initial (martingale_vectorItoResidual_product_compensated D hXa hXc hDa
      f f' hf hf' C₁ C₂ C₁' C₂' h₁ h₂ h₁' h₂') hE
  refine ⟨M, N, Q, hM, hN, hQa, hProd, ?_, ?_, ?_⟩
  · intro p
    by_cases hp : p ∈ E
    · simpa only [M, N, Q, indicator_of_mem hp] using
        (show (Continuous (fun t => vectorItoResidual D f t p) ∧
            Continuous (fun t => vectorItoResidual D f' t p) ∧
            Continuous (fun t => vectorItoMixedBracket D f f' t p)) from
          ⟨continuous_vectorItoResidual D f hf p (hXc p), continuous_vectorItoResidual D f' hf' p (hXc p),
            continuous_vectorItoMixedBracket D f f' hf hf' p (hXc p)⟩)
    · simpa only [M, N, Q, indicator_of_notMem hp] using
        (show Continuous (fun _ : Time => (0 : ℝ)) ∧ Continuous (fun _ : Time => (0 : ℝ)) ∧
          Continuous (fun _ : Time => (0 : ℝ)) from ⟨continuous_const, continuous_const, continuous_const⟩)
  · intro p
    by_cases hp : p ∈ E <;> simp [M, N, Q, hp, vectorItoResidual, vectorItoDrift, vectorItoMixedBracket]
  · filter_upwards [hChart] with p hp t
    by_cases hm : p ∈ E
    · have hEq (u : Time) := hfEq _ (hp hm u).1 (hp hm u).2.1
      have hEq' (u : Time) := hfEq' _ (hp hm u).1 (hp hm u).2.2
      simp only [M, N, Q, indicator_of_mem hm]
      exact ⟨vectorItoResidual_eq_of_germs D hEq t, vectorItoResidual_eq_of_germs D hEq' t,
        vectorItoMixedBracket_eq_of_germs D hEq hEq' t⟩
    · simp only [M, N, Q, indicator_of_notMem hm, and_self]

end GLNSpde
