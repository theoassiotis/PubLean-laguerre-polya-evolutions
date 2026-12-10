module

public import GLNSpde.Finite.MatrixGLSpectralChartCovariance

/-! Actual local spectral Itô formula with all spectral derivative
premises discharged. The displayed confinement condition is pathwise and
explicit: the global cutoff must agree locally with the actual sorted
spectral coordinate throughout the interval. No assertion of noncollision
or confinement on an event of full measure is made here. -/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators NNReal ENNReal Topology
open LaguerreGeneral.Internal
open MatrixBougerol.MultiplicativeCoordinates

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde

open Draft

/-- For the actual sorted Gram spectrum, the source Itô equation holds on
each chart-confined simple path. Every perturbation/derivative hypothesis
of the earlier conditional bridge is now a checked theorem. -/
theorem glMatrix_leftGram_actualSpectralIto_onPath {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : MatrixDriver n → Time → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (F : Filtration Time mΩ) (hBa : ∀ a, StronglyAdapted F (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (F s) P)
    (hcross : ∀ a b, a ≠ b → ∀ s t, s ≤ t →
      IndepFun (fun ω => B a t ω - B a s ω) (fun ω => B b t ω - B b s ω) P)
    (hjoint : ∀ a b, a ≠ b → ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => (B a t ω - B a s ω, B b t ω - B b s ω)) inferInstance) (F s) P)
    (M : Process Ω (ComplexMatrix n)) (hMa : StronglyAdapted F M)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (θ : ℝ)
    (hMI : ∀ i j T, TendstoInMeasure P (fun m => rawGLMatrixItoSum M B i j T m) atTop
      (fun ω => M T ω i j - M 0 ω i j - timeIntegral (fun t => (θ : ℂ) * M t ω i j) T))
    (g : (MatrixDriver n → ℝ) → ℝ) (hg : ContDiff ℝ 2 g) (T : Time) (i : Fin n) :
    ∀ᵐ ω ∂P,
      (∀ t : Time, t ≤ T → Function.Injective (glMatrix_sortedGram (M t ω)).1 ∧
        g =ᶠ[𝓝 (coordinatesOfMatrix (glLeftGram (M t ω)))] spectralChartEigenvalue i) →
      (glMatrix_sortedGram (M T ω)).1 i - (glMatrix_sortedGram (M 0 ω)).1 i =
        (∑ c, ∑ q, glGramPartialIto B hB F hBa hind M hMa hMc g hg c q T ω) +
          timeIntegral (fun t => (2*θ + 2*(n : ℝ))*(glMatrix_sortedGram (M t ω)).1 i +
            4*finiteInteraction 0 (glMatrix_sortedGram (M t ω)).1 i) T := by
  have h := glMatrix_leftGram_spectralIto_onPath B hB F hBa hind hcross hjoint
    M hMa hMc θ hMI g hg T (fun t ω => (glMatrix_sortedGram (M t ω)).1) i
  exact h.mono fun ω hω hloc => hω fun t ht => by
    obtain ⟨U,hU⟩ := exists_spectralChartEigenvalue_derivativesInFrameAt (M t ω) (hloc t ht).1 i
    exact ⟨U,_,_,hU.congr_of_eventuallyEq (hloc t ht).2⟩

/-- Open-neighborhood version of the exact local spectral Itô adapter.
The hypothesis is only that the actual Gram coordinate path stays inside
one chosen simple neighborhood on which the cutoff agrees locally. -/
theorem glMatrix_leftGram_actualSpectralIto_onOpenPath {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : MatrixDriver n → Time → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (F : Filtration Time mΩ) (hBa : ∀ a, StronglyAdapted F (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (F s) P)
    (hcross : ∀ a b, a ≠ b → ∀ s t, s ≤ t →
      IndepFun (fun ω => B a t ω - B a s ω) (fun ω => B b t ω - B b s ω) P)
    (hjoint : ∀ a b, a ≠ b → ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => (B a t ω - B a s ω, B b t ω - B b s ω)) inferInstance) (F s) P)
    (M : Process Ω (ComplexMatrix n)) (hMa : StronglyAdapted F M)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (θ : ℝ)
    (hMI : ∀ i j T, TendstoInMeasure P (fun m => rawGLMatrixItoSum M B i j T m) atTop
      (fun ω => M T ω i j - M 0 ω i j - timeIntegral (fun t => (θ : ℂ) * M t ω i j) T))
    (g : (MatrixDriver n → ℝ) → ℝ) (hg : ContDiff ℝ 2 g)
    (S : Set (MatrixDriver n → ℝ))
    (hSsimple : ∀ z ∈ S, Function.Injective (fun j => spectralChartEigenvalue j z))
    (i : Fin n) (hSg : ∀ z ∈ S, g =ᶠ[𝓝 z] spectralChartEigenvalue i) (T : Time) :
    ∀ᵐ ω ∂P,
      (∀ t : Time, t ≤ T → coordinatesOfMatrix (glLeftGram (M t ω)) ∈ S) →
      (glMatrix_sortedGram (M T ω)).1 i - (glMatrix_sortedGram (M 0 ω)).1 i =
        (∑ c, ∑ q, glGramPartialIto B hB F hBa hind M hMa hMc g hg c q T ω) +
          timeIntegral (fun t => (2*θ + 2*(n : ℝ))*(glMatrix_sortedGram (M t ω)).1 i +
            4*finiteInteraction 0 (glMatrix_sortedGram (M t ω)).1 i) T := by
  apply (glMatrix_leftGram_actualSpectralIto_onPath B hB F hBa hind hcross hjoint
    M hMa hMc θ hMI g hg T i).mono
  intro ω hω hloc
  apply hω
  intro t ht
  refine ⟨?_,hSg _ (hloc t ht)⟩
  have hs := hSsimple _ (hloc t ht)
  change Function.Injective (OV.MatrixModel.eigenvalues
    ⟨glLeftGram (M t ω),glLeftGram_isHermitian (M t ω)⟩).x
  simpa only [spectralChartEigenvalue_coordinates _ (glLeftGram_isHermitian _)] using hs

end GLNSpde
