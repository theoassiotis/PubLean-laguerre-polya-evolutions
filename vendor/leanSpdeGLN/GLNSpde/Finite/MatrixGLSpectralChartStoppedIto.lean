module

public import GLNSpde.Finite.MatrixGLSpectralChartAllTime

/-! Local spectral Itô on one all-time event and at arbitrary random prefix
times. The canonical integral is evaluated at the random time; no optional
stopping theorem is invoked or assumed. Prefix confinement stays explicit. -/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators NNReal ENNReal Topology
open LaguerreGeneral.Internal
open MatrixBougerol.MultiplicativeCoordinates

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde

open Draft



theorem spectralChart_cutoff_value {n : ℕ} (M : ComplexMatrix n) (i : Fin n)
    (g : (MatrixDriver n → ℝ) → ℝ)
    (hg : g =ᶠ[𝓝 (coordinatesOfMatrix (glLeftGram M))] spectralChartEigenvalue i) :
    g (coordinatesOfMatrix (glLeftGram M)) = (glMatrix_sortedGram M).1 i := by
  rw [hg.eq_of_nhds, spectralChartEigenvalue_coordinates _ (glLeftGram_isHermitian M)]
  rfl

section LocalIto

variable {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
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

include hcross hjoint hMI in
/-- One probability-one event supports the actual local spectral identity
at every horizon whose prefix stays within the cutoff chart. -/
theorem glMatrix_leftGram_actualSpectralIto_allTime (i : Fin n) :
    ∀ᵐ ω ∂P, ∀ T : Time,
      (∀ t : Time, t ≤ T → Function.Injective (glMatrix_sortedGram (M t ω)).1 ∧
        g =ᶠ[𝓝 (coordinatesOfMatrix (glLeftGram (M t ω)))] spectralChartEigenvalue i) →
      (glMatrix_sortedGram (M T ω)).1 i - (glMatrix_sortedGram (M 0 ω)).1 i =
        (∑ c, ∑ q, glGramPartialIto B hB F hBa hind M hMa hMc g hg c q T ω) +
          timeIntegral (fun t => (2*θ + 2*(n : ℝ))*(glMatrix_sortedGram (M t ω)).1 i +
            4*finiteInteraction 0 (glMatrix_sortedGram (M t ω)).1 i) T := by
  filter_upwards [glMatrix_leftGram_generatorIto_allTime B hB F hBa hind hcross hjoint
    M hMa hMc θ hMI g hg] with ω hω
  intro T hloc
  have hT := spectralChart_cutoff_value (M T ω) i g (hloc T le_rfl).2
  have hzero := spectralChart_cutoff_value (M 0 ω) i g (hloc 0 (zero_le : (0 : Time) ≤ T)).2
  have hI : timeIntegral (fun t => glGramGenerator θ g (M t ω)) T =
      timeIntegral (fun t => (2*θ+2*(n:ℝ))*(glMatrix_sortedGram (M t ω)).1 i +
        4*finiteInteraction 0 (glMatrix_sortedGram (M t ω)).1 i) T := by
    unfold timeIntegral
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le T.coe_nonneg] at hr
    have ht : r.toNNReal ≤ T := by
      apply NNReal.coe_le_coe.mp
      simpa only [Real.coe_toNNReal r hr.1] using hr.2
    exact glGramGenerator_eq_spectral_of_eventuallyEq (M r.toNNReal ω)
      (hloc r.toNNReal ht).1 i θ g (hloc r.toNNReal ht).2
  simpa only [glGramCoordinates, hT, hzero, hI] using hω T

include hcross hjoint hMI in
/-- Evaluate the checked all-time local spectral identity at any random
prefix time. In particular this applies to finite chart stopping times;
the prefix-confinement condition is retained exactly. -/
theorem glMatrix_leftGram_actualSpectralIto_randomTime (i : Fin n) (τ : Ω → Time) :
    ∀ᵐ ω ∂P,
      (∀ t : Time, t ≤ τ ω → Function.Injective (glMatrix_sortedGram (M t ω)).1 ∧
        g =ᶠ[𝓝 (coordinatesOfMatrix (glLeftGram (M t ω)))] spectralChartEigenvalue i) →
      (glMatrix_sortedGram (M (τ ω) ω)).1 i - (glMatrix_sortedGram (M 0 ω)).1 i =
        (∑ c, ∑ q, glGramPartialIto B hB F hBa hind M hMa hMc g hg c q (τ ω) ω) +
          timeIntegral (fun t => (2*θ + 2*(n : ℝ))*(glMatrix_sortedGram (M t ω)).1 i +
            4*finiteInteraction 0 (glMatrix_sortedGram (M t ω)).1 i) (τ ω) :=
  (glMatrix_leftGram_actualSpectralIto_allTime B hB F hBa hind hcross hjoint
    M hMa hMc θ hMI g hg i).mono fun ω hω => hω (τ ω)

end LocalIto

end GLNSpde
