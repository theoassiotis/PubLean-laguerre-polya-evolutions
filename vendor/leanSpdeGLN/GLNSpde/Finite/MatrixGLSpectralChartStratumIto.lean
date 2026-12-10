module

public import GLNSpde.Finite.MatrixGLSpectralChartStratumClock
public import GLNSpde.Finite.MatrixGLSpectralChartLocalSDE

/-! Actual stopped spectral Itô characteristics on entire compact positive
simple strata. These discharge the analytical localization inputs of the
remaining stopped martingale-problem/law uniqueness comparison. -/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators NNReal ENNReal Topology
open LaguerreGeneral.Internal
open MatrixBougerol.MultiplicativeCoordinates

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde

open Draft

/-- The actual sorted Gram spectrum obeys the exact source drift through
the literal finite exit of a whole compact spectral stratum. The cutoff
tests exist by `spectralChartCompactStratum_noise_chart`; no derivative,
frame, or path-confinement premise is supplied to this theorem. -/
theorem glMatrix_leftGram_actualSpectralIto_stratumExit
    {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : MatrixDriver n → Time → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (F : Filtration Time mΩ) (hBa : ∀ a, StronglyAdapted F (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω-B a s ω) inferInstance) (F s) P)
    (hcross : ∀ a b, a ≠ b → ∀ s t, s ≤ t →
      IndepFun (fun ω => B a t ω-B a s ω) (fun ω => B b t ω-B b s ω) P)
    (hjoint : ∀ a b, a ≠ b → ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => (B a t ω-B a s ω,B b t ω-B b s ω)) inferInstance) (F s) P)
    (M : Process Ω (ComplexMatrix n)) (hMa : StronglyAdapted F M)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (θ : ℝ)
    (hMI : ∀ i j S, TendstoInMeasure P (fun k => rawGLMatrixItoSum M B i j S k) atTop
      (fun ω => M S ω i j-M 0 ω i j-timeIntegral (fun t => (θ:ℂ)*M t ω i j) S))
    (m : ℕ) (T : Time) (g : (MatrixDriver n → ℝ) → ℝ) (hg : ContDiff ℝ 2 g)
    (i : Fin n)
    (hchart : ∀ w ∈ spectralChartCompactStratum n m, g =ᶠ[𝓝 w] spectralChartEigenvalue i)
    (hzero : ∀ᵐ ω ∂P, glGramCoordinates M 0 ω ∈ spectralChartCompactStratum n m) :
    ∀ᵐ ω ∂P,
      (glMatrix_sortedGram (M (spectralChartStratumExit M m T ω) ω)).1 i -
        (glMatrix_sortedGram (M 0 ω)).1 i =
      (∑ c, ∑ q, glGramPartialIto B hB F hBa hind M hMa hMc g hg c q
          (spectralChartStratumExit M m T ω) ω) +
        timeIntegral (fun t => (2*θ+2*(n:ℝ))*(glMatrix_sortedGram (M t ω)).1 i +
          4*finiteInteraction 0 (glMatrix_sortedGram (M t ω)).1 i) (spectralChartStratumExit M m T ω) := by
  filter_upwards [glMatrix_leftGram_actualSpectralIto_randomTime B hB F hBa hind hcross hjoint
    M hMa hMc θ hMI g hg i (spectralChartStratumExit M m T),hMc,hzero] with ω hω hM h0
  apply hω
  intro t ht
  exact ⟨(spectralChartStratumExit_prefix_simple_positive M m T ω hM h0 t ht).1,
    hchart _ (spectralChartStratumExit_prefix M m T ω hM h0 t ht)⟩

/-- The corresponding exact mixed covariance contraction is valid
throughout the complete stopped compact prefix, including its endpoint. -/
theorem glMatrix_leftGram_actualSpectralCovariance_stratumExit
    {n : ℕ} {Ω : Type} (M : Process Ω (ComplexMatrix n)) (m : ℕ) (T : Time)
    (g : Fin n → (MatrixDriver n → ℝ) → ℝ)
    (hchart : ∀ w ∈ spectralChartCompactStratum n m, ∀ i, g i =ᶠ[𝓝 w] spectralChartEigenvalue i)
    (ω : Ω) (hM : Continuous (fun t => M t ω))
    (hzero : glGramCoordinates M 0 ω ∈ spectralChartCompactStratum n m)
    (t : Time) (ht : t ≤ spectralChartStratumExit M m T ω) (i j : Fin n) :
    (1/4 : ℝ) * (∑ a : MatrixDriver n,
      fderiv ℝ (g i) (coordinatesOfMatrix (glLeftGram (M t ω)))
        (coordinatesOfMatrix (glLeftGramDiffusion a (M t ω))) *
      fderiv ℝ (g j) (coordinatesOfMatrix (glLeftGram (M t ω)))
        (coordinatesOfMatrix (glLeftGramDiffusion a (M t ω)))) =
      if i=j then ((glMatrix_sortedGram (M t ω)).1 i)^2 else 0 :=
  spectralChart_cutoff_edge_covariance (M t ω)
    (spectralChartStratumExit_prefix_simple_positive M m T ω hM hzero t ht).1 i j (g i) (g j)
    (hchart _ (spectralChartStratumExit_prefix M m T ω hM hzero t ht) i)
    (hchart _ (spectralChartStratumExit_prefix M m T ω hM hzero t ht) j)

end GLNSpde
