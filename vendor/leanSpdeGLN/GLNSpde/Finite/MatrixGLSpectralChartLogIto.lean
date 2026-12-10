module

public import GLNSpde.Finite.MatrixGLSpectralChartLogTests

/-! The genuine unscaled logarithmic spectral equation through a whole
compact-stratum exit, with the exact additive correction 2*n. -/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators NNReal ENNReal Topology
open LaguerreGeneral.Internal
open MatrixBougerol.MultiplicativeCoordinates

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde

open Draft

theorem spectralChart_logCutoff_value {n : ℕ} (M : ComplexMatrix n) (i : Fin n)
    (g : (MatrixDriver n → ℝ) → ℝ)
    (hg : g =ᶠ[𝓝 (coordinatesOfMatrix (glLeftGram M))]
      (fun z => Real.log (spectralChartEigenvalue i z))) :
    g (coordinatesOfMatrix (glLeftGram M)) = Real.log ((glMatrix_sortedGram M).1 i) := by
  rw [hg.eq_of_nhds,spectralChartEigenvalue_coordinates _ (glLeftGram_isHermitian M)]
  rfl

/-- Actual stopped log-spectral Itô formula, with all log derivative and
quadratic-variation corrections checked. Tests exist on the whole compact
stratum by `spectralChartLogEigenvalue_exists_compact_extension`. -/
theorem glMatrix_leftGram_actualLogSpectralIto_stratumExit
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
    (m : ℕ) (T : Time) (g : (MatrixDriver n → ℝ) → ℝ) (hg : ContDiff ℝ 2 g) (i : Fin n)
    (hchart : ∀ w ∈ spectralChartCompactStratum n m,
      g =ᶠ[𝓝 w] (fun z => Real.log (spectralChartEigenvalue i z)))
    (hzero : ∀ᵐ ω ∂P, glGramCoordinates M 0 ω ∈ spectralChartCompactStratum n m) :
    ∀ᵐ ω ∂P,
      Real.log ((glMatrix_sortedGram (M (spectralChartStratumExit M m T ω) ω)).1 i) -
        Real.log ((glMatrix_sortedGram (M 0 ω)).1 i) =
      (∑ c, ∑ q, glGramPartialIto B hB F hBa hind M hMa hMc g hg c q
          (spectralChartStratumExit M m T ω) ω) +
        timeIntegral (fun t => 4*glLogParticleDrift θ
          (fun j => Real.log ((glMatrix_sortedGram (M t ω)).1 j)) i+2*(n:ℝ))
          (spectralChartStratumExit M m T ω) := by
  filter_upwards [glMatrix_leftGram_generatorIto_allTime B hB F hBa hind hcross hjoint
    M hMa hMc θ hMI g hg,hMc,hzero] with ω hω hM h0
  let τ := spectralChartStratumExit M m T ω
  have hval (t : Time) (ht : t ≤ τ) := spectralChart_logCutoff_value (M t ω) i g
    (hchart _ (spectralChartStratumExit_prefix M m T ω hM h0 t ht))
  have hInt : timeIntegral (fun t => glGramGenerator θ g (M t ω)) τ =
      timeIntegral (fun t => 4*glLogParticleDrift θ
        (fun j => Real.log ((glMatrix_sortedGram (M t ω)).1 j)) i+2*(n:ℝ)) τ := by
    unfold timeIntegral
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le τ.coe_nonneg] at hr
    have ht : r.toNNReal ≤ τ := by
      apply NNReal.coe_le_coe.mp
      simpa only [Real.coe_toNNReal r hr.1] using hr.2
    have hs := spectralChartStratumExit_prefix_simple_positive M m T ω hM h0 r.toNNReal ht
    exact glGramGenerator_spectralChartLogCutoff θ (M r.toNNReal ω) hs.1 hs.2 i g
      (hchart _ (spectralChartStratumExit_prefix M m T ω hM h0 r.toNNReal ht))
  simpa only [glGramCoordinates,hval τ le_rfl,hval 0 bot_le,hInt] using hω τ

end GLNSpde
