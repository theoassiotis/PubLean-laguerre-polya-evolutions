module

public import GLNSpde.Finite.MatrixGLSpectralQuarterBrownian
public import GLNSpde.Finite.MatrixGLSpectralLogRegularity

/-! The actual source-normalized spectral logarithms satisfy the exact
finite additive log SDE throughout their concrete compact-stratum prefix.
Brownian law and full-filtration independence are proved in the sibling leaf. -/

@[expose] public section
open Filter Set MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators NNReal ENNReal Topology
namespace GLNSpde
open Draft
set_option backward.isDefEq.respectTransparency false
section Source
variable {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : MatrixDriver n → Time → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (F : Filtration Time mΩ) (hBa : ∀ a, StronglyAdapted F (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω-B a s ω) inferInstance) (F s) P)
    (M : Process Ω (ComplexMatrix n)) (hMa : StronglyAdapted F M)
    (hMc : ∀ ω, Continuous (fun t => M t ω))
    (m : ℕ) (T : Time)
    (g : Fin n → (MatrixDriver n → ℝ) → ℝ) (hg : ∀ i, ContDiff ℝ 2 (g i))
    (ε : Fin n → ℝ) (hε : ∀ i, 0 < ε i)



/-- The actual source-normalized spectral log process, in increasing order. -/
noncomputable def spectralChartEdgeLogProcess : Process Ω (Fin n → ℝ) :=
  fun t ω => spectralChartLogEdgePath
    (fun u j => Real.log ((glMatrix_sortedGram (M u ω)).1 j)) t

variable
    (hcross : ∀ a b, a ≠ b → ∀ s t, s ≤ t →
      IndepFun (fun ω => B a t ω-B a s ω) (fun ω => B b t ω-B b s ω) P)
    (hjoint : ∀ a b, a ≠ b → ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => (B a t ω-B a s ω,B b t ω-B b s ω)) inferInstance) (F s) P)
    (hchart : ∀ w ∈ spectralChartCompactStratum n m,
      Function.Injective (fun j => spectralChartEigenvalue j w) ∧
        ∀ i, ε i ≤ spectralChartEigenvalue i w ∧ g i =ᶠ[𝓝 w] spectralChartEigenvalue i)
    (hzero : ∀ᵐ ω ∂P, glGramCoordinates M 0 ω ∈ spectralChartCompactStratum n m)



include hcross hjoint hchart hzero in
/-- Exact source-(7) log equation on the actual finite compact prefix.
All drift integrability is proved from continuity and prefix positivity and
simplicity. The only SDE input is the literal matrix left-sum limit. -/
theorem glMatrix_leftGram_actualEdgeLogSDE_onStratumPrefix (θ : ℝ) (i : Fin n)
    (l : (MatrixDriver n → ℝ) → ℝ) (hl : ContDiff ℝ 2 l)
    (hlchart : ∀ w ∈ spectralChartCompactStratum n m,
      l =ᶠ[𝓝 w] (fun z => Real.log (spectralChartEigenvalue i.rev z)))
    (hMI : ∀ j k S, TendstoInMeasure P (fun q => rawGLMatrixItoSum M B j k S q) atTop
      (fun ω => M S ω j k-M 0 ω j k-timeIntegral (fun t => (θ:ℂ)*M t ω j k) S)) :
    ∀ᵐ ω ∂P, ∀ S : Time, S/4 ≤ spectralChartStratumExit M m T ω →
      spectralChartEdgeLogProcess M S ω i-spectralChartEdgeLogProcess M 0 ω i =
        spectralChartEdgeBrownianVector B hB F hBa hind M hMa hMc m T g hg ε hε S ω i+
          timeIntegral (fun t => glLogParticleDrift θ (spectralChartEdgeLogProcess M t ω) i) S := by
  have hIto := glMatrix_leftGram_actualLogSpectralSDE_onStratumPrefix B hB F hBa hind M hMa hMc
    m T g hg ε hε hchart hzero i.rev l hl hlchart hcross hjoint θ hMI
  filter_upwards [hIto,hzero] with ω hω h0
  intro S hS
  have hpos (t : Time) (ht : t ≤ S/4) :=
    spectralChartStratumExit_prefix_simple_positive M m T ω (hMc ω) h0 t (ht.trans hS)
  have hi := matrix_logDrift_intervalIntegrable_prefix θ
    (fun t => (glMatrix_sortedGram (M t ω)).1)
    (continuous_subtype_val.comp (continuous_glMatrix_sortedGram.comp (hMc ω))) (S/4)
    (fun t ht => (hpos t ht).1) (fun t ht => (hpos t ht).2) i.rev
  exact spectralChart_log_edge_equation θ
    (fun t j => Real.log ((glMatrix_sortedGram (M t ω)).1 j))
    (fun t => spectralChartStratumBrownianVector B hB F hBa hind M hMa hMc m T g hg ε hε t ω)
    S i hi (hω (S/4) hS)

end Source
end GLNSpde
