module

public import GLNSpde.Finite.MatrixGLSpectralChartClock

/-! Exact actual spectral Itô at a concrete finite chart exit. The chart,
its globally smooth cutoff and its strictly smaller closed ball are
constructed from the genuine simple sorted spectral map. -/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators NNReal ENNReal Topology
open LaguerreGeneral.Internal
open MatrixBougerol.MultiplicativeCoordinates

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde

open Draft

/-- A compactly supported globally smooth spectral test can agree locally
at every point of a nontrivial closed coordinate ball around any simple
point. The ball remains entirely inside the simple-spectrum locus. -/
theorem spectralChartEigenvalue_exists_closed_local_test {n : ℕ}
    (z : MatrixDriver n → ℝ)
    (hs : Function.Injective (fun j => spectralChartEigenvalue j z)) (i : Fin n) :
    ∃ (g : (MatrixDriver n → ℝ) → ℝ) (r : ℝ), 0 < r ∧ ContDiff ℝ (WithTop.some (⊤ : ℕ∞)) g ∧
      HasCompactSupport g ∧
      (∀ w ∈ Metric.closedBall z r,
        Function.Injective (fun j => spectralChartEigenvalue j w) ∧
          g =ᶠ[𝓝 w] spectralChartEigenvalue i) := by
  obtain ⟨g,S,hg,hgc,hSo,hSz,hSs,hSg⟩ := spectralChartEigenvalue_exists_local_test z hs i
  obtain ⟨r,hr,hrs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hSo.mem_nhds hSz)
  exact ⟨g,r,hr,hg,hgc,fun w hw => ⟨hSs w (hrs hw),hSg w (hrs hw)⟩⟩

/-- At the literal finite closed-ball chart exit, the actual ordered Gram
spectrum obeys the exact source drift and its genuine canonical stochastic
integral. Chart confinement is proved, rather than supplied as a premise.
The stopping-time property is `spectralChartGramExit_isStoppingTime` for
an all-sample continuous version of the underlying matrix process. -/
theorem glMatrix_leftGram_actualSpectralIto_closedChartExit
    {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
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
    (g : (MatrixDriver n → ℝ) → ℝ) (hg : ContDiff ℝ 2 g) (i : Fin n)
    (z : MatrixDriver n → ℝ) (r : ℝ)
    (hchart : ∀ w ∈ Metric.closedBall z r,
      Function.Injective (fun j => spectralChartEigenvalue j w) ∧
        g =ᶠ[𝓝 w] spectralChartEigenvalue i)
    (hzero : ∀ᵐ ω ∂P, ‖glGramCoordinates M 0 ω-z‖ ≤ r) (T : Time) :
    ∀ᵐ ω ∂P,
      (glMatrix_sortedGram (M (spectralChartGramExit M z r T ω) ω)).1 i -
        (glMatrix_sortedGram (M 0 ω)).1 i =
      (∑ c, ∑ q, glGramPartialIto B hB F hBa hind M hMa hMc g hg c q
          (spectralChartGramExit M z r T ω) ω) +
        timeIntegral (fun t => (2*θ + 2*(n : ℝ))*(glMatrix_sortedGram (M t ω)).1 i +
          4*finiteInteraction 0 (glMatrix_sortedGram (M t ω)).1 i) (spectralChartGramExit M z r T ω) := by
  filter_upwards [glMatrix_leftGram_actualSpectralIto_randomTime B hB F hBa hind hcross hjoint
    M hMa hMc θ hMI g hg i (spectralChartGramExit M z r T),hMc,hzero] with ω hω hM h0
  apply hω
  intro t ht
  have hc := hchart _ (spectralChartGramExit_prefix M z r T ω hM h0 t ht)
  refine ⟨?_,hc.2⟩
  change Function.Injective (OV.MatrixModel.eigenvalues
    ⟨glLeftGram (M t ω),glLeftGram_isHermitian (M t ω)⟩).x
  simpa only [glGramCoordinates, spectralChartEigenvalue_coordinates _ (glLeftGram_isHermitian _)] using hc.1

end GLNSpde
