module

public import GLNSpde.Finite.MatrixGLSpectralChartLogPrefix

/-! A single actual additive Brownian log equation throughout a fixed
compact stratum prefix, ready for deterministic same-driver uniqueness. -/

@[expose] public section
open Filter Set MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators NNReal ENNReal Topology
open LaguerreGeneral.Internal
set_option backward.isDefEq.respectTransparency false
namespace GLNSpde
open Draft
section Source
variable {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : MatrixDriver n → Time → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (F : Filtration Time mΩ) (hBa : ∀ a, StronglyAdapted F (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω-B a s ω) inferInstance) (F s) P)
    (M : Process Ω (ComplexMatrix n)) (hMa : StronglyAdapted F M)
    (hMc : ∀ ω, Continuous (fun t => M t ω)) (m : ℕ) (T : Time)
    (g : Fin n → (MatrixDriver n → ℝ) → ℝ) (hg : ∀ i, ContDiff ℝ 2 (g i))
    (ε : Fin n → ℝ) (hε : ∀ i, 0 < ε i)
    (hchart : ∀ w ∈ spectralChartCompactStratum n m,
      Function.Injective (fun j => spectralChartEigenvalue j w) ∧
        ∀ i, ε i ≤ spectralChartEigenvalue i w ∧ g i =ᶠ[𝓝 w] spectralChartEigenvalue i)
    (hzero : ∀ᵐ ω ∂P, glGramCoordinates M 0 ω ∈ spectralChartCompactStratum n m)
    (i : Fin n) (l : (MatrixDriver n → ℝ) → ℝ) (hl : ContDiff ℝ 2 l)
    (hlchart : ∀ w ∈ spectralChartCompactStratum n m,
      l =ᶠ[𝓝 w] (fun z => Real.log (spectralChartEigenvalue i z)))

variable (hcross : ∀ a b, a ≠ b → ∀ s t, s ≤ t →
      IndepFun (fun ω => B a t ω-B a s ω) (fun ω => B b t ω-B b s ω) P)
    (hjoint : ∀ a b, a ≠ b → ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => (B a t ω-B a s ω,B b t ω-B b s ω)) inferInstance) (F s) P)

include l hl hchart hzero hlchart hcross hjoint in
/-- The exact actual unscaled log spectral equation at the literal compact
exit, with constructed additive Brownian driving. After the paper's edge
time/exponential normalization the drift is `glLogParticleDrift θ`. -/
theorem glMatrix_leftGram_actualLogSpectralSDE_onStratumPrefix (θ : ℝ)
    (hMI : ∀ j k S, TendstoInMeasure P (fun q => rawGLMatrixItoSum M B j k S q) atTop
      (fun ω => M S ω j k-M 0 ω j k-timeIntegral (fun t => (θ:ℂ)*M t ω j k) S)) :
    ∀ᵐ ω ∂P, ∀ S : Time, S ≤ spectralChartStratumExit M m T ω →
      Real.log ((glMatrix_sortedGram (M (S) ω)).1 i) -
        Real.log ((glMatrix_sortedGram (M 0 ω)).1 i) =
      2*spectralChartStratumBrownianVector B hB F hBa hind M hMa hMc m T g hg ε hε
        (S) ω i +
      timeIntegral (fun t => 4*glLogParticleDrift θ
        (fun j => Real.log ((glMatrix_sortedGram (M t ω)).1 j)) i+2*(n:ℝ))
        (S) := by
  have hIto := glMatrix_leftGram_actualLogSpectralIto_onStratumPrefix B hB F hBa hind hcross hjoint
    M hMa (Filter.Eventually.of_forall hMc) θ hMI m T l hl i hlchart hzero
  filter_upwards [hIto,glGramLogPartialIto_sum_eq_twice_Brownian_onPrefix B hB F hBa hind
    M hMa hMc m T g hg ε hε hchart hzero i l hl hlchart] with ω hω hnoise
  intro S hS
  have hh := hω S hS
  rw [hnoise S hS] at hh
  exact hh

end Source
end GLNSpde
