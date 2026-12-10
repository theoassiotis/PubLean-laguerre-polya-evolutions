module

public import GLNSpde.Finite.MatrixGLSpectralChartLogIto
public import MatrixBougerol.MultiplicativeAdjointDynamics

/-! The actual stopped log spectrum has common additive Brownian driving.
This is the exact local comparison interface for the strict canonical log
path and the checked deterministic prefix-uniqueness theorem. -/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators NNReal ENNReal Topology
open LaguerreGeneral.Internal
open MatrixBougerol.ContinuousLocalItoLocality MatrixBougerol.MultiplicativeAdjointDynamics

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

include hchart hzero hlchart in
/-- The actual log spectral stochastic term equals twice the constructed
normalized Brownian coordinate throughout the full compact live prefix. -/
theorem glGramLogPartialIto_sum_eq_twice_Brownian_onPrefix :
    ∀ᵐ ω ∂P, ∀ S, S ≤ spectralChartStratumExit M m T ω →
      (∑ c, ∑ q, glGramPartialIto B hB F hBa hind M hMa (Filter.Eventually.of_forall hMc)
        l hl c q S ω) =
      2*spectralChartStratumBrownianVector B hB F hBa hind M hMa hMc m T g hg ε hε S ω i := by
  let hMcAE : ∀ᵐ ω ∂P, Continuous (fun t => M t ω) := Filter.Eventually.of_forall hMc
  let K := spectralChartStratumStoppedNoise M m T g ε i
  let hKa := spectralChartStratumStoppedNoise_adapted F M hMa hMc m T g hg ε hε i
  let hKc (a : MatrixDriver n) : ∀ᵐ ω ∂P, Continuous (fun t => K a t ω) :=
    Filter.Eventually.of_forall fun ω => spectralChartStratumStoppedNoise_continuous M m T g hg ε hε i a ω (hMc ω)
  have hlocal (a : MatrixDriver n) := continuousLocalIto_prefix_locality (hB a) F (hBa a) (hind a)
    (glGramNoiseCoefficient M l a) (fun t ω => 2*K a t ω)
    (glGramNoiseCoefficient_adapted F M hMa l hl a) (fun t => (hKa a t).const_mul 2)
    (glGramNoiseCoefficient_continuous M hMcAE l hl a)
    ((hKc a).mono fun _ h => continuous_const.mul h)
  have hconst (a : MatrixDriver n) := continuousLocalIto_const_mul (hB a) F (hBa a) (hind a) 2
    (K a) (hKa a) (hKc a)
  filter_upwards [glGramNoiseIntegral_sum_eq_partials B hB F hBa hind M hMa hMcAE l hl,
    ae_all_iff.mpr hlocal,ae_all_iff.mpr hconst,hzero] with ω hsum hloc hmul h0
  intro S hS
  rw [hsum S]
  change (∑ a, glGramNoiseIntegral B hB F hBa hind M hMa hMcAE l hl a S ω) =
    2*(∑ a, continuousLocalIto (hB a) F (hBa a) (hind a) (K a) (hKa a) (hKc a) S ω)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply (hloc a (spectralChartStratumExit M m T ω) ?_ S hS).trans (hmul a S)
  intro t ht
  have hs := spectralChartStratumExit_prefix_simple_positive M m T ω (hMc ω) h0 t ht
  have hlog := hlchart _ (spectralChartStratumExit_prefix M m T ω (hMc ω) h0 t ht)
  change glGramNoiseCoefficient M l a t ω = 2*spectralChartStratumStoppedNoise M m T g ε i a t ω
  rw [glGramNoiseCoefficient_logCutoff M t ω hs.1 hs.2 i a l hlog,
    spectralChartStratumStoppedNoise_eq_onPrefix M m T g ε hchart ω (hMc ω) h0 t ht i a]

variable (hcross : ∀ a b, a ≠ b → ∀ s t, s ≤ t →
      IndepFun (fun ω => B a t ω-B a s ω) (fun ω => B b t ω-B b s ω) P)
    (hjoint : ∀ a b, a ≠ b → ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => (B a t ω-B a s ω,B b t ω-B b s ω)) inferInstance) (F s) P)

include l hl hchart hzero hlchart hcross hjoint in
/-- The exact actual unscaled log spectral equation at the literal compact
exit, with constructed additive Brownian driving. After the paper's edge
time/exponential normalization the drift is `glLogParticleDrift θ`. -/
theorem glMatrix_leftGram_actualLogSpectralSDE_stratumExit (θ : ℝ)
    (hMI : ∀ j k S, TendstoInMeasure P (fun q => rawGLMatrixItoSum M B j k S q) atTop
      (fun ω => M S ω j k-M 0 ω j k-timeIntegral (fun t => (θ:ℂ)*M t ω j k) S)) :
    ∀ᵐ ω ∂P,
      Real.log ((glMatrix_sortedGram (M (spectralChartStratumExit M m T ω) ω)).1 i) -
        Real.log ((glMatrix_sortedGram (M 0 ω)).1 i) =
      2*spectralChartStratumBrownianVector B hB F hBa hind M hMa hMc m T g hg ε hε
        (spectralChartStratumExit M m T ω) ω i +
      timeIntegral (fun t => 4*glLogParticleDrift θ
        (fun j => Real.log ((glMatrix_sortedGram (M t ω)).1 j)) i+2*(n:ℝ))
        (spectralChartStratumExit M m T ω) := by
  have hIto := glMatrix_leftGram_actualLogSpectralIto_stratumExit B hB F hBa hind hcross hjoint
    M hMa (Filter.Eventually.of_forall hMc) θ hMI m T l hl i hlchart hzero
  filter_upwards [hIto,glGramLogPartialIto_sum_eq_twice_Brownian_onPrefix B hB F hBa hind
    M hMa hMc m T g hg ε hε hchart hzero i l hl hlchart] with ω hω hnoise
  rw [hnoise (spectralChartStratumExit M m T ω) le_rfl] at hω
  exact hω

end Source

end GLNSpde
