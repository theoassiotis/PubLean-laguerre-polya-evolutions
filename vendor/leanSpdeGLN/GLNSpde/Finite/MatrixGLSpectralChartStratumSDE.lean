module

public import GLNSpde.Finite.MatrixGLSpectralChartStratumSubstitution

/-! The actual finite ordered Gram eigenvalues solve the source unscaled
particle SDE up to a concrete positive simple-chart exit, driven by the
constructed independent Brownian family. The remaining global extension
and noncollision steps are not hidden in this local theorem. -/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators NNReal ENNReal Topology
open LaguerreGeneral.Internal
open MatrixBougerol.ContinuousLocalItoLocality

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
    (hMc : ∀ ω, Continuous (fun t => M t ω))
    (m : ℕ) (T : Time)
    (g : Fin n → (MatrixDriver n → ℝ) → ℝ) (hg : ∀ i, ContDiff ℝ 2 (g i))
    (ε : Fin n → ℝ) (hε : ∀ i, 0 < ε i)
    (hcross : ∀ a b, a ≠ b → ∀ s t, s ≤ t →
      IndepFun (fun ω => B a t ω-B a s ω) (fun ω => B b t ω-B b s ω) P)
    (hjoint : ∀ a b, a ≠ b → ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => (B a t ω-B a s ω,B b t ω-B b s ω)) inferInstance) (F s) P)
    (hchart : ∀ w ∈ spectralChartCompactStratum n m,
      Function.Injective (fun j => spectralChartEigenvalue j w) ∧
        ∀ i, ε i ≤ spectralChartEigenvalue i w ∧ g i =ᶠ[𝓝 w] spectralChartEigenvalue i)
    (hzero : ∀ᵐ ω ∂P, glGramCoordinates M 0 ω ∈ spectralChartCompactStratum n m)

/-- Prefix locality identifies the genuine Gram spectral stochastic term
with the actual canonical integral against the constructed normalized
Brownian coordinate. One probability-one event works for all prefix times. -/
theorem glGramPartialIto_sum_eq_StratumBrownianIntegral_onPrefix (i : Fin n) :
    ∀ᵐ ω ∂P, ∀ S, S ≤ spectralChartStratumExit M m T ω →
      (∑ c, ∑ q, glGramPartialIto B hB F hBa hind M hMa (Filter.Eventually.of_forall hMc)
        (g i) (hg i) c q S ω) =
      spectralChartStratumBrownianIntegral B hB F hBa hind M hMa hMc m T g hg ε hε
        hcross hjoint hchart hzero i S ω := by
  let hMcAE : ∀ᵐ ω ∂P, Continuous (fun t => M t ω) := Filter.Eventually.of_forall hMc
  have hlocal (a : MatrixDriver n) := continuousLocalIto_prefix_locality (hB a) F (hBa a) (hind a)
    (glGramNoiseCoefficient M (g i) a)
    (fun t ω => spectralChartStratumStoppedAmplitude M m T i t ω * spectralChartStratumStoppedNoise M m T g ε i a t ω)
    (glGramNoiseCoefficient_adapted F M hMa (g i) (hg i) a)
    (fun t => (spectralChartStratumStoppedAmplitude_adapted F M hMa hMc m T i t).mul
      (spectralChartStratumStoppedNoise_adapted F M hMa hMc m T g hg ε hε i a t))
    (glGramNoiseCoefficient_continuous M hMcAE (g i) (hg i) a)
    (Filter.Eventually.of_forall fun ω =>
      (spectralChartStratumStoppedAmplitude_continuous M m T i ω (hMc ω)).mul
        (spectralChartStratumStoppedNoise_continuous M m T g hg ε hε i a ω (hMc ω)))
  filter_upwards [glGramNoiseIntegral_sum_eq_partials B hB F hBa hind M hMa hMcAE (g i) (hg i),
    spectralChartStratumBrownianIntegral_substitution B hB F hBa hind M hMa hMc m T g hg ε hε
      hcross hjoint hchart hzero i,ae_all_iff.mpr hlocal,hzero] with ω hsum hsub hloc h0
  intro S hS
  rw [hsum S,hsub S]
  apply Finset.sum_congr rfl
  intro a _
  exact hloc a (spectralChartStratumExit M m T ω)
    (fun t ht => glGramNoiseCoefficient_eq_stratumProduct_onPrefix M m T g ε hε hchart
      ω (hMc ω) h0 t ht i a) S hS

/-- Source unscaled finite singular-value SDE at the literal finite chart
exit. The stochastic term is a genuine canonical integral with amplitude
`2*x_i` against a constructed independent Brownian driver. Its Brownian law
is `spectralChartBrownianVector_family`; its same-filtration increment
independence is `spectralChartBrownianVector_increment_indep`. -/
theorem glMatrix_leftGram_actualSpectralSDE_stratumExit
    (θ : ℝ)
    (hMI : ∀ i j S, TendstoInMeasure P (fun m => rawGLMatrixItoSum M B i j S m) atTop
      (fun ω => M S ω i j - M 0 ω i j - timeIntegral (fun t => (θ : ℂ) * M t ω i j) S)) (i : Fin n) :
    ∀ᵐ ω ∂P,
      (glMatrix_sortedGram (M (spectralChartStratumExit M m T ω) ω)).1 i -
        (glMatrix_sortedGram (M 0 ω)).1 i =
      spectralChartStratumBrownianIntegral B hB F hBa hind M hMa hMc m T g hg ε hε
        hcross hjoint hchart hzero i (spectralChartStratumExit M m T ω) ω +
      timeIntegral (fun t => (2*θ+2*(n:ℝ))*(glMatrix_sortedGram (M t ω)).1 i +
        4*finiteInteraction 0 (glMatrix_sortedGram (M t ω)).1 i) (spectralChartStratumExit M m T ω) := by
  have hIto := glMatrix_leftGram_actualSpectralIto_stratumExit B hB F hBa hind hcross hjoint
    M hMa (Filter.Eventually.of_forall hMc) θ hMI m T (g i) (hg i) i
    (fun w hw => ((hchart w hw).2 i).2) hzero
  filter_upwards [hIto,glGramPartialIto_sum_eq_StratumBrownianIntegral_onPrefix B hB F hBa hind
    M hMa hMc m T g hg ε hε hcross hjoint hchart hzero i] with ω hω hnoise
  rw [hnoise (spectralChartStratumExit M m T ω) le_rfl] at hω
  exact hω

end Source

end GLNSpde
