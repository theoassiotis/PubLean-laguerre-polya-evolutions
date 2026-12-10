module

public import GLNSpde.Finite.MatrixGLSpectralChartRotation
public import GLNSpde.Finite.MatrixGLSpectralChartStratumNoise

/-! Actual Brownian drivers for the finite simple spectral chart. The
integrands are the literal normalized eigenvalue gradients, frozen at the
concrete chart exit; joint Brownian law is a conclusion. -/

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
    (hMc : ∀ ω, Continuous (fun t => M t ω))
    (m : ℕ) (T : Time)
    (g : Fin n → (MatrixDriver n → ℝ) → ℝ) (hg : ∀ i, ContDiff ℝ 2 (g i))
    (ε : Fin n → ℝ) (hε : ∀ i, 0 < ε i)

/-- The actual vector of normalized spectral stochastic integrals, using
only the original matrix drivers and the concrete stopped chart rows. -/
noncomputable def spectralChartStratumBrownianVector : Process Ω (Fin n → ℝ) :=
  SpectralChartRotation.vector B hB F hBa hind (spectralChartStratumStoppedNoise M m T g ε)
    (spectralChartStratumStoppedNoise_adapted F M hMa hMc m T g hg ε hε)
    (fun i a => Filter.Eventually.of_forall fun ω =>
      spectralChartStratumStoppedNoise_continuous M m T g hg ε hε i a ω (hMc ω))

/-- Adaptation, continuity and the zero initial value follow from the
constructed canonical integrals before using their Brownian law. -/
theorem spectralChartStratumBrownianVector_spec :
    StronglyAdapted F (spectralChartStratumBrownianVector B hB F hBa hind M hMa hMc m T g hg ε hε) ∧
    (∀ᵐ ω ∂P, Continuous (fun t => spectralChartStratumBrownianVector B hB F hBa hind M hMa hMc m T g hg ε hε t ω)) ∧
      spectralChartStratumBrownianVector B hB F hBa hind M hMa hMc m T g hg ε hε 0 =ᵐ[P] 0 :=
  SpectralChartRotation.vector_spec B hB F hBa hind (spectralChartStratumStoppedNoise M m T g ε)
    (spectralChartStratumStoppedNoise_adapted F M hMa hMc m T g hg ε hε)
    (fun i a => Filter.Eventually.of_forall fun ω =>
      spectralChartStratumStoppedNoise_continuous M m T g hg ε hε i a ω (hMc ω))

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
/-- The literal actual spectral stochastic integrals form a jointly
Gaussian independent Brownian family. Both coordinate Brownian laws and
whole-path coordinate independence are derived, not postulated. -/
theorem spectralChartStratumBrownianVector_family :
    IsGaussianProcess (fun p : Σ _ : Fin n, Time => fun ω =>
      spectralChartStratumBrownianVector B hB F hBa hind M hMa hMc m T g hg ε hε p.2 ω p.1) P ∧
    (∀ i, IsBrownianReal (fun t ω => spectralChartStratumBrownianVector B hB F hBa hind M hMa hMc m T g hg ε hε t ω i) P) ∧
    iIndepFun (fun i ω t => spectralChartStratumBrownianVector B hB F hBa hind M hMa hMc m T g hg ε hε t ω i) P := by
  apply SpectralChartRotation.brownian_family B hB F hBa hind
    (spectralChartStratumStoppedNoise M m T g ε)
    (spectralChartStratumStoppedNoise_adapted F M hMa hMc m T g hg ε hε)
    (fun i a => Filter.Eventually.of_forall fun ω =>
      spectralChartStratumStoppedNoise_continuous M m T g hg ε hε i a ω (hMc ω)) hcross hjoint
  exact hzero.mono fun ω h0 t i j =>
    spectralChartStratumStoppedNoise_rowGram M m T g ε hε hchart ω (hMc ω) h0 t i j

include hcross hjoint hchart hzero in
/-- Each actual rotated coordinate increment is independent of the whole
original matrix filtration past, as needed for the same-filtration Itô
substitution theorem. -/
theorem spectralChartStratumBrownianVector_increment_indep (i : Fin n) {s t : Time} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω =>
      spectralChartStratumBrownianVector B hB F hBa hind M hMa hMc m T g hg ε hε t ω i -
      spectralChartStratumBrownianVector B hB F hBa hind M hMa hMc m T g hg ε hε s ω i) inferInstance) (F s) P := by
  apply SpectralChartRotation.coordinate_increment_indep B hB F hBa hind
    (spectralChartStratumStoppedNoise M m T g ε)
    (spectralChartStratumStoppedNoise_adapted F M hMa hMc m T g hg ε hε)
    (fun i a => Filter.Eventually.of_forall fun ω =>
      spectralChartStratumStoppedNoise_continuous M m T g hg ε hε i a ω (hMc ω)) hcross hjoint _ i hst
  exact hzero.mono fun ω h0 t i j =>
    spectralChartStratumStoppedNoise_rowGram M m T g ε hε hchart ω (hMc ω) h0 t i j

/-- The actual Brownian candidate has the literal canonical original-driver
integral residual, before any stochastic substitution. -/
theorem spectralChartStratumBrownianVector_residual (i : Fin n) (S : Time) :
    (fun ω => spectralChartStratumBrownianVector B hB F hBa hind M hMa hMc m T g hg ε hε S ω i -
      spectralChartStratumBrownianVector B hB F hBa hind M hMa hMc m T g hg ε hε 0 ω i) =ᵐ[P]
    fun ω => ∑ a, continuousLocalIto (hB a) F (hBa a) (hind a)
      (spectralChartStratumStoppedNoise M m T g ε i a)
      (spectralChartStratumStoppedNoise_adapted F M hMa hMc m T g hg ε hε i a)
      (Filter.Eventually.of_forall fun ω => spectralChartStratumStoppedNoise_continuous M m T g hg ε hε i a ω (hMc ω)) S ω := by
  filter_upwards [(spectralChartStratumBrownianVector_spec B hB F hBa hind M hMa hMc m T g hg ε hε).2.2] with ω hz
  have hi := congrFun hz i
  change spectralChartStratumBrownianVector B hB F hBa hind M hMa hMc m T g hg ε hε S ω i -
      spectralChartStratumBrownianVector B hB F hBa hind M hMa hMc m T g hg ε hε 0 ω i =
    spectralChartStratumBrownianVector B hB F hBa hind M hMa hMc m T g hg ε hε S ω i
  simp only [hi,Pi.zero_apply,sub_zero]

end Source

end GLNSpde
