module

public import GLNSpde.Finite.MatrixGLQuarterBrownian
public import GLNSpde.Finite.MatrixGLSpectralChartLogPrefixSDE

/-! The actual stopped spectral drivers after the source quarter-time and
index reversal. Their full-filtration Brownian properties are derived. -/

@[expose] public section
open Filter Set MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators NNReal ENNReal Topology
namespace GLNSpde
open Draft
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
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


/-- The actual source-normalized Brownian row, in increasing particle order. -/
noncomputable def spectralChartEdgeBrownianVector : Process Ω (Fin n → ℝ) :=
  fun t ω i => 2*spectralChartStratumBrownianVector B hB F hBa hind M hMa hMc m T g hg ε hε (t/4) ω i.rev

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
/-- Joint vector increments of the original normalized spectral rotation are
independent of the complete original matrix filtration past. -/
theorem spectralChartStratumBrownianVector_vector_increment_indep {s t : Time} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω i =>
      spectralChartStratumBrownianVector B hB F hBa hind M hMa hMc m T g hg ε hε t ω i-
      spectralChartStratumBrownianVector B hB F hBa hind M hMa hMc m T g hg ε hε s ω i) inferInstance) (F s) P := by
  exact (SpectralChartRotation.vector_increment_law_and_indep B hB F hBa hind
    (spectralChartStratumStoppedNoise M m T g ε)
    (spectralChartStratumStoppedNoise_adapted F M hMa hMc m T g hg ε hε)
    (fun i a => Filter.Eventually.of_forall fun ω =>
      spectralChartStratumStoppedNoise_continuous M m T g hg ε hε i a ω (hMc ω))
    hcross hjoint (hzero.mono fun ω h0 t i j =>
      spectralChartStratumStoppedNoise_rowGram M m T g ε hε hchart ω (hMc ω) h0 t i j) hst).2

/-- Coordinate adaptedness in the actual quarter-time matrix filtration. -/
theorem spectralChartEdgeBrownianVector_adapted (i : Fin n) :
    StronglyAdapted (matrixQuarterFiltration F)
      (fun t ω => spectralChartEdgeBrownianVector B hB F hBa hind M hMa hMc m T g hg ε hε t ω i) := by
  intro t
  exact ((continuous_apply i.rev).comp_stronglyMeasurable
    ((spectralChartStratumBrownianVector_spec B hB F hBa hind M hMa hMc m T g hg ε hε).1 (t/4))).const_mul 2

include hcross hjoint hchart hzero in
/-- Each actual edge-normalized driver is a genuine standard Brownian motion. -/
theorem spectralChartEdgeBrownianVector_brownian (i : Fin n) :
    IsBrownianReal (fun t ω => spectralChartEdgeBrownianVector B hB F hBa hind M hMa hMc m T g hg ε hε t ω i) P :=
  matrix_quarter_brownian
    ((spectralChartStratumBrownianVector_family B hB F hBa hind M hMa hMc m T g hg ε hε
      hcross hjoint hchart hzero).2.1 i.rev)

include hcross hjoint hchart hzero in
/-- Whole-path coordinate independence survives both reversal and exact time scaling. -/
theorem spectralChartEdgeBrownianVector_independent :
    iIndepFun (fun i ω t => spectralChartEdgeBrownianVector B hB F hBa hind M hMa hMc m T g hg ε hε t ω i) P := by
  apply matrix_quarter_independent
  exact iIndepFun.precomp Fin.revPerm.injective
    ((spectralChartStratumBrownianVector_family B hB F hBa hind M hMa hMc m T g hg ε hε
      hcross hjoint hchart hzero).2.2)

include hcross hjoint hchart hzero in
/-- The entire edge-normalized vector increment is independent of the full
original matrix filtration at the corresponding quarter time. -/
theorem spectralChartEdgeBrownianVector_vector_increment_indep {s t : Time} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω i =>
      spectralChartEdgeBrownianVector B hB F hBa hind M hMa hMc m T g hg ε hε t ω i-
      spectralChartEdgeBrownianVector B hB F hBa hind M hMa hMc m T g hg ε hε s ω i) inferInstance)
      (matrixQuarterFiltration F s) P := by
  unfold spectralChartEdgeBrownianVector
  let G := spectralChartStratumBrownianVector B hB F hBa hind M hMa hMc m T g hg ε hε
  have hrev (u v : Time) (huv : u ≤ v) :
      Indep (MeasurableSpace.comap (fun (ω : Ω) (i : Fin n) => G v ω i.rev-G u ω i.rev) inferInstance) (F u) P := by
    have hh : Indep (MeasurableSpace.comap (fun (ω : Ω) (i : Fin n) => G v ω i-G u ω i) inferInstance) (F u) P :=
      spectralChartStratumBrownianVector_vector_increment_indep B hB F hBa hind M hMa hMc m T g hg ε hε
        hcross hjoint hchart hzero huv
    apply indep_of_indep_of_le_left hh
    exact MeasurableSpace.comap_le_comap_of_eq_comp
      (fun z : Fin n → ℝ => fun i => z i.rev)
      (Measurable.of_eval fun i => measurable_pi_apply i.rev) rfl
  change Indep (MeasurableSpace.comap (fun (ω : Ω) (i : Fin n) =>
    2*G (t/4) ω i.rev-2*G (s/4) ω i.rev) inferInstance) (matrixQuarterFiltration F s) P
  exact matrix_quarter_vector_increment_indep (ι := Fin n) (P := P) F (fun i u ω => G u ω i.rev) hrev hst

end Source
end GLNSpde
