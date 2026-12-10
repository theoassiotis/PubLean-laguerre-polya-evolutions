module

public import MatrixBougerol.MultiplicativeDriverIndependence

/-! A genuine natural-filtration version of any supplied actual forward
multiplicative solution. This conditional SDE helper will identify restart
solutions with a producer driven only by the future Brownian increments. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal
open MatrixBougerol.MultiplicativeCoordinates MatrixBougerol.MultiplicativeInverseCoordinates
open MatrixBougerol.NaturalMultiplicativeProcess MatrixBougerol.FiniteBrownianFiltration
open MatrixBougerol.JointSourceMatrices MatrixBougerol.MatrixItoProduct
open MatrixBougerol.NaturalFiltrationItoTransfer

namespace MatrixBougerol.MultiplicativeRestartNatural

variable {Ω n : Type*} [Fintype n] [DecidableEq n] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]

theorem forward_natural_increment_indep_past
    (W : (n × n × Bool) → ℝ≥0 → Ω → ℝ) (hW : ∀ a, IsBrownianReal (W a) P)
    (mW : ∀ a t, Measurable (W a t)) (hpath : iIndepFun (fun a ω t => W a t ω) P)
    (a : n × n × Bool) (s t : ℝ≥0) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω => W a t ω-W a s ω) inferInstance)
      (naturalFiltration mW s) P :=
  coordinate_increment_indep_past (fun a => (hW a).toIsPreBrownianReal) mW hpath a hst

/-- Construct the actual native forward solution in the given Brownian
matrix's natural filtration. The inverse is constructed by the upstream
producer, not assumed; no state or moment premises occur. -/
theorem exists_natural_forward_matrix
    (W : (n × n × Bool) → ℝ≥0 → Ω → ℝ) (hW : ∀ a, IsBrownianReal (W a) P)
    (mW : ∀ a t, Measurable (W a t))
    (hpath : iIndepFun (fun a ω t => W a t ω) P) (ν : ℝ) :
    let ℱ := naturalFiltration mW
    let hWa := stronglyAdapted_coordinate mW
    let hind := forward_natural_increment_indep_past W hW mW hpath
    ∃ N : ℝ≥0 → Ω → Matrix n n ℂ,
    ∃ hNa : StronglyAdapted ℱ N,
    ∃ hNc : ∀ᵐ ω ∂P, Continuous (fun t => N t ω),
      (N 0 =ᵐ[P] fun _ => 1) ∧
      (∀ r i j T, (fun ω => matrixEntryCoordinate N r i j T ω -
        matrixEntryCoordinate N r i j 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
          matrixEntryCoordinate (fun t ω => ν • N t ω) r i j u.toNNReal ω) =ᵐ[P]
        matrixIntegralValue W hW ℱ hWa hind forwardDiffusion continuous_forwardDiffusion N hNa hNc r i j T) := by
  dsimp only
  let ℱ := naturalFiltration mW
  let hWa := stronglyAdapted_coordinate mW
  let hind := forward_natural_increment_indep_past W hW mW hpath
  obtain ⟨Z, hZa, hZc, hZ0, hZI, _⟩ := exists_natural_multiplicative_solution W hW mW hpath ν
  let ZM := fun t ω => Z t ω true
  have hZMa : StronglyAdapted ℱ ZM := fun t => (continuous_apply true).comp_stronglyMeasurable (hZa t)
  have hZMc : ∀ᵐ ω ∂P, Continuous (fun t => ZM t ω) := hZc.mono fun _ h => (continuous_apply true).comp h
  let N := fun t ω => matrixOfCoordinates (ZM t ω)
  have hNa : StronglyAdapted ℱ N := fun t => continuous_matrixOfCoordinates.comp_stronglyMeasurable (hZMa t)
  have hNc : ∀ᵐ ω ∂P, Continuous (fun t => N t ω) := hZMc.mono fun _ h => continuous_matrixOfCoordinates.comp h
  refine ⟨N, hNa, hNc, hZ0.mono (fun _ h => h true), ?_⟩
  apply JointSourceMatrices.matrix_residual_of_coordinates W hW ℱ hWa hind forwardDiffusion
    continuous_forwardDiffusion diffusionCoordinates
    (fun a c => (lipschitzWith_diffusionCoordinate a c).continuous)
    matrixOfCoordinates_diffusion ν ZM hZMa hZMc
  intro c T
  simpa only [jointDriftCoordinates, jointDiffusionCoordinates, ite_true] using hZI true c T

/-- A supplied actual common-filtration forward solution has a constructed
driver-natural version, identified by unrestricted source uniqueness. This
does not infer smaller-filtration adaptation of the raw supplied process. -/
theorem exists_natural_forward_version
    (W : (n × n × Bool) → ℝ≥0 → Ω → ℝ) (hW : ∀ a, IsBrownianReal (W a) P)
    (mW : ∀ a t, Measurable (W a t)) (hpath : iIndepFun (fun a ω t => W a t ω) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hWa : ∀ a, StronglyAdapted ℱ (W a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => W a t ω-W a s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ a b, a ≠ b → ∀ s t, s ≤ t →
      IndepFun (fun ω => W a t ω-W a s ω) (fun ω => W b t ω-W b s ω) P)
    (hjoint : ∀ a b, a ≠ b → ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => (W a t ω-W a s ω, W b t ω-W b s ω)) inferInstance) (ℱ s) P)
    (ν : ℝ) (M : ℝ≥0 → Ω → Matrix n n ℂ) (hMa : StronglyAdapted ℱ M)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (hM0 : M 0 =ᵐ[P] fun _ => 1)
    (hMI : ∀ r i j T, (fun ω => matrixEntryCoordinate M r i j T ω -
      matrixEntryCoordinate M r i j 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
        matrixEntryCoordinate (fun t ω => ν • M t ω) r i j u.toNNReal ω) =ᵐ[P]
      matrixIntegralValue W hW ℱ hWa hind forwardDiffusion continuous_forwardDiffusion M hMa hMc r i j T) :
    ∃ N : ℝ≥0 → Ω → Matrix n n ℂ,
    ∃ hNa : StronglyAdapted (naturalFiltration mW) N,
    ∃ hNc : ∀ᵐ ω ∂P, Continuous (fun t => N t ω),
      (N 0 =ᵐ[P] fun _ => 1) ∧
      (∀ r i j T, (fun ω => matrixEntryCoordinate N r i j T ω -
        matrixEntryCoordinate N r i j 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
          matrixEntryCoordinate (fun t ω => ν • N t ω) r i j u.toNNReal ω) =ᵐ[P]
        matrixIntegralValue W hW (naturalFiltration mW) (stronglyAdapted_coordinate mW)
          (forward_natural_increment_indep_past W hW mW hpath) forwardDiffusion continuous_forwardDiffusion N hNa hNc r i j T) ∧
      (∀ᵐ ω ∂P, ∀ t, N t ω=M t ω) := by
  obtain ⟨N, hNa, hNc, hN0, hNI⟩ := exists_natural_forward_matrix W hW mW hpath ν
  have hNaA : StronglyAdapted ℱ N := stronglyAdapted_transfer mW ℱ hWa N hNa
  have hTrans := MultiplicativeDriverIndependence.forward_integral_transfer W hW mW ℱ hWa hind N hNa hNc
  have hNIA r i j T : (fun ω => matrixEntryCoordinate N r i j T ω -
      matrixEntryCoordinate N r i j 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
        matrixEntryCoordinate (fun t ω => ν • N t ω) r i j u.toNNReal ω) =ᵐ[P]
      matrixIntegralValue W hW ℱ hWa hind forwardDiffusion continuous_forwardDiffusion N hNaA hNc r i j T :=
    (hNI r i j T).trans (hTrans.mono fun _ h => h T r i j)
  have he := MatrixMultiplicativeUniqueness.matrix_multiplicative_pathwise_unique W hW ℱ hWa hind
    hcross hjoint ν N M hNaA hMa hNc hMc hN0 hM0 hNIA hMI
  exact ⟨N, hNa, hNc, hN0, hNI, he⟩

end MatrixBougerol.MultiplicativeRestartNatural
