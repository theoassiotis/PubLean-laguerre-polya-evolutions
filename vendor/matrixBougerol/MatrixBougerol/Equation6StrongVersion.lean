module

public import MatrixBougerol.Equation6L2Uniqueness
public import MatrixBougerol.NaturalFiltrationItoTransfer

/-!
# A genuine Gamma-natural strong version of an ambient L² solution

The new natural-adapted process is constructed by the checked global Picard
producer. Actual canonical integral transfer permits comparison in the
original ambient filtration. No natural adaptation is inferred from an
almost-sure equality of processes.
-/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open LaguerreGeneral.Internal
open MatrixBougerol.Equation6L2Construction MatrixBougerol.Equation6L2Uniqueness
open MatrixBougerol.FiniteBrownianFiltration MatrixBougerol.NaturalFiltrationItoTransfer
open MatrixBougerol.MatrixItoProduct MatrixBougerol.MatrixRotationSubstitution
open MatrixBougerol.VariationIto

namespace MatrixBougerol.Equation6StrongVersion

variable {n Ω : Type*} [Fintype n] [DecidableEq n]

/-- The same actual equation-(6) canonical noise sum in the driver-natural and
original ambient filtrations. No state moments or amplitude bound is needed. -/
theorem equation6ItoSum_transfer {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : (n × n × Bool) → ℝ≥0 → Ω → ℝ} (hB : ∀ a, IsBrownianReal (B a) P)
    (mB : ∀ a t, Measurable (B a t)) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P)
    (Y : ℝ≥0 → Ω → Matrix n n ℂ) (hYa : StronglyAdapted (naturalFiltration mB) Y)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) :
    ∀ᵐ ω ∂P, ∀ T r i j,
      equation6ItoSum hB (naturalFiltration mB) (stronglyAdapted_coordinate mB)
        (natural_increment_indep mB ℱ hBa hind) Y hYa hYc r i j T ω =
      equation6ItoSum hB ℱ hBa hind Y (stronglyAdapted_transfer mB ℱ hBa Y hYa) hYc r i j T ω := by
  have he r i j := finite_sum_transfer hB mB ℱ hBa hind
    (fun a => matrixEntryCoordinate (fun t ω => equation6Coefficient (Y t ω) a) r i j)
    (fun a => equation6_coordinate_adapted (naturalFiltration mB) Y hYa a r i j)
    (fun a => equation6_coordinate_continuous Y hYc a r i j)
  filter_upwards [ae_all_iff.mpr (fun r => ae_all_iff.mpr (fun i => ae_all_iff.mpr (he r i)))] with ω hω
  intro T r i j
  exact hω r i j T

/-- Any actual ambient Hermitian solution in the uniform finite-prefix L²
class has a constructed driver-natural strong version, indistinguishable at
all times. The supplied ambient process itself is not asserted natural-adapted. -/
theorem exists_natural_strong_version {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : (n × n × Bool) → ℝ≥0 → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (mB : ∀ a t, Measurable (B a t)) (hpath : iIndepFun (fun a ω t => B a t ω) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P)
    (s : ℂ) (X₀ : Matrix n n ℂ) (hX₀ : X₀.IsHermitian)
    (X : ℝ≥0 → Ω → Matrix n n ℂ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hXH : ∀ᵐ ω ∂P, ∀ t, (X t ω).IsHermitian) (hX0 : X 0 =ᵐ[P] fun _ => X₀)
    (hX2 : ∀ t, MemLp (X t) 2 P)
    (hXcap : ∀ T, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, t ≤ T → (∫ ω, ‖X t ω‖ ^ 2 ∂P) ≤ C)
    (hXI : ∀ᵐ ω ∂P, ∀ T r i j, matrixEntryCoordinate X r i j T ω -
      matrixEntryCoordinate X r i j 0 ω -
      (∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate
        (fun t ω => SDECoefficients.drift s (X t ω)) r i j u.toNNReal ω) =
      equation6ItoSum hB ℱ hBa hind X hXa hXc r i j T ω) :
    let ℱB := naturalFiltration mB
    let hBaB := stronglyAdapted_coordinate mB
    let hindB := natural_increment_indep mB ℱ hBa hind
    ∃ Y : ℝ≥0 → Ω → Matrix n n ℂ,
    ∃ hYa : StronglyAdapted ℱB Y,
    ∃ hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω),
      (∀ t ω, (Y t ω).IsHermitian) ∧ (Y 0 =ᵐ[P] fun _ => X₀) ∧
      (∀ t, MemLp (Y t) 2 P) ∧
      (∀ T, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, t ≤ T → (∫ ω, ‖Y t ω‖ ^ 2 ∂P) ≤ C) ∧
      (∀ᵐ ω ∂P, ∀ T r i j, matrixEntryCoordinate Y r i j T ω -
        matrixEntryCoordinate Y r i j 0 ω -
        (∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate
          (fun t ω => SDECoefficients.drift s (Y t ω)) r i j u.toNNReal ω) =
        equation6ItoSum hB ℱB hBaB hindB Y hYa hYc r i j T ω) ∧
      (∀ᵐ ω ∂P, ∀ t, Y t ω = X t ω) := by
  let ℱB := naturalFiltration mB
  let hBaB := stronglyAdapted_coordinate mB
  let hindB := natural_increment_indep mB ℱ hBa hind
  obtain ⟨Y, hYa, hYc, hPa, hPc, hYH, hY0, hY2, hYcap, hYP⟩ :=
    exists_equation6_l2_solution_natural B hB mB hpath s X₀ hX₀
  have hYHa : ∀ᵐ ω ∂P, ∀ t, (Y t ω).IsHermitian := Filter.Eventually.of_forall fun ω t => hYH t ω
  have hYaA : StronglyAdapted ℱ Y := stronglyAdapted_transfer mB ℱ hBa Y hYa
  have hPaper := paper_equation6ItoSum_eq hB ℱB hBaB hindB Y hYa hYc hYHa hPa hPc
  have hTransfer := equation6ItoSum_transfer hB mB ℱ hBa hind Y hYa hYc
  have hYIN : ∀ᵐ ω ∂P, ∀ T r i j, matrixEntryCoordinate Y r i j T ω -
      matrixEntryCoordinate Y r i j 0 ω -
      (∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate
        (fun t ω => SDECoefficients.drift s (Y t ω)) r i j u.toNNReal ω) =
      equation6ItoSum hB ℱB hBaB hindB Y hYa hYc r i j T ω := by
    filter_upwards [hYP, hPaper] with ω hp he
    exact fun T r i j => (hp T r i j).trans (he T r i j)
  have hYI r i j T : (fun ω => matrixEntryCoordinate Y r i j T ω -
      matrixEntryCoordinate Y r i j 0 ω -
      ∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate
        (fun t ω => SDECoefficients.drift s (Y t ω)) r i j u.toNNReal ω) =ᵐ[P]
      equation6ItoSum hB ℱ hBa hind Y hYaA hYc r i j T := by
    filter_upwards [hYIN, hTransfer] with ω he ht
    exact (he T r i j).trans (ht T r i j)
  have hXcapN T : ∃ A : ℝ≥0, ∀ t, t ≤ T → (∫ ω, ‖X t ω‖ ^ 2 ∂P) ≤ (A : ℝ) := by
    obtain ⟨C, hC, hc⟩ := hXcap T
    exact ⟨⟨C, hC⟩, hc⟩
  have hYcapN T : ∃ A : ℝ≥0, ∀ t, t ≤ T → (∫ ω, ‖Y t ω‖ ^ 2 ∂P) ≤ (A : ℝ) := by
    obtain ⟨C, hC, hc⟩ := hYcap T
    exact ⟨⟨C, hC⟩, hc⟩
  have hYX := equation6_pathwise_unique_in_uniformL2 hB ℱ hBa hind s X₀
    Y X hYaA hXa hYc hXc hYHa hXH hY0 hX0 hY2 hX2 hYcapN hXcapN hYI
    (fun r i j T => hXI.mono fun _ h => h T r i j)
  exact ⟨Y, hYa, hYc, hYH, hY0, hY2, hYcap, hYIN, hYX⟩

end MatrixBougerol.Equation6StrongVersion
