module

public import MatrixBougerol.ExponentiallyDecayingIto
public import MatrixBougerol.MatrixInitialCoefficientItoSum
public import MatrixBougerol.MatrixProcessItoProduct
public import MatrixBougerol.RowNormDecayForcingBounds





@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory Matrix.Norms.L2Operator
open LaguerreGeneral.Internal
open MatrixBougerol.ExponentiallyDecayingIto MatrixBougerol.MatrixItoProduct
open MatrixBougerol.MatrixProcessItoProduct MatrixBougerol.MatrixInitialCoefficientItoSum
open MatrixBougerol.VariationIto

namespace MatrixBougerol.MatrixForcingInfiniteLimitIto

theorem matrixItoSum_converges_of_exponential_envelopes
    {Ω n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ι → ℝ≥0 → Ω → ℝ} (hB : ∀ a, IsBrownianReal (B a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω-B a s ω) inferInstance) (ℱ s) P)
    (σ : ι → ℝ≥0 → Ω → Matrix n n ℂ) (hσa : ∀ a, StronglyAdapted ℱ (σ a))
    (hσc : ∀ a, ∀ᵐ ω ∂P, Continuous (fun t => σ a t ω)) (c : ℝ) (hc : 0 < c)
    (henv : ∀ a r i j, ∀ᵐ ω ∂P, ∃ C : ℝ, 0 ≤ C ∧ ∀ t,
      ‖matrixEntryCoordinate (σ a) r i j t ω‖ ≤ C*Real.exp (-c*(t : ℝ))) :
    ∃ Z : Ω → Matrix n n ℂ, Measurable Z ∧ ∀ᵐ ω ∂P,
      Tendsto (fun t => matrixItoSum hB ℱ hBa hind σ hσa hσc t ω) atTop (nhds (Z ω)) := by
  classical
  have he a r i j := samplewise_envelope_converges (hB a) ℱ (hBa a) (hind a)
    (matrixEntryCoordinate (σ a) r i j)
    (matrixEntryCoordinate_adapted ℱ (σ a) (hσa a) r i j)
    (matrixEntryCoordinate_continuous (σ a) (hσc a) r i j) c hc (henv a r i j)
  choose L hLm hLc using he
  let Z : Ω → Matrix n n ℂ := fun ω i j =>
    (∑ a, L a false i j ω : ℝ) + (∑ a, L a true i j ω : ℝ) * Complex.I
  have hZm : Measurable Z := by
    apply Measurable.of_eval_matrix
    intro i j
    exact (Finset.measurable_sum _ fun a _ => hLm a false i j).complex_ofReal.fun_add
      ((Finset.measurable_sum _ fun a _ => hLm a true i j).complex_ofReal.mul_const Complex.I)
  refine ⟨Z, hZm, ?_⟩
  filter_upwards [ae_all_iff.mpr fun a => ae_all_iff.mpr fun r =>
    ae_all_iff.mpr fun i => ae_all_iff.mpr (hLc a r i)] with ω hω
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have hr := tendsto_finsetSum Finset.univ (fun a _ => hω a false i j)
  have hi := tendsto_finsetSum Finset.univ (fun a _ => hω a true i j)
  have hz := ((Complex.continuous_ofReal.tendsto _).comp hr).add
    (((Complex.continuous_ofReal.tendsto _).comp hi).mul_const Complex.I)
  convert! hz using 1
  funext t
  apply Complex.ext <;> simp [matrixItoSum, asComplexMatrix, coordinateItoSum]

end MatrixBougerol.MatrixForcingInfiniteLimitIto
