module

public import MatrixBougerol.MultiplicativeReversalItoLimits
public import MatrixBougerol.MultiplicativeRestartShift

/-! Literal finite driver reconstruction and its matrix-sum adapters. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory Matrix.Norms.L2Operator
open LaguerreGeneral.Internal
open MatrixBougerol.MatrixInitialCoefficientIto MatrixBougerol.MatrixInitialCoefficientItoSum
open MatrixBougerol.MultiplicativeReversalMesh MatrixBougerol.MultiplicativeReversalItoLimits
open MatrixBougerol.CanonicalItoTimeShift MatrixBougerol.MultiplicativeRestartShift
open MatrixBougerol.MatrixItoProduct MatrixBougerol.VariationIto

namespace MatrixBougerol.MultiplicativeReversalIto

variable {Ω d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

noncomputable def driverMatrix (D : ι → Matrix d d ℂ) (B : ι → ℝ≥0 → Ω → ℝ) :
    ℝ≥0 → Ω → Matrix d d ℂ := fun t ω => ∑ a, B a t ω • D a

def rightCoefficient (D : ι → Matrix d d ℂ) (M : ℝ≥0 → Ω → Matrix d d ℂ) :
    ι → ℝ≥0 → Ω → Matrix d d ℂ := fun a t ω => M t ω*D a

omit [DecidableEq d] [Fintype ι] in
lemma rightCoefficient_adapted (ℱ : Filtration ℝ≥0 mΩ) (D : ι → Matrix d d ℂ)
    (M : ℝ≥0 → Ω → Matrix d d ℂ) (hMa : StronglyAdapted ℱ M) (a : ι) :
    StronglyAdapted ℱ (rightCoefficient D M a) := fun t =>
  (continuous_id.mul continuous_const).comp_stronglyMeasurable (hMa t)

omit [DecidableEq d] [Fintype ι] [IsProbabilityMeasure P] in
lemma rightCoefficient_continuous (D : ι → Matrix d d ℂ)
    (M : ℝ≥0 → Ω → Matrix d d ℂ) (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (a : ι) :
    ∀ᵐ ω ∂P, Continuous (fun t => rightCoefficient D M a t ω) :=
  hMc.mono fun _ hc => hc.mul continuous_const

omit [DecidableEq d] in
/-- The Brownian matrix is a literal finite real linear combination. -/
lemma leftSum_driverMatrix (D : ι → Matrix d d ℂ) (B : ι → ℝ≥0 → Ω → ℝ)
    (M : ℝ≥0 → Ω → Matrix d d ℂ) (s u : ℝ≥0) (n : ℕ) (ω : Ω) :
    leftSum (fun t => M t ω) (fun t => driverMatrix D B t ω) s u n =
      matrixItoLeftSum (fun a => shiftedBrownian (B a) s)
        (fun a t ω => rightCoefficient D M a (s+t) ω) u n ω := by
  simp only [leftSum, driverMatrix, ← Finset.sum_sub_distrib, ← sub_smul,
    Finset.mul_sum, Matrix.mul_smul, matrixItoLeftSum, shiftedBrownian,
    sub_sub_sub_cancel_right, rightCoefficient]
  exact Finset.sum_comm

omit [Fintype d] [DecidableEq d] in
lemma reverseDriver_driverMatrix (D : ι → Matrix d d ℂ) (B : ι → ℝ≥0 → Ω → ℝ)
    (R : ι → ℝ≥0 → Ω → ℝ) (T u : ℝ≥0)
    (hR : ∀ a t, t ≤ u → ∀ ω, R a t ω = B a (T-t) ω-B a T ω) :
    ∀ t ≤ u, ∀ ω, driverMatrix D R t ω = reverseDriver (fun v => driverMatrix D B v ω) T t := by
  intro t ht ω
  simp only [driverMatrix, reverseDriver, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => by rw [hR a t ht ω, sub_smul]

omit [DecidableEq d] in
lemma leftSum_reverse_driverMatrix (D : ι → Matrix d d ℂ) (B : ι → ℝ≥0 → Ω → ℝ)
    (M : ℝ≥0 → Ω → Matrix d d ℂ) (T u : ℝ≥0) (hu : u ≤ T) (n : ℕ) (ω : Ω) :
    leftSum (fun t => M t ω) (reverseDriver (fun t => driverMatrix D B t ω) T) 0 u n =
      matrixItoLeftSum (fun a => ExtendedBrownianReversal.extendedReversal (B a) T)
        (rightCoefficient D M) u n ω := by
  have he : leftSum (fun t => M t ω)
      (fun t => driverMatrix D (fun a => ExtendedBrownianReversal.extendedReversal (B a) T) t ω) 0 u n =
      matrixItoLeftSum (fun a => ExtendedBrownianReversal.extendedReversal (B a) T)
        (rightCoefficient D M) u n ω := by
    have hz : (fun a => shiftedBrownian (ExtendedBrownianReversal.extendedReversal (B a) T) 0) =
        (fun a => ExtendedBrownianReversal.extendedReversal (B a) T) := by
      funext a t ω
      simp only [shiftedBrownian, zero_add,
        ExtendedBrownianReversal.extendedReversal_of_le T (show (0:ℝ≥0) ≤ T from bot_le),
        tsub_zero, sub_self]
    simpa only [hz, zero_add] using
      leftSum_driverMatrix D (fun a => ExtendedBrownianReversal.extendedReversal (B a) T) M 0 u n ω
  rw [← he]
  unfold leftSum
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hr (v : ℝ≥0) (hv : v ≤ T) :
      driverMatrix D (fun a => ExtendedBrownianReversal.extendedReversal (B a) T) v ω =
      reverseDriver (fun t => driverMatrix D B t ω) T v := by
    simp only [driverMatrix, reverseDriver, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    rw [ExtendedBrownianReversal.extendedReversal_of_le T hv, sub_smul]
  simp only [zero_add]
  rw [hr _ ((uniformItoTime_le u n k hk'.step).trans hu),
    hr _ ((uniformItoTime_le u n (k+1) (Nat.succ_le_succ hk')).trans hu)]

omit [DecidableEq d] in
/-- Matrix-valued form of the proved canonical deterministic shift. -/
lemma matrixItoSum_timeShift
    {B : ι → ℝ≥0 → Ω → ℝ} (hB : ∀ a, IsBrownianReal (B a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω-B a s ω) inferInstance) (ℱ s) P)
    (σ : ι → ℝ≥0 → Ω → Matrix d d ℂ) (hσa : ∀ a, StronglyAdapted ℱ (σ a))
    (hσc : ∀ a, ∀ᵐ ω ∂P, Continuous (fun t => σ a t ω)) (s : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ u,
      matrixItoSum hB ℱ hBa hind σ hσa hσc (s+u) ω -
        matrixItoSum hB ℱ hBa hind σ hσa hσc s ω =
      matrixItoSum (fun a => shiftedBrownian_isBrownian (hB a) s)
        (shiftedFiltration ℱ s) (fun a => shiftedBrownian_adapted ℱ (B a) (hBa a) s)
        (fun a => shiftedBrownian_increment_indep ℱ (B a) (hind a) s)
        (fun a => shiftMatrix (σ a) s)
        (fun a => shiftMatrix_adapted ℱ (σ a) (hσa a) s)
        (fun a => shiftMatrix_continuous (σ a) (hσc a) s) u ω := by
  filter_upwards [coordinateItoSum_timeShift hB ℱ hBa hind σ hσa hσc s] with ω he
  intro u
  apply Matrix.ext
  intro i j
  apply Complex.ext
  · exact he u false i j
  · exact he u true i j

end MatrixBougerol.MultiplicativeReversalIto
