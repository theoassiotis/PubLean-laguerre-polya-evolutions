module

public import MatrixBougerol.CanonicalItoTimeShift
public import MatrixBougerol.MatrixInitialCoefficientItoSDE

/-! Actual deterministic shifts of canonical matrix SDEs. This module only
uses the proved stochastic-integral shift theorem, never a shift premise. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal
open MatrixBougerol.CanonicalItoTimeShift MatrixBougerol.MatrixItoProduct
open MatrixBougerol.MatrixProcessItoProduct MatrixBougerol.VariationIto
open MatrixBougerol.MatrixInitialCoefficientIto

namespace MatrixBougerol.MultiplicativeRestartShift

variable {Ω n : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

def shiftMatrix (X : ℝ≥0 → Ω → Matrix n n ℂ) (s : ℝ≥0) :
    ℝ≥0 → Ω → Matrix n n ℂ := fun t ω => X (s+t) ω

theorem shiftMatrix_adapted (ℱ : Filtration ℝ≥0 mΩ)
    (X : ℝ≥0 → Ω → Matrix n n ℂ) (hXa : StronglyAdapted ℱ X) (s : ℝ≥0) :
    StronglyAdapted (shiftedFiltration ℱ s) (shiftMatrix X s) := fun t => hXa (s+t)

theorem shiftMatrix_continuous (X : ℝ≥0 → Ω → Matrix n n ℂ)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (s : ℝ≥0) :
    ∀ᵐ ω ∂P, Continuous (fun t => shiftMatrix X s t ω) :=
  hXc.mono fun _ hc => hc.comp (continuous_const.add continuous_id)

/-- Ordinary Lebesgue-time shift, including the NNReal/real endpoint adapter. -/
theorem integral_timeShift (K : ℝ≥0 → ℝ) (hK : Continuous K) (s T : ℝ≥0) :
    (∫ u in Ioc (0 : ℝ) ((s+T : ℝ≥0) : ℝ), K u.toNNReal) -
      (∫ u in Ioc (0 : ℝ) (s : ℝ), K u.toNNReal) =
      ∫ u in Ioc (0 : ℝ) (T : ℝ), K (s+u.toNNReal) := by
  let f := fun u : ℝ => K u.toNNReal
  have hc : Continuous f := hK.comp continuous_real_toNNReal
  calc
    _ = (∫ u in (0 : ℝ)..((s+T : ℝ≥0) : ℝ), f u) - ∫ u in (0 : ℝ)..(s : ℝ), f u := by
      rw [intervalIntegral.integral_of_le (s+T).coe_nonneg,
        intervalIntegral.integral_of_le s.coe_nonneg]
    _ = ∫ u in (s : ℝ)..((s+T : ℝ≥0) : ℝ), f u :=
      intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
    _ = ∫ u in (0 : ℝ)..(T : ℝ), f ((s : ℝ)+u) := by
      simpa only [zero_add, add_zero, NNReal.coe_add] using
        (intervalIntegral.integral_comp_add_left f (s : ℝ) (a := (0 : ℝ)) (b := (T : ℝ))).symm
    _ = _ := by
      rw [intervalIntegral.integral_of_le T.coe_nonneg]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have ht : ((s : ℝ)+u).toNNReal = s+u.toNNReal := by
        apply NNReal.coe_injective
        rw [Real.coe_toNNReal _ (add_nonneg s.coe_nonneg hu.1.le),
          NNReal.coe_add, Real.coe_toNNReal _ hu.1.le]
      exact congrArg K ht

section Canonical

variable [Fintype n] {ι : Type*} [Fintype ι] [IsProbabilityMeasure P]
  {B : ι → ℝ≥0 → Ω → ℝ} (hB : ∀ j, IsBrownianReal (B j) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
  (hind : ∀ j s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B j t ω-B j s ω) inferInstance) (ℱ s) P)
  (σ : ι → ℝ≥0 → Ω → Matrix n n ℂ)
  (hσa : ∀ j, StronglyAdapted ℱ (σ j))
  (hσc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => σ j t ω))

theorem coordinateItoSum_timeShift (s : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ T r i k,
      coordinateItoSum hB ℱ hBa hind σ hσa hσc r i k (s+T) ω -
        coordinateItoSum hB ℱ hBa hind σ hσa hσc r i k s ω =
      coordinateItoSum (fun j => shiftedBrownian_isBrownian (hB j) s)
        (shiftedFiltration ℱ s) (fun j => shiftedBrownian_adapted ℱ (B j) (hBa j) s)
        (fun j => shiftedBrownian_increment_indep ℱ (B j) (hind j) s)
        (fun j => shiftMatrix (σ j) s)
        (fun j => shiftMatrix_adapted ℱ (σ j) (hσa j) s)
        (fun j => shiftMatrix_continuous (σ j) (hσc j) s) r i k T ω := by
  have he j r i k := continuousLocalIto_timeShift (hB j) ℱ (hBa j) (hind j)
    (matrixEntryCoordinate (σ j) r i k)
    (matrixEntryCoordinate_adapted ℱ _ (hσa j) r i k)
    (matrixEntryCoordinate_continuous _ (hσc j) r i k) s
  filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr fun r =>
    ae_all_iff.mpr fun i => ae_all_iff.mpr (he j r i)] with ω he
  intro T r i k
  unfold coordinateItoSum
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => he j r i k T

/-- An actual matrix canonical SDE shifts into the literal shifted Brownian
model and filtration, with continuous arbitrary coefficients. -/
theorem matrix_sde_timeShift (X a : ℝ≥0 → Ω → Matrix n n ℂ)
    (hac : ∀ᵐ ω ∂P, Continuous (fun t => a t ω))
    (hXI : ∀ r i k T, (fun ω => matrixEntryCoordinate X r i k T ω -
      matrixEntryCoordinate X r i k 0 ω -
      ∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate a r i k u.toNNReal ω) =ᵐ[P]
      coordinateItoSum hB ℱ hBa hind σ hσa hσc r i k T) (s : ℝ≥0) :
    ∀ r i k T, (fun ω => matrixEntryCoordinate (shiftMatrix X s) r i k T ω -
      matrixEntryCoordinate (shiftMatrix X s) r i k 0 ω -
      ∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate (shiftMatrix a s) r i k u.toNNReal ω) =ᵐ[P]
      coordinateItoSum (fun j => shiftedBrownian_isBrownian (hB j) s)
        (shiftedFiltration ℱ s) (fun j => shiftedBrownian_adapted ℱ (B j) (hBa j) s)
        (fun j => shiftedBrownian_increment_indep ℱ (B j) (hind j) s)
        (fun j => shiftMatrix (σ j) s)
        (fun j => shiftMatrix_adapted ℱ (σ j) (hσa j) s)
        (fun j => shiftMatrix_continuous (σ j) (hσc j) s) r i k T := by
  intro r i k T
  filter_upwards [hXI r i k (s+T), hXI r i k s, hac,
    coordinateItoSum_timeShift hB ℱ hBa hind σ hσa hσc s] with ω hx hs hc hi
  have hd := integral_timeShift (fun t => matrixEntryCoordinate a r i k t ω)
    ((MatrixInitialCoefficientIto.continuous_entry r i k).comp hc) s T
  have hI := hi T r i k
  change matrixEntryCoordinate X r i k (s+T) ω-matrixEntryCoordinate X r i k (s+0) ω-
    (∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate a r i k (s+u.toNNReal) ω) = _
  rw [add_zero]
  linarith only [hx, hs, hd, hI]

end Canonical

end MatrixBougerol.MultiplicativeRestartShift
