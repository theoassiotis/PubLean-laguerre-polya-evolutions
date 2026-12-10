module

public import MatrixBougerol.SourceForcingReversal
public import MatrixBougerol.MultiplicativeRestartShift

/-! Actual deterministic time shifts of the literal matrix forcing integral.
The shifted Brownian model is produced from the original one, with no
moment, amplitude bound, or source SDE premise. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal
open MatrixBougerol.HermitianForcingIntegral MatrixBougerol.MatrixItoProduct
open MatrixBougerol.MatrixInitialCoefficientIto MatrixBougerol.VariationIto
open MatrixBougerol.CanonicalItoTimeShift MatrixBougerol.MultiplicativeRestartShift

namespace MatrixBougerol.SourceForcingTimeShift

variable {Ω n : Type*} [Fintype n] [DecidableEq n] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] {B : (n × n × Bool) → ℝ≥0 → Ω → ℝ}

/-- One event for every time, for the actual original and shifted forcing
integrals. The ordinary drift keeps the original parameter and sign. -/
theorem sourceForcingIntegral_timeShift
    (hB : ∀ a, IsBrownianReal (B a) P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a u v, u ≤ v → Indep
      (MeasurableSpace.comap (fun ω => B a v ω-B a u ω) inferInstance) (ℱ u) P)
    (M : ℝ≥0 → Ω → Matrix n n ℂ) (μ : ℝ) (hMa : StronglyAdapted ℱ M)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (s : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ t,
      sourceForcingIntegral hB ℱ hBa hind M μ hMa hMc (s+t) ω -
        sourceForcingIntegral hB ℱ hBa hind M μ hMa hMc s ω =
      sourceForcingIntegral (fun a => shiftedBrownian_isBrownian (hB a) s)
        (shiftedFiltration ℱ s) (fun a => shiftedBrownian_adapted ℱ (B a) (hBa a) s)
        (fun a => shiftedBrownian_increment_indep ℱ (B a) (hind a) s)
        (shiftMatrix M s) μ (shiftMatrix_adapted ℱ M hMa s) (shiftMatrix_continuous M hMc s) t ω := by
  let σ := fun a t ω => forcingDiffusion (M t ω) a
  let b := fun t ω => forcingDrift μ (M t ω)
  have hσa a : StronglyAdapted ℱ (σ a) := fun t =>
    (continuous_forcingDiffusion a).comp_stronglyMeasurable (hMa t)
  have hσc a : ∀ᵐ ω ∂P, Continuous (fun t => σ a t ω) :=
    hMc.mono fun _ hc => (continuous_forcingDiffusion a).comp hc
  have hba : StronglyAdapted ℱ b := fun t =>
    (continuous_forcingDrift μ).comp_stronglyMeasurable (hMa t)
  have hbc : ∀ᵐ ω ∂P, Continuous (fun t => b t ω) :=
    hMc.mono fun _ hc => (continuous_forcingDrift μ).comp hc
  let ℱs := shiftedFiltration ℱ s
  let hBs := fun a => shiftedBrownian_isBrownian (hB a) s
  let hBsa := fun a => shiftedBrownian_adapted ℱ (B a) (hBa a) s
  let hBsi := fun a => shiftedBrownian_increment_indep ℱ (B a) (hind a) s
  have hf := forcingIntegral_coordinate_eq hB ℱ hBa hind σ b hσa hba hσc hbc
  have hs := forcingIntegral_coordinate_eq hBs ℱs hBsa hBsi
    (fun a => shiftMatrix (σ a) s) (shiftMatrix b s)
    (fun a => shiftMatrix_adapted ℱ (σ a) (hσa a) s) (shiftMatrix_adapted ℱ b hba s)
    (fun a => shiftMatrix_continuous (σ a) (hσc a) s) (shiftMatrix_continuous b hbc s)
  have hi := coordinateItoSum_timeShift hB ℱ hBa hind σ hσa hσc s
  filter_upwards [hf,hs,hi,hbc] with ω hf hs hi hb
  intro t
  have he (r : Bool) (i j : n) :
      HermitianForcingIntegral.entry r i j (sourceForcingIntegral hB ℱ hBa hind M μ hMa hMc (s+t) ω) -
        HermitianForcingIntegral.entry r i j (sourceForcingIntegral hB ℱ hBa hind M μ hMa hMc s ω) =
      HermitianForcingIntegral.entry r i j (sourceForcingIntegral hBs ℱs hBsa hBsi (shiftMatrix M s) μ
        (shiftMatrix_adapted ℱ M hMa s) (shiftMatrix_continuous M hMc s) t ω) := by
    have hft := hf (s+t) r i j
    have hfs := hf s r i j
    have hst := hs t r i j
    have hit := hi t r i j
    have hbt := integral_timeShift (fun u => HermitianForcingIntegral.entry r i j (b u ω))
      ((HermitianForcingIntegral.continuous_entry r i j).comp hb) s t
    change HermitianForcingIntegral.entry r i j (sourceForcingIntegral hB ℱ hBa hind M μ hMa hMc (s+t) ω) =
      coordinateItoSum hB ℱ hBa hind σ hσa hσc r i j (s+t) ω + _ at hft
    change HermitianForcingIntegral.entry r i j (sourceForcingIntegral hB ℱ hBa hind M μ hMa hMc s ω) =
      coordinateItoSum hB ℱ hBa hind σ hσa hσc r i j s ω + _ at hfs
    change HermitianForcingIntegral.entry r i j (sourceForcingIntegral hBs ℱs hBsa hBsi (shiftMatrix M s) μ
      (shiftMatrix_adapted ℱ M hMa s) (shiftMatrix_continuous M hMc s) t ω) =
      coordinateItoSum hBs ℱs hBsa hBsi (fun a => shiftMatrix (σ a) s)
        (fun a => shiftMatrix_adapted ℱ (σ a) (hσa a) s)
        (fun a => shiftMatrix_continuous (σ a) (hσc a) s) r i j t ω + _ at hst
    rw [hft,hfs,hst,add_sub_add_comm,hit,hbt]
    rfl
  apply Matrix.ext
  intro i j
  exact Complex.ext (he false i j) (he true i j)

end MatrixBougerol.SourceForcingTimeShift
