import Mathlib.MeasureTheory.Measure.Portmanteau

/-! The closed-subspace step used in Theorems 2.30 and 2.31 of
arXiv:2408.00717v2. For the application the embedding is the inclusion
of continuous paths into Skorokhod space with its J₁ topology. -/

open Filter MeasureTheory Set Topology
open scoped Topology

namespace ISDE

/-- A weak limit of laws carried by a closed embedded subspace is
carried by the same subspace, and the subspace laws converge weakly. -/
theorem weakLimit_of_closedEmbedding {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y] [HasOuterApproxClosed Y]
    {e : X → Y} (he : IsClosedEmbedding e) (μs : ℕ → ProbabilityMeasure X)
    (μ : ProbabilityMeasure Y) (h : Tendsto (fun n => (μs n).map e) atTop (𝓝 μ)) :
    ∃ ν : ProbabilityMeasure X, ν.map e = μ ∧ Tendsto μs atTop (𝓝 ν) := by
  let hme := he.measurableEmbedding
  have hmass_n (n : ℕ) : ((μs n).map e : Measure Y) (range e) = 1 := by
    rw [ProbabilityMeasure.toMeasure_map, hme.map_apply, preimage_range, measure_univ]
  have hmass : (μ : Measure Y) (range e) = 1 := by
    have hl := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h he.isClosed_range
    simp only [hmass_n, limsup_const] at hl
    exact le_antisymm ((measure_mono (subset_univ _)).trans_eq measure_univ) hl
  let ν : ProbabilityMeasure X := ⟨(μ : Measure Y).comap e, ⟨by
    rw [hme.comap_apply, image_univ, hmass]⟩⟩
  refine ⟨ν, ?_, ?_⟩
  · apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    change ((μ : Measure Y).comap e).map e = (μ : Measure Y)
    rw [hme.map_comap]
    exact Measure.restrict_eq_self_of_ae_mem ((mem_ae_iff_prob_eq_one he.isClosed_range.measurableSet).mpr hmass)
  · apply tendsto_of_forall_isClosed_limsup_le'
    intro F hF
    have hc : IsClosed (e '' F) := he.isClosedMap F hF
    have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h hc
    have hEval (n : ℕ) : ((μs n).map e : Measure Y) (e '' F) = (μs n : Measure X) F := by
      rw [ProbabilityMeasure.toMeasure_map, hme.map_apply, hme.injective.preimage_image]
    simp only [hEval] at hlim
    change _ ≤ (μ : Measure Y).comap e F
    rw [hme.comap_apply]
    exact hlim

end ISDE
