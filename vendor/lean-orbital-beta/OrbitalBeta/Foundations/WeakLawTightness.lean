module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.TightNormed

/-! Uniform real tail bounds for a weakly convergent sequence of probability laws. -/
@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace OrbitalBeta.Foundations

theorem isTightMeasureSet_range_of_probabilityMeasure_tendsto
    {μn : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (h : Tendsto μn atTop (𝓝 μ)) :
    IsTightMeasureSet (Set.range (fun n => (μn n : Measure ℝ))) := by
  have hc : IsCompact (insert μ (Set.range μn)) := h.isCompact_insert_range
  have ht := isTightMeasureSet_of_isCompact_closure (S := insert μ (Set.range μn)) hc.closure
  apply ht.subset
  rintro ν ⟨n,rfl⟩
  exact ⟨μn n, Set.mem_insert_of_mem _ (Set.mem_range_self n), rfl⟩

theorem uniform_abs_tails_of_probabilityMeasure_tendsto
    {μn : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (h : Tendsto μn atTop (𝓝 μ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ n, (μn n : Measure ℝ) {x : ℝ | R < |x|} < ENNReal.ofReal ε := by
  have ht := tendsto_measure_norm_gt_of_isTightMeasureSet
    (isTightMeasureSet_range_of_probabilityMeasure_tendsto h)
  obtain ⟨R,hR⟩ := (ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))).exists
  refine ⟨max R 0, le_max_right _ _, fun n => ?_⟩
  apply lt_of_le_of_lt _ hR
  apply le_trans (measure_mono (show {x : ℝ | max R 0 < |x|} ⊆ {x : ℝ | R < ‖x‖} from
    fun x hx => by
      change R < ‖x‖
      rw [Real.norm_eq_abs]
      exact lt_of_le_of_lt (le_max_left R 0) hx))
  exact le_iSup_of_le (μn n : Measure ℝ) (le_iSup_of_le (Set.mem_range_self n) le_rfl)

end OrbitalBeta.Foundations
