import ISDE.Intertwiners.FellerKernel

/-! A weakly continuous probability kernel maps C₀ into C₀ if the
probability of each compact target set tends to zero at infinity. -/

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ProbabilityTheory Topology ZeroAtInfty

namespace ISDE

theorem preservesC0_of_compact_escape {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]
    [MeasurableSpace S] [MeasurableSpace T] [BorelSpace T] [T2Space T]
    (K : Kernel S T) [IsMarkovKernel K]
    (hcont : Continuous (fun x => (K x).toProbabilityMeasure))
    (hescape : ∀ C : Set T, IsCompact C →
      Tendsto (fun x => (K x).real C) (cocompact S) (𝓝 0)) : PreservesC0 K := by
  intro f
  refine ⟨⟨⟨fun x => ∫ y, f y ∂K x, ?_⟩, ?_⟩, fun _ => rfl⟩
  · exact (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f.toBCF).comp hcont
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hf : ∀ᶠ y in cocompact T, ‖f y‖ < ε / 2 := by
      simpa only [dist_zero_right] using (Metric.tendsto_nhds.mp (zero_at_infty f) _ (half_pos hε))
    obtain ⟨C, hC, hsmall⟩ := mem_cocompact.mp hf
    have hδ := (hescape C hC).const_mul ‖f.toBCF‖
    rw [mul_zero] at hδ
    filter_upwards [hδ.eventually_lt_const (half_pos hε)] with x hx
    let H := C.indicator (fun _ : T => ‖f.toBCF‖)
    have hH : Integrable H (K x) := (integrable_const _).indicator hC.isClosed.measurableSet
    have hb : (∫ y, ‖f y‖ ∂K x) ≤ ∫ y, H y + ε / 2 ∂K x := by
      apply integral_mono (f.toBCF.integrable (μ := K x)).norm (hH.add (integrable_const _))
      intro y
      change ‖f y‖ ≤ H y + ε / 2
      by_cases hy : y ∈ C
      · rw [show H y = ‖f.toBCF‖ from indicator_of_mem hy _]
        exact (f.toBCF.norm_coe_le_norm y).trans (le_add_of_nonneg_right (half_pos hε).le)
      · rw [show H y = 0 from indicator_of_notMem hy _, zero_add]
        exact (hsmall hy).le
    change dist (∫ y, f y ∂K x) 0 < ε
    rw [dist_zero_right]
    apply ((norm_integral_le_integral_norm _).trans hb).trans_lt
    rw [integral_add hH (integrable_const _), integral_const, probReal_univ, one_smul,
      show (∫ y, H y ∂K x) = (K x).real C * ‖f.toBCF‖ by
        dsimp only [H]
        rw [integral_indicator hC.isClosed.measurableSet, setIntegral_const, smul_eq_mul]]
    linarith

end ISDE
