module

public import OV.InverseLaguerreRawTransport

/-! # Internally proved inverse-Laguerre orbital consistency

No AN Section 8 consistency or integral input remains. The only external
input needed for the infinite-dimensional boundary application is the
explicit accepted AN boundary theorem B.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace OV.Ensembles

open OV.Orbital

/-- Exact composition of the actual kernel with the actual unnormalized IL
row measure, with no simple-row or positivity hypothesis on the output. -/
theorem inverseLaguerre_raw_comp (β : ℝ) (hβ : 0 < β) (η : ILParameter) (N : ℕ) :
    dixonAndersonKernel N (β / 2) (div_pos hβ (by norm_num)) ∘ₘ
        ilUnnormalized β η.value (N + 1) =
      ENNReal.ofReal (ilAdjacentConstant β η.value N) • ilUnnormalized β η.value N := by
  let : IsFiniteMeasure (ilUnnormalized β η.value (N + 1)) :=
    ⟨(ilUnnormalized_mass β hβ.le η (N + 1)).finite⟩
  apply (Tuple.isClosedEmbedding_x N).measurableEmbedding.map_injective
  rw [dixonAnderson_comp_density (β / 2) (div_pos hβ (by norm_num)) _
      (ilUnnormalized_ae_strictAnti β hβ η.value (N + 1)),
    Measure.map_smul _ Tuple.measurable_x.aemeasurable, ilUnnormalized_map_x,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top,
    ← withDensity_indicator isClosed_antitone.measurableSet]
  apply withDensity_congr_ae
  apply Filter.Eventually.of_forall
  intro v
  by_cases hv : Antitone v
  · rw [Set.indicator_of_mem hv]
    let x : Tuple N := ⟨v, hv⟩
    have he := lintegral_openInterlacingDensity_il β hβ η x
    rw [ENNReal.ofReal_mul (ilAdjacentConstant_pos β hβ η N).le] at he
    exact he
  · rw [Set.indicator_of_notMem hv]
    have hz (y : Tuple (N + 1)) : openInterlacingDensity (β / 2) y v = 0 := by
      apply Set.indicator_of_notMem
      intro hg
      exact hv (antitone_of_closedGapCoordinates y v
        (fun i => ⟨(hg i).1.le, (hg i).2.le⟩))
    simp_rw [hz]
    exact lintegral_zero

/-- Full inverse-Laguerre coherence in the target paper's sharp parameter
range beta>0, eta>-1, proved without any accepted consistency assertion. -/
theorem inverseLaguerre_consistent (β : ℝ) (hβ : 0 < β) (η : ILParameter) :
    InverseLaguerreConsistency β hβ η := by
  apply (inverseLaguerreConsistency_iff_raw hβ η).mpr
  intro N
  exact ⟨ENNReal.ofReal (ilAdjacentConstant β η.value N), inverseLaguerre_raw_comp β hβ η N⟩

/-- The IL coherent family input is now constructed internally. -/
theorem canonicalInverseLaguerreInput (β : ℝ) (hβ : 0 < β) (η : ILParameter) :
    InverseLaguerreInput β hβ η :=
  inverseLaguerreInput_of_consistent (inverseLaguerre_consistent β hβ η)

end OV.Ensembles
