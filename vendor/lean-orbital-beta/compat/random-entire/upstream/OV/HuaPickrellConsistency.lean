module

public import OV.HuaPickrellRawTransport

/-! # Hua–Pickrell orbital consistency for the full complex parameter range

The universal Hua integral is not evaluated using complex Gamma functions.
Its exact proportionality and the internally proved finite positive row masses
are sufficient; its finiteness and positivity are consequences of this identity.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace OV.Ensembles

open OV.Orbital

theorem huaPickrell_raw_comp (β : ℝ) (hβ : 0 < β) (s : HPParameter) (N : ℕ) :
    dixonAndersonKernel N (β / 2) (div_pos hβ (by norm_num)) ∘ₘ
        hpUnnormalized β s.value (N + 1) =
      hpAdjacentConstant β s.value N • hpUnnormalized β s.value N := by
  let : IsFiniteMeasure (hpUnnormalized β s.value (N + 1)) :=
    ⟨(hpUnnormalized_mass β hβ.le s (N + 1)).finite⟩
  apply (Tuple.isClosedEmbedding_x N).measurableEmbedding.map_injective
  rw [dixonAnderson_comp_density (β / 2) (div_pos hβ (by norm_num)) _
      (hpUnnormalized_ae_strictAnti β hβ s.value (N + 1)),
    Measure.map_smul _ Tuple.measurable_x.aemeasurable, hpUnnormalized_map_x,
    ← withDensity_smul _ (measurable_hpRawWeight β s.value N).ennreal_ofReal,
    ← withDensity_indicator isClosed_antitone.measurableSet]
  apply withDensity_congr_ae
  apply Filter.Eventually.of_forall
  intro v
  by_cases hv : Antitone v
  · rw [Set.indicator_of_mem hv]
    exact lintegral_openInterlacingDensity_hp β hβ s (⟨v, hv⟩ : Tuple N)
  · rw [Set.indicator_of_notMem hv]
    have hz (y : Tuple (N + 1)) : openInterlacingDensity (β / 2) y v = 0 := by
      apply Set.indicator_of_notMem
      intro hg
      exact hv (antitone_of_closedGapCoordinates y v
        (fun i => ⟨(hg i).1.le, (hg i).2.le⟩))
    simp_rw [hz]
    exact lintegral_zero

/-- Full complex-s HP coherence, beta>0 and Re(s)>-1/2, with no accepted
finite-dimensional consistency, Hua integral, or normalizer premise. -/
theorem huaPickrell_consistent (β : ℝ) (hβ : 0 < β) (s : HPParameter) :
    HuaPickrellConsistency β hβ s := by
  apply (huaPickrellConsistency_iff_raw hβ s).mpr
  intro N
  exact ⟨hpAdjacentConstant β s.value N, huaPickrell_raw_comp β hβ s N⟩

/-- The universal integral is a genuine positive finite scalar; equivalently
it is the ratio of the existing exact raw masses. No extra integrability
hypothesis has entered the coherence proof. -/
theorem hpAdjacentConstant_eq_mass_ratio (β : ℝ) (hβ : 0 < β) (s : HPParameter) (N : ℕ) :
    hpAdjacentConstant β s.value N =
      hpUnnormalized β s.value (N + 1) univ / hpUnnormalized β s.value N univ := by
  have hm := hpUnnormalized_mass β hβ.le s N
  have he := congrArg (fun μ : Measure (Tuple N) => μ univ) (huaPickrell_raw_comp β hβ s N)
  rw [Measure.comp_apply_univ, Measure.smul_apply, smul_eq_mul] at he
  calc
    _ = hpAdjacentConstant β s.value N * (hpUnnormalized β s.value N univ *
        (hpUnnormalized β s.value N univ)⁻¹) := by
      rw [ENNReal.mul_inv_cancel hm.positive.ne' hm.finite.ne, mul_one]
    _ = _ := by rw [← mul_assoc, ← he]; rfl

theorem hpAdjacentConstant_pos_finite (β : ℝ) (hβ : 0 < β) (s : HPParameter) (N : ℕ) :
    0 < hpAdjacentConstant β s.value N ∧ hpAdjacentConstant β s.value N < ∞ := by
  rw [hpAdjacentConstant_eq_mass_ratio β hβ s N]
  have ht := hpUnnormalized_mass β hβ.le s (N + 1)
  have hl := hpUnnormalized_mass β hβ.le s N
  constructor
  · exact ENNReal.div_pos ht.positive.ne' hl.finite.ne
  · exact ENNReal.div_lt_top ht.finite.ne hl.positive.ne'

theorem canonicalHuaPickrellInput (β : ℝ) (hβ : 0 < β) (s : HPParameter) :
    HuaPickrellInput β hβ s :=
  huaPickrellInput_of_consistent (huaPickrell_consistent β hβ s)

end OV.Ensembles
