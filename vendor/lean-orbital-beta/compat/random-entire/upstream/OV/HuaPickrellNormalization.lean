module

public import OV.VandermondeBound
public import OV.EnsemblePositiveMass

/-! # Hua–Pickrell normalization in the full source parameter range

Positive finite raw mass is proved for every dimension, beta>=0, and
Re(s)>-1/2. No AN, Selberg-integral or normalization hypothesis is used.
Only orbital consistency remains as the finite-dimensional source input.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace OV.Ensembles

theorem integrable_hpWeight (β : ℝ) (hβ : 0 ≤ β) (s : HPParameter) (N : ℕ) :
    Integrable (hpWeight β s.value : Tuple N → ℝ) (chamberVolume N) := by
  have hi : Integrable (fun x : Fin N → ℝ => ∏ i, hpOneBody β s.value 1 (x i))
      (volume : Measure (Fin N → ℝ)) :=
    Integrable.fintype_prod (fun _ => integrable_hpOneBody_one β s)
  have hr := hi.restrict (s := {f : Fin N → ℝ | Antitone f})
  rw [← chamberVolume_map_x N] at hr
  have he := hr.comp_measurable (Tuple.measurable_x : Measurable (Tuple.x : Tuple N → Fin N → ℝ))
  apply he.mono' (measurable_hpWeight β s.value N).aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (hpWeight_nonneg β s.value x)]
  exact hpWeight_le_product β hβ s.value x

theorem hpUnnormalized_finite (β : ℝ) (hβ : 0 ≤ β) (s : HPParameter) (N : ℕ) :
    hpUnnormalized β s.value N univ < ∞ := by
  change ((chamberVolume N).withDensity (fun x => ENNReal.ofReal (hpWeight β s.value x))) univ < ∞
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall
    (hpWeight_nonneg β s.value))).mp (integrable_hpWeight β hβ s N).hasFiniteIntegral

/-- The genuine Hua–Pickrell normalization theorem, including N=0. -/
theorem hpUnnormalized_mass (β : ℝ) (hβ : 0 ≤ β) (s : HPParameter) (N : ℕ) :
    FinitePositiveMass (hpUnnormalized β s.value N) :=
  ⟨hpUnnormalized_positive β s.value N, hpUnnormalized_finite β hβ s N⟩

/-- Normalized Hua–Pickrell row law with no assumed normalizing constant. -/
noncomputable def huaPickrellRow (β : ℝ) (hβ : 0 ≤ β) (s : HPParameter) (N : ℕ) :
    ProbabilityMeasure (Tuple N) := normalize (hpUnnormalized β s.value N) (hpUnnormalized_mass β hβ s N)

/-- The exact remaining finite-dimensional input is consistency only. -/
def HuaPickrellConsistency (β : ℝ) (hβ : 0 < β) (s : HPParameter) : Prop :=
  Orbital.CoherentRows (β / 2) (div_pos hβ (by norm_num)) (huaPickrellRow β hβ.le s)

/-- Supply just the orbital identity: all positive finite masses are now
proved internally and need not be accepted from AN Section 8. -/
theorem huaPickrellInput_of_consistent {β : ℝ} {hβ : 0 < β} {s : HPParameter}
    (hc : HuaPickrellConsistency β hβ s) : HuaPickrellInput β hβ s :=
  ⟨hpUnnormalized_mass β hβ.le s, hc⟩

/-- The old finite-input interface is now equivalent to consistency alone;
its mass field carries no remaining mathematical assumption. -/
theorem huaPickrellInput_iff_consistency (β : ℝ) (hβ : 0 < β) (s : HPParameter) :
    HuaPickrellInput β hβ s ↔ HuaPickrellConsistency β hβ s := by
  constructor
  · intro D
    exact D.consistent
  · exact huaPickrellInput_of_consistent (hβ := hβ)

end OV.Ensembles
