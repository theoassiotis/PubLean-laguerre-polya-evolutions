module

public import OV.InverseLaguerreIntegrability

/-! # Inverse-Laguerre normalization in the full source parameter range

Positive finite raw mass is proved for beta>=0 and eta>-1. The exponential
scale is exactly exp(-2/x). The only remaining finite-dimensional source input
is orbital consistency of the normalized probability measures.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace OV.Ensembles

theorem integrable_ilWeight (β : ℝ) (hβ : 0 ≤ β) (η : ILParameter) (N : ℕ) (hN : 0 < N) :
    Integrable (ilWeight β η.value : Tuple N → ℝ) (chamberVolume N) := by
  have hp : 0 ≤ β * ((N : ℝ) - 1) := by
    have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    exact mul_nonneg hβ (by linarith)
  have hi : Integrable (fun x : Fin N → ℝ => ∏ i, ilEnvelope η.value (β * ((N : ℝ) - 1)) (x i))
      (volume : Measure (Fin N → ℝ)) :=
    Integrable.fintype_prod (fun _ => integrable_ilEnvelope η.value _ η.admissible hp)
  have hr := hi.restrict (s := {f : Fin N → ℝ | Antitone f})
  rw [← chamberVolume_map_x N] at hr
  have he := hr.comp_measurable (Tuple.measurable_x : Measurable (Tuple.x : Tuple N → Fin N → ℝ))
  apply he.mono' (measurable_ilWeight β η.value N).aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (ilWeight_nonneg β η.value x)]
  exact ilWeight_le_product β η.value hβ x

theorem ilUnnormalized_finite (β : ℝ) (hβ : 0 ≤ β) (η : ILParameter) (N : ℕ) :
    ilUnnormalized β η.value N univ < ∞ := by
  cases N with
  | zero => exact (ilUnnormalized_zero_mass β η.value).finite
  | succ N =>
    change ((chamberVolume (N + 1)).withDensity
      (fun x => ENNReal.ofReal (ilWeight β η.value x))) univ < ∞
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall
      (ilWeight_nonneg β η.value))).mp
      (integrable_ilWeight β hβ η (N + 1) (Nat.succ_pos N)).hasFiniteIntegral

/-- The genuine inverse-Laguerre normalization theorem, including N=0. -/
theorem ilUnnormalized_mass (β : ℝ) (hβ : 0 ≤ β) (η : ILParameter) (N : ℕ) :
    FinitePositiveMass (ilUnnormalized β η.value N) :=
  ⟨ilUnnormalized_positive β η.value N, ilUnnormalized_finite β hβ η N⟩

noncomputable def inverseLaguerreRow (β : ℝ) (hβ : 0 ≤ β) (η : ILParameter) (N : ℕ) :
    ProbabilityMeasure (Tuple N) :=
  normalize (ilUnnormalized β η.value N) (ilUnnormalized_mass β hβ η N)

def InverseLaguerreConsistency (β : ℝ) (hβ : 0 < β) (η : ILParameter) : Prop :=
  Orbital.CoherentRows (β / 2) (div_pos hβ (by norm_num)) (inverseLaguerreRow β hβ.le η)

/-- No normalization premise remains in the supplied ensemble input. -/
theorem inverseLaguerreInput_of_consistent {β : ℝ} {hβ : 0 < β} {η : ILParameter}
    (hc : InverseLaguerreConsistency β hβ η) : InverseLaguerreInput β hβ η :=
  ⟨ilUnnormalized_mass β hβ.le η, hc⟩

/-- The old finite-input interface is now equivalent to consistency alone;
its mass field carries no remaining mathematical assumption. -/
theorem inverseLaguerreInput_iff_consistency (β : ℝ) (hβ : 0 < β) (η : ILParameter) :
    InverseLaguerreInput β hβ η ↔ InverseLaguerreConsistency β hβ η := by
  constructor
  · intro D
    exact D.consistent
  · exact inverseLaguerreInput_of_consistent (hβ := hβ)

end OV.Ensembles
