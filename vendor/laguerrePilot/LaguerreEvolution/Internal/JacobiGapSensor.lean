module

public import LaguerreEvolution.Internal.JacobiDriftRegularization
public import LaguerreEvolution.Internal.ClosedExitClockControl
public import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic

/-! Literal finite minimum gap sensor and actual regularized-drift agreement.
A positive dummy value includes empty and singleton particle systems. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

noncomputable def jacobiGapSensor (n : ℕ) (η : ℝ) (z : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun p : Option (Fin n × Fin n) =>
    match p with
    | none => 1
    | some (i,j) => if i=j then 1 else |z i-z j|-η)
lemma jacobiGapSensor_le_one (n : ℕ) (η : ℝ) (z : Fin n → ℝ) :
    jacobiGapSensor n η z ≤ 1 := by
  exact Finset.inf'_le _ (Finset.mem_univ (none : Option (Fin n × Fin n)))
lemma jacobiGapSensor_pos_iff (n : ℕ) (η : ℝ) (z : Fin n → ℝ) :
    0 < jacobiGapSensor n η z ↔ ∀ i j,i ≠ j → η < |z i-z j| := by
  rw [jacobiGapSensor,Finset.lt_inf'_iff]
  constructor
  · intro h i j hij
    have hh := h (some (i,j)) (Finset.mem_univ _)
    simpa only [ite_eq_right hij,sub_pos] using hh
  · intro h p _hp
    rcases p with _ | ⟨i,j⟩
    · norm_num
    · by_cases hij : i=j
      · simp only [ite_eq_left hij]; norm_num
      · simpa only [ite_eq_right hij,sub_pos] using h i j hij
lemma jacobiGapSensor_continuous (n : ℕ) (η : ℝ) : Continuous (jacobiGapSensor n η) := by
  unfold jacobiGapSensor
  apply Continuous.finset_inf'_apply
  rintro (_ | ⟨i,j⟩) _hp
  · exact continuous_const
  · by_cases hij : i=j
    · simpa only [ite_eq_left hij] using (continuous_const : Continuous (fun _ : Fin n → ℝ => (1 : ℝ)))
    · simp only [ite_eq_right hij]
      fun_prop
lemma jacobiGapSensor_eq_one_of_subsingleton (n : ℕ) [Subsingleton (Fin n)] (η : ℝ) (z : Fin n → ℝ) :
    jacobiGapSensor n η z=1 := by
  apply Finset.inf'_eq_of_forall
  rintro (_ | ⟨i,j⟩) _hp
  · rfl
  · exact ite_eq_left (Subsingleton.elim i j)
lemma jacobi_drift_cutoffs_eq_of_positive_gap_sensor
    (n : ℕ) (a b θ δ ε η : ℝ) (hδ : 0 < δ) (hε : 0 < ε)
    (hδη : δ ≤ η) (hεη : ε ≤ η) (z : Fin n → ℝ)
    (hz : z ∈ Icc (0 : Fin n → ℝ) 1) (hpos : 0 < jacobiGapSensor n η z) (i : Fin n) :
    jacobiDriftRegularization n a b θ δ z i=jacobiDriftRegularization n a b θ ε z i := by
  have hg := (jacobiGapSensor_pos_iff n η z).mp hpos
  rw [jacobiDriftRegularization_eq_source n a b θ δ hδ z hz
    (fun j k hjk => hδη.trans (hg j k hjk).le),
    jacobiDriftRegularization_eq_source n a b θ ε hε z hz
    (fun j k hjk => hεη.trans (hg j k hjk).le)]
lemma jacobi_common_gap_sensor_stronglyAdapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (n : ℕ) (η : ℝ) (X Y : ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y) :
    StronglyAdapted ℱ (fun t ω => min (jacobiGapSensor n η (X t ω)) (jacobiGapSensor n η (Y t ω))) := by
  intro t
  exact continuous_min.comp_stronglyMeasurable
    (((jacobiGapSensor_continuous n η).comp_stronglyMeasurable (hXa t)).prodMk
      ((jacobiGapSensor_continuous n η).comp_stronglyMeasurable (hYa t)))
lemma jacobi_common_gap_sensor_continuous_paths {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (n : ℕ) (η : ℝ) (X Y : ℝ≥0 → Ω → Fin n → ℝ)
    (hXc : ∀ᵐ ω ∂P,Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P,Continuous (fun t => Y t ω)) :
    ∀ᵐ ω ∂P,Continuous (fun t => min (jacobiGapSensor n η (X t ω)) (jacobiGapSensor n η (Y t ω))) := by
  filter_upwards [hXc,hYc] with ω hx hy
  exact ((jacobiGapSensor_continuous n η).comp hx).min ((jacobiGapSensor_continuous n η).comp hy)

end LaguerreGeneral.Internal
