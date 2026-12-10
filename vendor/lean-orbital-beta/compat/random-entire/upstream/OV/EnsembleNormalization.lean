module

public import OV.EnsembleLaws

/-! # The harmless empty level and the exact finite-dimensional input

The papers start at N=1, whereas the projective construction has an empty
zeroth row. Its raw mass is proved to be one for both ensembles.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace OV.Ensembles

theorem chamberVolume_zero_univ : chamberVolume 0 univ = 1 := by
  change ((volume : Measure (Fin 0 → ℝ)).comap Tuple.x) univ = 1
  rw [(Tuple.isClosedEmbedding_x 0).measurableEmbedding.comap_apply]
  have hr : (Tuple.x : Tuple 0 → Fin 0 → ℝ) '' univ = univ := by
    rw [image_univ, Tuple.range_x]
    ext f
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    intro i
    exact Fin.elim0 i
  rw [hr, Measure.volume_pi_eq_dirac (fun i : Fin 0 => Fin.elim0 i), measure_univ]

theorem hpUnnormalized_zero (β : ℝ) (s : ℂ) : hpUnnormalized β s 0 = chamberVolume 0 := by
  unfold hpUnnormalized
  have he : (fun x : Tuple 0 => ENNReal.ofReal (hpWeight β s x)) = fun _ => 1 := by
    funext x
    simp [hpWeight, vandermondePower, indexPairs]
  rw [he]
  exact withDensity_one

theorem ilUnnormalized_zero (β η : ℝ) : ilUnnormalized β η 0 = chamberVolume 0 := by
  unfold ilUnnormalized
  have he : (fun x : Tuple 0 => ENNReal.ofReal (ilWeight β η x)) = fun _ => 1 := by
    funext x
    simp [ilWeight, vandermondePower, indexPairs]
  rw [he]
  exact withDensity_one

theorem hpUnnormalized_zero_mass (β : ℝ) (s : ℂ) :
    FinitePositiveMass (hpUnnormalized β s 0) := by
  constructor <;> rw [hpUnnormalized_zero, chamberVolume_zero_univ] <;> norm_num

theorem ilUnnormalized_zero_mass (β η : ℝ) :
    FinitePositiveMass (ilUnnormalized β η 0) := by
  constructor <;> rw [ilUnnormalized_zero, chamberVolume_zero_univ] <;> norm_num

/-- An adapter from the papers' N>=1 normalization assertions; N=0 requires
no extra source hypothesis. -/
theorem hp_mass_all {β : ℝ} {s : ℂ}
    (h : ∀ N, 0 < N → FinitePositiveMass (hpUnnormalized β s N)) :
    ∀ N, FinitePositiveMass (hpUnnormalized β s N)
  | 0 => hpUnnormalized_zero_mass β s
  | N + 1 => h (N + 1) (Nat.succ_pos N)

theorem il_mass_all {β η : ℝ}
    (h : ∀ N, 0 < N → FinitePositiveMass (ilUnnormalized β η N)) :
    ∀ N, FinitePositiveMass (ilUnnormalized β η N)
  | 0 => ilUnnormalized_zero_mass β η
  | N + 1 => h (N + 1) (Nat.succ_pos N)

end OV.Ensembles
