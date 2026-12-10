module

public import OV.EnsembleNormalization
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Positive total mass of both ensemble densities

A positive-volume rectangular box lies strictly inside the positive decreasing
chamber. Every factor of either density is positive there. No normalization
or consistency input is used.
-/

@[expose] public section

open MeasureTheory Finset Set
open scoped ENNReal

namespace OV.Ensembles

def orderedBox (N : ℕ) : Set (Fin N → ℝ) :=
  Set.pi univ (fun i => Ioo (2 * ((N : ℝ) - (i : ℝ))) (2 * ((N : ℝ) - (i : ℝ)) + 1))

theorem volume_orderedBox (N : ℕ) : volume (orderedBox N) = 1 := by
  unfold orderedBox
  rw [Real.volume_pi_Ioo]
  simp

theorem orderedBox_strictAnti {N : ℕ} {x : Fin N → ℝ} (hx : x ∈ orderedBox N) :
    StrictAnti x := by
  intro i j hij
  have hi := (Set.mem_pi.mp hx) i (Set.mem_univ i)
  have hj := (Set.mem_pi.mp hx) j (Set.mem_univ j)
  have hij' : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (show i.val + 1 ≤ j.val by omega)
  linarith [hi.1, hj.2]

theorem orderedBox_positive {N : ℕ} {x : Fin N → ℝ} (hx : x ∈ orderedBox N) :
    ∀ i, 0 < x i := by
  intro i
  have hi := (Set.mem_pi.mp hx) i (Set.mem_univ i)
  have hin : (i : ℝ) < (N : ℝ) := by exact_mod_cast i.isLt
  linarith [hi.1]

/-- Positivity on the strictly ordered positive chamber already suffices for
positive raw mass. The positive box also handles N=0 without a special case. -/
theorem positive_mass_of_ordered_positive {N : ℕ} (w : Tuple N → ℝ) (hw : Measurable w)
    (hp : ∀ x, StrictAnti x.x → (∀ i, 0 < x.x i) → 0 < w x) :
    0 < ((chamberVolume N).withDensity (fun x => ENNReal.ofReal (w x))) univ := by
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  apply (lintegral_pos_iff_support hw.ennreal_ofReal).mpr
  change 0 < ((volume : Measure (Fin N → ℝ)).comap Tuple.x)
    (Function.support (fun x => ENNReal.ofReal (w x)))
  rw [(Tuple.isClosedEmbedding_x N).measurableEmbedding.comap_apply]
  have hs : orderedBox N ⊆ Tuple.x '' Function.support (fun x => ENNReal.ofReal (w x)) := by
    intro f hf
    let x : Tuple N := ⟨f, (orderedBox_strictAnti hf).antitone⟩
    refine ⟨x, ?_, rfl⟩
    exact (ENNReal.ofReal_pos.mpr (hp x (orderedBox_strictAnti hf) (orderedBox_positive hf))).ne'
  exact lt_of_lt_of_le (by rw [volume_orderedBox]; exact zero_lt_one) (measure_mono hs)

theorem vandermondePower_pos {N : ℕ} (β : ℝ) (x : Fin N → ℝ) (hx : StrictAnti x) :
    0 < vandermondePower β x := by
  apply Finset.prod_pos
  intro p hp
  have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  exact Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr (ne_of_gt (hx hlt)))) β

theorem hpUnnormalized_positive (β : ℝ) (s : ℂ) (N : ℕ) :
    0 < hpUnnormalized β s N univ := by
  apply positive_mass_of_ordered_positive _ (measurable_hpWeight β s N)
  intro x hx _
  exact mul_pos (Finset.prod_pos (fun i _ => hpOneBody_pos β s N (x.x i)))
    (vandermondePower_pos β x.x hx)

theorem ilUnnormalized_positive (β η : ℝ) (N : ℕ) :
    0 < ilUnnormalized β η N univ := by
  apply positive_mass_of_ordered_positive _ (measurable_ilWeight β η N)
  intro x hx hpos
  rw [ilWeight, ite_eq_left hpos]
  exact mul_pos (Finset.prod_pos (fun i _ =>
    mul_pos (Real.rpow_pos_of_pos (hpos i) _) (Real.exp_pos _)))
    (vandermondePower_pos β x.x hx)

end OV.Ensembles
