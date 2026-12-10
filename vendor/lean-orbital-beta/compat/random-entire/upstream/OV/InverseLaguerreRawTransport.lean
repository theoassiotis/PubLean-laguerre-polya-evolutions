module

public import OV.InterlacingDensityComposition

/-! # Raw-coordinate transport of the inverse-Laguerre row density -/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

namespace OV.Ensembles

open OV.Orbital

/-- The existing IL weight extended to arbitrary raw coordinates. -/
noncomputable def ilRawWeight {N : ℕ} (β η : ℝ) (y : Fin N → ℝ) : ℝ :=
  if ∀ j, 0 < y j then
    (∏ j, y j ^ (-η - β * ((N : ℝ) - 1) - 2) * Real.exp (-2 / y j)) *
      vandermondePower β y
  else 0

theorem ilRawWeight_tuple {N : ℕ} (β η : ℝ) (y : Tuple N) :
    ilRawWeight β η y.x = ilWeight β η y := rfl

theorem measurable_ilRawWeight (β η : ℝ) (N : ℕ) : Measurable (@ilRawWeight N β η) := by
  have hs : MeasurableSet {y : Fin N → ℝ | ∀ j, 0 < y j} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter (fun j => measurableSet_lt measurable_const (measurable_pi_apply j))
  apply Measurable.ite hs _ measurable_const
  exact (Finset.measurable_prod _ (fun j _ => by fun_prop)).mul (measurable_vandermondePower β N)

theorem lintegral_chamberVolume_raw (N : ℕ) (g : (Fin N → ℝ) → ℝ≥0∞) :
    ∫⁻ y, g y.x ∂chamberVolume N = ∫⁻ y in {y : Fin N → ℝ | Antitone y}, g y := by
  rw [← (Tuple.isClosedEmbedding_x N).measurableEmbedding.lintegral_map g, chamberVolume_map_x]

theorem ilUnnormalized_map_x (β η : ℝ) (N : ℕ) :
    (ilUnnormalized β η N).map Tuple.x =
      ((volume : Measure (Fin N → ℝ)).restrict {y | Antitone y}).withDensity
        (fun y => ENNReal.ofReal (ilRawWeight β η y)) := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf Tuple.measurable_x]
  change (∫⁻ y, f y.x ∂(chamberVolume N).withDensity (fun y => ENNReal.ofReal (ilWeight β η y))) = _
  have hfx : Measurable (fun y : Tuple N => f y.x) := hf.comp Tuple.measurable_x
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_ilWeight β η N).ennreal_ofReal hfx,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_ilRawWeight β η N).ennreal_ofReal hf]
  exact lintegral_chamberVolume_raw N (fun y => ENNReal.ofReal (ilRawWeight β η y) * f y)

/-- Open interlacing forces a simple lower row. Thus the pointwise integral
extends to repeated roots by an empty domain and a vanishing Vandermonde. -/
theorem inverseLaguerre_adjacent_integral_all {N : ℕ} (β : ℝ) (hβ : 0 < β)
    (η : ILParameter) (x : Tuple N) :
    ∫⁻ y in PositiveUpperGapCoordinates x, ENNReal.ofReal (ilAdjacentIntegrand β η.value x y) =
      ENNReal.ofReal (ilAdjacentConstant β η.value N * ilWeight β η.value x) := by
  by_cases hx : StrictAnti x.x ∧ ∀ i, 0 < x.x i
  · exact inverseLaguerre_adjacent_integral β hβ η x hx.1 hx.2
  have hempty : PositiveUpperGapCoordinates x = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro y hy
    apply hx
    exact ⟨(show StrictInterlaces x (upperGapTuple x y hy.1) from hy.1).strictAnti,
      fun i => (hy.2 i.succ).trans (hy.1 i).2⟩
  have hw : ilWeight β η.value x = 0 := by
    by_cases hp : ∀ i, 0 < x.x i
    · have hv : vandermondePower β x.x = 0 := by
        by_contra hn
        exact hx ⟨strictAnti_of_vandermondePower_ne_zero β hβ x hn, hp⟩
      simp only [ilWeight, ite_eq_left hp, hv, mul_zero]
    · exact ilWeight_eq_zero_of_not_pos β η.value x hp
  rw [hempty, setLIntegral_empty, hw, mul_zero, ENNReal.ofReal_zero]

/-- Fixed-lower-row kernel density integrated against the actual raw top law. -/
theorem lintegral_openInterlacingDensity_il {N : ℕ} (β : ℝ) (hβ : 0 < β)
    (η : ILParameter) (x : Tuple N) :
    ∫⁻ y, openInterlacingDensity (β / 2) y x.x ∂ilUnnormalized β η.value (N + 1) =
      ENNReal.ofReal (ilAdjacentConstant β η.value N * ilWeight β η.value x) := by
  have hd : Measurable (fun y : Tuple (N + 1) => openInterlacingDensity (β / 2) y x.x) :=
    (measurable_openInterlacingDensity N (β / 2)).comp measurable_prodMk_right
  change (∫⁻ y, openInterlacingDensity (β / 2) y x.x
    ∂(chamberVolume (N + 1)).withDensity (fun y => ENNReal.ofReal (ilWeight β η.value y))) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_ilWeight β η.value (N + 1)).ennreal_ofReal hd]
  have he : (∫⁻ y, ENNReal.ofReal (ilWeight β η.value y) * openInterlacingDensity (β / 2) y x.x
      ∂chamberVolume (N + 1)) =
      ∫⁻ y in PositiveUpperGapCoordinates x, ENNReal.ofReal (ilAdjacentIntegrand β η.value x y) := by
    have hraw (y : Tuple (N + 1)) :
        ENNReal.ofReal (ilWeight β η.value y) * openInterlacingDensity (β / 2) y x.x =
        ENNReal.ofReal (ilRawWeight β η.value y.x) *
          (UpperGapCoordinates x).indicator
            (fun u => ENNReal.ofReal (dixonAndersonDensityReal (β / 2) u x.x)) y.x := by
      rfl
    simp_rw [hraw]
    rw [lintegral_chamberVolume_raw (N + 1) (fun y => ENNReal.ofReal (ilRawWeight β η.value y) *
      (UpperGapCoordinates x).indicator
        (fun u => ENNReal.ofReal (dixonAndersonDensityReal (β / 2) u x.x)) y),
      ← lintegral_indicator isClosed_antitone.measurableSet,
      ← lintegral_indicator (isOpen_positiveUpperGapCoordinates x).measurableSet]
    apply lintegral_congr
    intro y
    by_cases hg : y ∈ UpperGapCoordinates x
    · have ha : Antitone y := (upperGapTuple x y hg).ordered
      by_cases hp : ∀ j, 0 < y j
      · have hpg : y ∈ PositiveUpperGapCoordinates x := ⟨hg, hp⟩
        rw [Set.indicator_of_mem ha, Set.indicator_of_mem hg, Set.indicator_of_mem hpg]
        rw [ilAdjacentIntegrand_eq_weight_density β η.value x y hpg,
          ENNReal.ofReal_mul (ilWeight_nonneg β η.value (upperGapTuple x y hg))]
        rfl
      · have hpg : y ∉ PositiveUpperGapCoordinates x := fun h => hp h.2
        rw [Set.indicator_of_mem ha, Set.indicator_of_mem hg, Set.indicator_of_notMem hpg,
          ilRawWeight, ite_eq_right hp, ENNReal.ofReal_zero, zero_mul]
    · have hpg : y ∉ PositiveUpperGapCoordinates x := fun h => hg h.1
      rw [Set.indicator_of_notMem hpg]
      by_cases ha : Antitone y
      · rw [Set.indicator_of_mem ha, Set.indicator_of_notMem hg, mul_zero]
      · rw [Set.indicator_of_notMem ha]
  change (∫⁻ y, ENNReal.ofReal (ilWeight β η.value y) * openInterlacingDensity (β / 2) y x.x
    ∂chamberVolume (N + 1)) = _
  rw [he]
  exact inverseLaguerre_adjacent_integral_all β hβ η x

end OV.Ensembles
