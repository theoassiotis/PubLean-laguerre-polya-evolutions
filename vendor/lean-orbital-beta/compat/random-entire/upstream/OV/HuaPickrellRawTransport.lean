module

public import OV.HuaPickrellAdjacentIntegral

/-! # Hua–Pickrell density transport, including repeated lower roots -/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

namespace OV.Ensembles

open OV.Orbital

noncomputable def hpRawWeight {N : ℕ} (β : ℝ) (s : ℂ) (y : Fin N → ℝ) : ℝ :=
  (∏ j, hpOneBody β s N (y j)) * vandermondePower β y

theorem hpRawWeight_tuple {N : ℕ} (β : ℝ) (s : ℂ) (y : Tuple N) :
    hpRawWeight β s y.x = hpWeight β s y := rfl

theorem measurable_hpRawWeight (β : ℝ) (s : ℂ) (N : ℕ) : Measurable (@hpRawWeight N β s) :=
  (Finset.measurable_prod _ (fun j _ => (measurable_hpOneBody β s N).comp (measurable_pi_apply j))).mul
    (measurable_vandermondePower β N)

theorem hpUnnormalized_map_x (β : ℝ) (s : ℂ) (N : ℕ) :
    (hpUnnormalized β s N).map Tuple.x =
      ((volume : Measure (Fin N → ℝ)).restrict {y | Antitone y}).withDensity
        (fun y => ENNReal.ofReal (hpRawWeight β s y)) := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf Tuple.measurable_x]
  change (∫⁻ y, f y.x ∂(chamberVolume N).withDensity (fun y => ENNReal.ofReal (hpWeight β s y))) = _
  have hfx : Measurable (fun y : Tuple N => f y.x) := hf.comp Tuple.measurable_x
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_hpWeight β s N).ennreal_ofReal hfx,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_hpRawWeight β s N).ennreal_ofReal hf]
  exact lintegral_chamberVolume_raw N (fun y => ENNReal.ofReal (hpRawWeight β s y) * f y)

theorem huaPickrell_adjacent_integral_all {N : ℕ} (β : ℝ) (hβ : 0 < β)
    (s : HPParameter) (x : Tuple N) :
    ∫⁻ y in UpperGapCoordinates x, ENNReal.ofReal (hpAdjacentIntegrand β s.value x y) =
      hpAdjacentConstant β s.value N * ENNReal.ofReal (hpWeight β s.value x) := by
  by_cases hx : StrictAnti x.x
  · exact huaPickrell_adjacent_integral β hβ s x hx
  have hempty : UpperGapCoordinates x = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro y hy
    exact hx (show StrictInterlaces x (upperGapTuple x y hy) from hy).strictAnti
  have hv : vandermondePower β x.x = 0 := by
    by_contra hn
    exact hx (strictAnti_of_vandermondePower_ne_zero β hβ x hn)
  have hw : hpWeight β s.value x = 0 := by simp only [hpWeight, hv, mul_zero]
  rw [hempty, setLIntegral_empty, hw, ENNReal.ofReal_zero, mul_zero]

theorem lintegral_openInterlacingDensity_hp {N : ℕ} (β : ℝ) (hβ : 0 < β)
    (s : HPParameter) (x : Tuple N) :
    ∫⁻ y, openInterlacingDensity (β / 2) y x.x ∂hpUnnormalized β s.value (N + 1) =
      hpAdjacentConstant β s.value N * ENNReal.ofReal (hpWeight β s.value x) := by
  have hd : Measurable (fun y : Tuple (N + 1) => openInterlacingDensity (β / 2) y x.x) :=
    (measurable_openInterlacingDensity N (β / 2)).comp measurable_prodMk_right
  change (∫⁻ y, openInterlacingDensity (β / 2) y x.x
    ∂(chamberVolume (N + 1)).withDensity (fun y => ENNReal.ofReal (hpWeight β s.value y))) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_hpWeight β s.value (N + 1)).ennreal_ofReal hd]
  have he : (∫⁻ y, ENNReal.ofReal (hpWeight β s.value y) * openInterlacingDensity (β / 2) y x.x
      ∂chamberVolume (N + 1)) =
      ∫⁻ y in UpperGapCoordinates x, ENNReal.ofReal (hpAdjacentIntegrand β s.value x y) := by
    have hraw (y : Tuple (N + 1)) :
        ENNReal.ofReal (hpWeight β s.value y) * openInterlacingDensity (β / 2) y x.x =
        ENNReal.ofReal (hpRawWeight β s.value y.x) *
          (UpperGapCoordinates x).indicator
            (fun u => ENNReal.ofReal (dixonAndersonDensityReal (β / 2) u x.x)) y.x := rfl
    simp_rw [hraw]
    rw [lintegral_chamberVolume_raw (N + 1) (fun y => ENNReal.ofReal (hpRawWeight β s.value y) *
      (UpperGapCoordinates x).indicator
        (fun u => ENNReal.ofReal (dixonAndersonDensityReal (β / 2) u x.x)) y),
      ← lintegral_indicator isClosed_antitone.measurableSet,
      ← lintegral_indicator (isOpen_upperGapCoordinates x).measurableSet]
    apply lintegral_congr
    intro y
    by_cases hg : y ∈ UpperGapCoordinates x
    · have ha : Antitone y := (upperGapTuple x y hg).ordered
      simp only [Set.indicator_of_mem (show y ∈ {f : Fin (N + 1) → ℝ | Antitone f} from ha), Set.indicator_of_mem hg]
      rw [hpAdjacentIntegrand_eq_weight_density β s.value x y hg,
        ENNReal.ofReal_mul (hpWeight_nonneg β s.value (upperGapTuple x y hg))]
      rfl
    · by_cases ha : Antitone y
      · simp only [Set.indicator_of_mem (show y ∈ {f : Fin (N + 1) → ℝ | Antitone f} from ha), Set.indicator_of_notMem hg, mul_zero]
      · simp only [Set.indicator_of_notMem (show y ∉ {f : Fin (N + 1) → ℝ | Antitone f} from ha), Set.indicator_of_notMem hg]
  change (∫⁻ y, ENNReal.ofReal (hpWeight β s.value y) * openInterlacingDensity (β / 2) y x.x
    ∂chamberVolume (N + 1)) = _
  rw [he]
  exact huaPickrell_adjacent_integral_all β hβ s x

end OV.Ensembles
