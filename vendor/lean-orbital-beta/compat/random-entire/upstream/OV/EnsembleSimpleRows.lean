module

public import OV.HuaPickrellNormalization
public import OV.InverseLaguerreNormalization
public import OV.InterlacingCharts

/-! # The strict-top-row density formula suffices for both ensemble laws

For beta>0 the actual Vandermonde weight vanishes at every collision. Thus
the normalized row laws are concentrated on simple decreasing tuples. No
simple-spectrum assumption is added to either ensemble definition.
-/

@[expose] public section

open MeasureTheory Finset

namespace OV.Ensembles

theorem vandermondePower_eq_zero_of_collision {N : ℕ} (β : ℝ) (hβ : 0 < β)
    (x : Fin N → ℝ) {i j : Fin N} (hij : i < j) (he : x i = x j) :
    vandermondePower β x = 0 := by
  apply Finset.prod_eq_zero (i := (i, j))
  · simp [indexPairs, hij]
  · simp [he, Real.zero_rpow hβ.ne']

theorem strictAnti_of_vandermondePower_ne_zero {N : ℕ} (β : ℝ) (hβ : 0 < β)
    (x : Tuple N) (hx : vandermondePower β x.x ≠ 0) : StrictAnti x.x := by
  intro i j hij
  have hle := x.ordered hij.le
  apply lt_of_le_of_ne hle
  intro he
  exact hx (vandermondePower_eq_zero_of_collision β hβ x.x hij he.symm)

theorem hpUnnormalized_ae_strictAnti (β : ℝ) (hβ : 0 < β) (s : ℂ) (N : ℕ) :
    ∀ᵐ x ∂hpUnnormalized β s N, StrictAnti x.x := by
  apply (ae_withDensity_iff (measurable_hpWeight β s N).ennreal_ofReal).mpr
  filter_upwards [] with x hx
  apply strictAnti_of_vandermondePower_ne_zero β hβ x
  intro he
  apply hx
  simp only [hpWeight, he, mul_zero, ENNReal.ofReal_zero]

theorem ilUnnormalized_ae_strictAnti (β : ℝ) (hβ : 0 < β) (η : ℝ) (N : ℕ) :
    ∀ᵐ x ∂ilUnnormalized β η N, StrictAnti x.x := by
  apply (ae_withDensity_iff (measurable_ilWeight β η N).ennreal_ofReal).mpr
  filter_upwards [] with x hx
  apply strictAnti_of_vandermondePower_ne_zero β hβ x
  intro he
  apply hx
  simp only [ilWeight, he, mul_zero, ite_self, ENNReal.ofReal_zero]

theorem huaPickrellRow_ae_strictAnti (β : ℝ) (hβ : 0 < β) (s : HPParameter) (N : ℕ) :
    ∀ᵐ x ∂(huaPickrellRow β hβ.le s N : Measure (Tuple N)), StrictAnti x.x :=
  Measure.ae_smul_measure (hpUnnormalized_ae_strictAnti β hβ s.value N) _

theorem inverseLaguerreRow_ae_strictAnti (β : ℝ) (hβ : 0 < β) (η : ILParameter) (N : ℕ) :
    ∀ᵐ x ∂(inverseLaguerreRow β hβ.le η N : Measure (Tuple N)), StrictAnti x.x :=
  Measure.ae_smul_measure (ilUnnormalized_ae_strictAnti β hβ η.value N) _

end OV.Ensembles
