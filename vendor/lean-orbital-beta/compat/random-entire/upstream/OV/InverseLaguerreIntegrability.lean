module

public import OV.InverseGammaIntegrability
public import OV.VandermondeBound

/-! # Integrable coordinate envelope for inverse-Laguerre weights -/

@[expose] public section

open MeasureTheory Set Finset

namespace OV.Ensembles

noncomputable def ilEnvelope (η p x : ℝ) : ℝ :=
  if 0 < x then x ^ (-(η + p) - 2) * Real.exp (-2 / x) * (1 + x) ^ p else 0

theorem measurable_ilEnvelope (η p : ℝ) : Measurable (ilEnvelope η p) := by
  unfold ilEnvelope
  apply Measurable.ite (measurableSet_lt measurable_const measurable_id) _ measurable_const
  fun_prop

theorem ilEnvelope_nonneg (η p x : ℝ) : 0 ≤ ilEnvelope η p x := by
  unfold ilEnvelope
  split_ifs with hx
  · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hx.le _) (Real.exp_pos _).le)
      (Real.rpow_nonneg (by linarith) _)
  · exact le_rfl

theorem ilEnvelope_le (η p x : ℝ) (hp : 0 ≤ p) (hx : 0 < x) :
    ilEnvelope η p x ≤ (2 : ℝ) ^ p *
      (inverseGammaWeight (η + p) x + inverseGammaWeight η x) := by
  rw [ilEnvelope, ite_eq_left hx]
  have hc : x ^ (-(η + p) - 2) * x ^ p = x ^ (-η - 2) := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  calc
    _ ≤ (x ^ (-(η + p) - 2) * Real.exp (-2 / x)) * ((2 : ℝ) ^ p * (1 + x ^ p)) :=
      mul_le_mul_of_nonneg_left (one_add_rpow_le x p hx.le hp)
        (mul_nonneg (Real.rpow_nonneg hx.le _) (Real.exp_pos _).le)
    _ = (2 : ℝ) ^ p * (x ^ (-(η + p) - 2) * Real.exp (-2 / x) +
        (x ^ (-(η + p) - 2) * x ^ p) * Real.exp (-2 / x)) := by ring
    _ = _ := by rw [hc]; rfl

theorem integrable_ilEnvelope (η p : ℝ) (hη : -1 < η) (hp : 0 ≤ p) :
    Integrable (ilEnvelope η p) (volume : Measure ℝ) := by
  have hion : IntegrableOn (fun x : ℝ => (2 : ℝ) ^ p *
      (inverseGammaWeight (η + p) x + inverseGammaWeight η x)) (Ioi 0) :=
    ((integrableOn_inverseGammaWeight (η + p) (by linarith)).add
      (integrableOn_inverseGammaWeight η hη)).const_mul ((2 : ℝ) ^ p)
  have hi := hion.integrable_indicator measurableSet_Ioi
  apply hi.mono' (measurable_ilEnvelope η p).aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (ilEnvelope_nonneg η p x)]
  by_cases hx : 0 < x
  · rw [Set.indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx)]
    exact ilEnvelope_le η p x hp hx
  · rw [ilEnvelope, ite_eq_right hx, Set.indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx)]

/-- The product envelope has the sharp tail power -eta-2; no additional
restriction on eta is introduced as N or beta grows. -/
theorem ilWeight_le_product {N : ℕ} (β η : ℝ) (hβ : 0 ≤ β) (x : Tuple N) :
    ilWeight β η x ≤ ∏ i, ilEnvelope η (β * ((N : ℝ) - 1)) (x.x i) := by
  by_cases hx : ∀ i, 0 < x.x i
  · rw [ilWeight, ite_eq_left hx]
    calc
      _ ≤ (∏ i, (x.x i) ^ (-η - β * ((N : ℝ) - 1) - 2) * Real.exp (-2 / x.x i)) *
          ∏ i, (1 + |x.x i|) ^ (β * ((N : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left (vandermondePower_le_one_add_abs β hβ x.x)
          (Finset.prod_nonneg (fun i _ => mul_nonneg (Real.rpow_nonneg (hx i).le _)
            (Real.exp_pos _).le))
      _ = _ := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro i _
        rw [abs_of_pos (hx i), ilEnvelope, ite_eq_left (hx i)]
        congr 3
        ring
  · rw [ilWeight_eq_zero_of_not_pos β η x hx]
    exact Finset.prod_nonneg (fun i _ => ilEnvelope_nonneg _ _ _)

end OV.Ensembles
