module

public import OrbitalBeta.Foundations.DirichletGammaCharacteristicApproximation
public import OrbitalBeta.Foundations.IndependentSeriesL4

/-! A common independent-Gamma coupling controls characteristic functions
by the difference of means and the squared distance of coefficient vectors.
No independence is asserted between the two coupled linear combinations. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace OrbitalBeta.Foundations
open Draft
variable {ι : Type*} [Fintype ι]

def gammaCoordinateIndex (i : ι) : ℕ := (Fintype.equivFin ι i).val

theorem gammaCoordinateIndex_injective : Function.Injective (gammaCoordinateIndex (ι := ι)) :=
  Fin.val_injective.comp (Fintype.equivFin ι).injective

theorem measurable_normalizedGammaCoordinate (t : PositiveTheta) (k : ℕ) :
    Measurable (fun g : ℕ → ℝ => g k/t.val) :=
  (show Measurable (fun g : ℕ → ℝ => g k) from measurable_pi_apply k).div_const t.val

theorem gammaTraceNoise_map_normalized_eval (t : PositiveTheta) (k : ℕ) :
    (gammaTraceNoise t).map (fun g => g k/t.val) = gammaMeasure t.val t.val := by
  rw [show (fun g : ℕ → ℝ => g k/t.val) = (fun y : ℝ => y/t.val) ∘ (fun g => g k) from rfl,
    ← Measure.map_map (g := fun y : ℝ => y/t.val) (f := fun g : ℕ → ℝ => g k)
      (measurable_id.div_const t.val) (measurable_pi_apply k),
    gammaTraceNoise_map_eval, gammaMeasure_rateOne_div]

theorem integral_normalizedGammaCoordinate (t : PositiveTheta) (k : ℕ)
    (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ g, f (g k/t.val) ∂gammaTraceNoise t) = ∫ x, f x ∂gammaMeasure t.val t.val := by
  rw [← integral_map (μ := gammaTraceNoise t) (φ := fun g : ℕ → ℝ => g k/t.val)
    (f := f) (measurable_normalizedGammaCoordinate t k).aemeasurable hf.aestronglyMeasurable,
    gammaTraceNoise_map_normalized_eval]

def gammaCoefficientTrace (t : PositiveTheta) (c : ι → ℝ) (g : ℕ → ℝ) : ℝ :=
  ∑ i, c i*(g (gammaCoordinateIndex i)/t.val)

theorem measurable_gammaCoefficientTrace (t : PositiveTheta) (c : ι → ℝ) :
    Measurable (gammaCoefficientTrace t c) :=
  Finset.measurable_fun_sum _ (fun i _ => measurable_const.mul
    (measurable_normalizedGammaCoordinate t (gammaCoordinateIndex i)))

theorem memLp_two_gammaCoefficientTrace (t : PositiveTheta) (c : ι → ℝ) :
    MemLp (gammaCoefficientTrace t c) 2 (gammaTraceNoise t) := by
  apply memLp_finsetSum
  intro i _
  have h : MemLp id 2 ((gammaTraceNoise t).map
      (fun g => g (gammaCoordinateIndex i)/t.val)) := by
    rw [gammaTraceNoise_map_normalized_eval]
    exact memLp_two_id_gammaMeasure t.property t.property
  exact (h.comp_of_map (measurable_normalizedGammaCoordinate t _).aemeasurable).const_mul _

theorem integral_gammaCoefficientTrace (t : PositiveTheta) (c : ι → ℝ) :
    (∫ g, gammaCoefficientTrace t c g ∂gammaTraceNoise t) = ∑ i, c i := by
  unfold gammaCoefficientTrace
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_const_mul]
    have h : (∫ g, g (gammaCoordinateIndex i)/t.val ∂gammaTraceNoise t) = 1 := by
      rw [integral_normalizedGammaCoordinate t _ (fun y => y) measurable_id]
      exact integral_id_normalized_gammaMeasure t.property
    rw [h, mul_one]
  · intro i _
    have h : Integrable id ((gammaTraceNoise t).map
        (fun g => g (gammaCoordinateIndex i)/t.val)) := by
      rw [gammaTraceNoise_map_normalized_eval]
      exact integrable_id_gammaMeasure t.property t.property
    exact ((integrable_map_measure measurable_id.aestronglyMeasurable
      (measurable_normalizedGammaCoordinate t _).aemeasurable).mp h).const_mul _

theorem integral_gammaCoefficientTrace_centered_sq (t : PositiveTheta) (c : ι → ℝ) :
    (∫ g, (gammaCoefficientTrace t c g - ∑ i, c i)^2 ∂gammaTraceNoise t) =
      (∑ i, (c i)^2)/t.val := by
  let X : ι → (ℕ → ℝ) → ℝ := fun i g => c i*(g (gammaCoordinateIndex i)/t.val-1)
  have hLp (i : ι) : MemLp (X i) 2 (gammaTraceNoise t) := by
    have h : MemLp (fun y : ℝ => y-1) 2 ((gammaTraceNoise t).map
        (fun g => g (gammaCoordinateIndex i)/t.val)) := by
      rw [gammaTraceNoise_map_normalized_eval]
      exact memLp_two_sub_one_gammaMeasure t.property t.property
    exact (h.comp_of_map (measurable_normalizedGammaCoordinate t _).aemeasurable).const_mul _
  have hm (i : ι) : (∫ g, X i g ∂gammaTraceNoise t) = 0 := by
    dsimp only [X]
    rw [integral_const_mul]
    have h : (∫ g, (g (gammaCoordinateIndex i)/t.val-1) ∂gammaTraceNoise t) = 0 := by
      rw [integral_normalizedGammaCoordinate t _ (fun y => y-1) (by fun_prop)]
      exact integral_sub_one_normalized_gammaMeasure t.property
    rw [h, mul_zero]
  have hs (i : ι) : (∫ g, (X i g)^2 ∂gammaTraceNoise t) = (c i)^2/t.val := by
    dsimp only [X]
    simp_rw [mul_pow]
    rw [integral_const_mul]
    have h : (∫ g, (g (gammaCoordinateIndex i)/t.val-1)^2 ∂gammaTraceNoise t) = 1/t.val := by
      rw [integral_normalizedGammaCoordinate t _ (fun y => (y-1)^2) (by fun_prop)]
      exact integral_sub_one_sq_normalized_gammaMeasure t.property
    rw [h]; ring
  have hind : iIndepFun X (gammaTraceNoise t) :=
    ((gammaTraceNoise_iIndepFun t).precomp gammaCoordinateIndex_injective).comp
      (fun i x => c i*(x/t.val-1)) (fun _ => by fun_prop)
  have he (g : ℕ → ℝ) : gammaCoefficientTrace t c g - ∑ i, c i = ∑ i, X i g := by
    simp only [gammaCoefficientTrace, X, mul_sub, mul_one, Finset.sum_sub_distrib]
  simp_rw [he]
  rw [integral_sq_finset_sum_of_independent_centered_index hLp hm hind]
  simp only [hs, Finset.sum_div]

theorem integral_gammaCoefficientTrace_sq (t : PositiveTheta) (c : ι → ℝ) :
    (∫ g, (gammaCoefficientTrace t c g)^2 ∂gammaTraceNoise t) =
      (∑ i, c i)^2 + (∑ i, (c i)^2)/t.val := by
  have hLp := memLp_two_gammaCoefficientTrace t c
  have hc := integral_gammaCoefficientTrace_centered_sq t c
  rw [← integral_gammaCoefficientTrace t c, ← variance_eq_integral hLp.aemeasurable] at hc
  rw [variance_eq_sub hLp, integral_gammaCoefficientTrace] at hc
  simp only [Pi.pow_apply] at hc
  linarith

theorem gammaCoefficientTrace_sub (t : PositiveTheta) (c d : ι → ℝ) (g : ℕ → ℝ) :
    gammaCoefficientTrace t c g-gammaCoefficientTrace t d g =
      gammaCoefficientTrace t (fun i => c i-d i) g := by
  simp only [gammaCoefficientTrace, sub_mul, Finset.sum_sub_distrib]

theorem norm_charFun_gammaCoefficientTrace_sub_le (t : PositiveTheta)
    (c d : ι → ℝ) (s : ℝ) :
    ‖charFun ((gammaTraceNoise t).map (gammaCoefficientTrace t c)) s -
      charFun ((gammaTraceNoise t).map (gammaCoefficientTrace t d)) s‖ ≤
      |s| * Real.sqrt ((∑ i, (c i-d i))^2 + (∑ i, (c i-d i)^2)/t.val) := by
  have hLp := (memLp_two_gammaCoefficientTrace t c).sub (memLp_two_gammaCoefficientTrace t d)
  have h := norm_charFun_map_sub_le_integral_abs_sub (gammaTraceNoise t)
    (gammaCoefficientTrace t c) (gammaCoefficientTrace t d)
    (measurable_gammaCoefficientTrace t c) (measurable_gammaCoefficientTrace t d)
    (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using (hLp.integrable (by norm_num)).norm) s
  have hcs := integral_abs_mul_le_sqrt_sq_moments hLp
    (memLp_const (1 : ℝ) : MemLp (fun _ : ℕ → ℝ => (1 : ℝ)) 2 (gammaTraceNoise t))
  simp only [Pi.sub_apply, mul_one, one_pow, integral_const, probReal_univ, one_smul] at hcs
  simp_rw [gammaCoefficientTrace_sub] at hcs
  rw [integral_gammaCoefficientTrace_sq] at hcs
  have hcs' : (∫ w, |gammaCoefficientTrace t c w - gammaCoefficientTrace t d w|
      ∂gammaTraceNoise t) ≤
      Real.sqrt ((∑ i, (c i-d i))^2 + (∑ i, (c i-d i)^2)/t.val) := by
    simpa only [gammaCoefficientTrace_sub] using hcs
  exact h.trans (mul_le_mul_of_nonneg_left hcs' (abs_nonneg _))

end OrbitalBeta.Foundations
