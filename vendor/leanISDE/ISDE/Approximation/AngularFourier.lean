import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Fourier pairing in the paper's angular frequency convention in
arbitrary finite dimension. The power of (2\pi) is inside the normalized
test transform. -/

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators FourierTransform LineDeriv SchwartzMap Topology

namespace ISDE.Approximation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

private noncomputable def angularScale : ℝ := 2 * Real.pi

private theorem angularScale_pos : 0 < angularScale := by unfold angularScale; positivity

/-- The inverse test transform in angular frequency, with the same sign
and normalization as the convention in §2.6. -/
noncomputable def angularFourierTest (g : 𝓢(V, ℂ)) (z : V) : ℂ :=
  (((angularScale : ℂ) ^ Module.finrank ℝ V)⁻¹) * (𝓕 g) (angularScale⁻¹ • z)

/-- The positive-sign angular phase used to pair a tested law. -/
noncomputable def angularPhase (z w : V) : ℂ :=
  Complex.exp ((inner ℝ z w : ℝ) * Complex.I)

@[simp]
theorem norm_angularPhase (z w : V) : ‖angularPhase z w‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem integrable_angularFourierTest (g : 𝓢(V, ℂ)) : Integrable (angularFourierTest g) := by
  have h := (𝓕 g).integrable.comp_smul (μ := volume) (inv_ne_zero angularScale_pos.ne')
  exact h.const_mul _

theorem integral_angularPhase_mul_angularFourierTest (g : 𝓢(V, ℂ)) (w : V) :
    (∫ z, angularPhase z w * angularFourierTest g z) = g w := by
  let F (x : V) : ℂ :=
    Complex.exp ((↑(angularScale * inner ℝ x w)) * Complex.I) * (𝓕 g) x
  have hc : (angularScale : ℂ) ≠ 0 := by exact_mod_cast angularScale_pos.ne'
  have hphase (z : V) :
      angularPhase z w = Complex.exp ((↑(angularScale * inner ℝ (angularScale⁻¹ • z) w)) * Complex.I) := by
    unfold angularPhase
    rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ angularScale_pos.ne', one_mul]
  calc
    (∫ z, angularPhase z w * angularFourierTest g z) =
        ((angularScale : ℂ) ^ Module.finrank ℝ V)⁻¹ * ∫ z, F (angularScale⁻¹ • z) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      rw [hphase]
      unfold angularFourierTest
      change _ = _ * (Complex.exp ((↑(angularScale * inner ℝ (angularScale⁻¹ • z) w)) * Complex.I) *
        (𝓕 g) (angularScale⁻¹ • z))
      ring
    _ = ∫ z, F z := by
      rw [Measure.integral_comp_inv_smul_of_nonneg volume F angularScale_pos.le,
        Complex.real_smul, Complex.ofReal_pow, ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero _ hc), one_mul]
    _ = g w := by
      have h := g.integrable.fourierInv_fourier_eq (v := w) (𝓕 g).integrable g.continuous.continuousAt
      simpa only [Real.fourierInv_eq', SchwartzMap.fourier_coe, smul_eq_mul, F, angularScale] using h

/-- Pairing any finite law with a Schwartz test by Fourier inversion and
Fubini in the angular frequency convention. -/
theorem integral_charFun_mul_angularFourierTest (μ : Measure V) [IsFiniteMeasure μ]
    (g : 𝓢(V, ℂ)) :
    (∫ z, charFun μ z * angularFourierTest g z) = ∫ w, g w ∂μ := by
  let H (p : V × V) := angularPhase p.1 p.2 * angularFourierTest g p.1
  have hg := integrable_angularFourierTest g
  have hphase : Measurable (fun p : V × V => angularPhase p.1 p.2) := by
    unfold angularPhase
    fun_prop
  have hi : Integrable H (volume.prod μ) := by
    exact (hg.comp_fst μ).bdd_mul hphase.aestronglyMeasurable
      (Eventually.of_forall fun p => (norm_angularPhase p.1 p.2).le)
  calc
    _ = ∫ z, (∫ w, angularPhase z w * angularFourierTest g z ∂μ) := by
      simp_rw [charFun_apply, ← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with z
      apply integral_congr_ae
      filter_upwards with w
      rw [angularPhase, real_inner_comm]
    _ = ∫ w, (∫ z, angularPhase z w * angularFourierTest g z) ∂μ :=
      integral_integral_swap (f := fun z w => angularPhase z w * angularFourierTest g z) hi
    _ = _ := integral_congr_ae (Eventually.of_forall (integral_angularPhase_mul_angularFourierTest g))

/-- The angular transform of a directional derivative carries just
the angular frequency, with the factor of (2\pi) canceled by dilation. -/
theorem angularFourierTest_lineDeriv (g : 𝓢(V, ℂ)) (v z : V) :
    angularFourierTest (∂_{v} g) z =
      (Complex.I * (inner ℝ z v : ℝ)) * angularFourierTest g z := by
  have htemp : (inner ℝ · v).HasTemperateGrowth :=
    ((innerSL ℝ).flip v).hasTemperateGrowth
  unfold angularFourierTest
  rw [SchwartzMap.fourier_lineDerivOp_eq, smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply htemp, real_inner_smul_left]
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv, smul_eq_mul]
  have hc : ((angularScale : ℝ) : ℂ) ≠ 0 := by exact_mod_cast angularScale_pos.ne'
  rw [show (2 * (Real.pi : ℂ)) = (angularScale : ℂ) by simp [angularScale]]
  field_simp

end ISDE.Approximation
