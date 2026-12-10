import ISDE.Approximation.BoundarySmoothing
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Probability.Distributions.Gaussian.Real

/-! The scalar Gaussian-smoothed diagonal density in (63) of
arXiv:2408.00717v2. At parameter one the increment of the second
O–V coordinate is the variance of an independent Gaussian. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace ISDE.Approximation

open OrbitalBeta.Draft OrbitalBeta.Foundations

/-- At the unitary value of the parameter, increasing the residual variance
by `ε` convolves the diagonal with the Gaussian of variance `ε`. -/
theorem finiteDiagonalLaw_gaussianRegularize_eq_conv (w : Omega) (ε : ℝ) (hε : 0 ≤ ε) :
    finiteDiagonalLaw thetaOne (gaussianRegularize w ε) =
      finiteDiagonalLaw thetaOne w ∗ gaussianReal 0 ε.toNNReal := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_conv, charFun_finiteDiagonalLaw, charFun_finiteDiagonalLaw, charFun_gaussianReal]
  have hphase :
      (Complex.I * (w.gamma1 : ℂ) * (t : ℂ) -
        ((w.gamma2 + ε : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2) =
        (Complex.I * (w.gamma1 : ℂ) * (t : ℂ) -
          (w.gamma2 : ℂ) * (t : ℂ) ^ 2 / 2) +
          ((t : ℂ) * (0 : ℝ) * Complex.I - (ε : ℂ) * (t : ℂ) ^ 2 / 2) := by
    push_cast
    ring
  simp only [characteristic, gaussianRegularize, max_eq_left hε, thetaOne,
    Complex.ofReal_one, mul_one, Real.coe_toNNReal _ hε]
  rw [hphase, Complex.exp_add]
  ac_rfl

/-- The scalar density after adding independent centered Gaussian variance to
the diagonal law. -/
noncomputable def gaussianDiagonalDensity (w : Omega) (ε : ℝ) (x : ℝ) : ℝ :=
  ∫ y, gaussianPDFReal 0 ε.toNNReal (x-y) ∂finiteDiagonalLaw thetaOne w

theorem gaussianDiagonalDensity_nonneg (w : Omega) (ε x : ℝ) :
    0 ≤ gaussianDiagonalDensity w ε x :=
  integral_nonneg fun y => gaussianPDFReal_nonneg 0 ε.toNNReal (x-y)

private theorem integrable_gaussianPDF_translate_finite (μ : Measure ℝ) [IsFiniteMeasure μ]
    (v : ℝ≥0) (x : ℝ) : Integrable (fun y => gaussianPDFReal 0 v (x-y)) μ := by
  let C := (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹
  have hm : Measurable (fun y => gaussianPDFReal 0 v (x-y)) :=
    (measurable_gaussianPDFReal _ _).comp (by fun_prop)
  apply (integrable_const C).mono' hm.aestronglyMeasurable
  exact ae_of_all μ fun y => by
    rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _), gaussianPDFReal, sub_zero]
    change C * Real.exp (-(x-y)^2 / (2 * (v : ℝ))) ≤ C
    have hE : Real.exp (-(x-y)^2 / (2 * (v : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr <| div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by positivity)
    exact (mul_le_mul_of_nonneg_left hE (by dsimp [C]; positivity)).trans_eq (mul_one _)

private theorem ofReal_gaussianDiagonalDensity_eq_lintegral (w : Omega) (ε x : ℝ) :
    ENNReal.ofReal (gaussianDiagonalDensity w ε x) =
      ∫⁻ y, ENNReal.ofReal (gaussianPDFReal 0 ε.toNNReal (x-y))
        ∂finiteDiagonalLaw thetaOne w := by
  unfold gaussianDiagonalDensity
  exact ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDF_translate_finite _ _ _)
    (ae_of_all _ fun y => gaussianPDFReal_nonneg _ _ _)

private theorem measurable_ofReal_gaussianDiagonalDensity (w : Omega) (ε : ℝ) :
    Measurable (fun x => ENNReal.ofReal (gaussianDiagonalDensity w ε x)) := by
  simp_rw [ofReal_gaussianDiagonalDensity_eq_lintegral]
  have h := measurable_gaussianPDFReal 0 ε.toNNReal
  exact ((h.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal).lintegral_prod_right'

/-- The Gaussian regularized diagonal has the actual convolution density
used in the ordered spline formula. -/
theorem finiteDiagonalLaw_gaussianRegularize_eq_withDensity (w : Omega) (ε : ℝ) (hε : 0 < ε) :
    finiteDiagonalLaw thetaOne (gaussianRegularize w ε) =
      volume.withDensity (fun x => ENNReal.ofReal (gaussianDiagonalDensity w ε x)) := by
  let μ := finiteDiagonalLaw thetaOne w
  let v := ε.toNNReal
  have hv : v ≠ 0 := by simpa [v] using hε
  rw [finiteDiagonalLaw_gaussianRegularize_eq_conv w ε hε.le]
  apply Measure.ext_of_lintegral
  intro f hf
  rw [Measure.lintegral_conv hf,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_ofReal_gaussianDiagonalDensity w ε) hf]
  change (∫⁻ y, ∫⁻ z, f (y+z) ∂gaussianReal 0 v ∂μ) =
    ∫⁻ x, ENNReal.ofReal (gaussianDiagonalDensity w ε x) * f x
  let F (p : ℝ × ℝ) := ENNReal.ofReal (gaussianPDFReal 0 v (p.2-p.1)) * f p.2
  have hkernel : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (gaussianPDFReal 0 v (p.2-p.1))) :=
    ((measurable_gaussianPDFReal _ _).comp (measurable_snd.sub measurable_fst)).ennreal_ofReal
  have hF : Measurable F := hkernel.mul (hf.comp measurable_snd)
  calc
    _ = ∫⁻ y, ∫⁻ x, F (y, x) ∂volume ∂μ := by
      apply lintegral_congr
      intro y
      have hshift : Measurable (fun z : ℝ => y + z) := by fun_prop
      rw [← lintegral_map hf hshift, gaussianReal_map_const_add, zero_add,
        gaussianReal_of_var_ne_zero _ hv, gaussianPDF_def,
        lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDFReal _ _).ennreal_ofReal hf]
      apply lintegral_congr
      intro x
      simp only [Pi.mul_apply, F, gaussianPDFReal_sub, zero_add]
    _ = ∫⁻ x, ∫⁻ y, F (y, x) ∂μ ∂volume := lintegral_lintegral_swap hF.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro x
      rw [ofReal_gaussianDiagonalDensity_eq_lintegral]
      exact lintegral_mul_const (f x) ((measurable_gaussianPDFReal _ _).comp
        (by fun_prop : Measurable (fun y : ℝ => x-y))).ennreal_ofReal

private theorem lintegral_ofReal_gaussianDiagonalDensity_eq_one (w : Omega) (ε : ℝ) (hε : 0 < ε) :
    ∫⁻ x, ENNReal.ofReal (gaussianDiagonalDensity w ε x) = 1 := by
  calc
    _ = (volume.withDensity (fun x => ENNReal.ofReal (gaussianDiagonalDensity w ε x))) univ := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    _ = 1 := by rw [← finiteDiagonalLaw_gaussianRegularize_eq_withDensity w ε hε, measure_univ]

/-- The scalar convolution density is integrable. -/
theorem integrable_gaussianDiagonalDensity (w : Omega) (ε : ℝ) (hε : 0 < ε) :
    Integrable (gaussianDiagonalDensity w ε) := by
  have hm : Measurable (gaussianDiagonalDensity w ε) := by
    have h := (measurable_ofReal_gaussianDiagonalDensity w ε).ennreal_toReal
    simpa only [ENNReal.toReal_ofReal (gaussianDiagonalDensity_nonneg _ _ _)] using h
  apply (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
    (ae_of_all _ (gaussianDiagonalDensity_nonneg w ε))).mp
  rw [lintegral_ofReal_gaussianDiagonalDensity_eq_one w ε hε]
  exact ENNReal.one_ne_top

/-- The scalar convolution density has mass one. -/
theorem integral_gaussianDiagonalDensity_eq_one (w : Omega) (ε : ℝ) (hε : 0 < ε) :
    ∫ x, gaussianDiagonalDensity w ε x = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (gaussianDiagonalDensity_nonneg w ε))
    (integrable_gaussianDiagonalDensity w ε hε).aestronglyMeasurable,
    lintegral_ofReal_gaussianDiagonalDensity_eq_one w ε hε, ENNReal.toReal_one]

private theorem hasDerivAt_exp_neg_mul_sq (a x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-a * t^2))
      ((-2*a*x) * Real.exp (-a * x^2)) x := by
  convert (((hasDerivAt_id' x).pow 2).const_mul (-a)).exp using 1
  simp only [Pi.pow_apply, Nat.reduceSub, pow_one, mul_one, Nat.cast_ofNat]
  ring

private theorem iteratedDeriv_gaussianPDFReal_eq_polynomial_mul (v : ℝ≥0) (n : ℕ) :
    ∃ P : Polynomial ℝ, ∀ x, iteratedDeriv n (gaussianPDFReal 0 v) x =
      P.eval x * Real.exp (-(2*(v:ℝ))⁻¹ * x^2) := by
  let a := (2*(v:ℝ))⁻¹
  induction n with
  | zero =>
    refine ⟨Polynomial.C (Real.sqrt (2 * Real.pi * (v:ℝ)))⁻¹, fun x => ?_⟩
    simp only [iteratedDeriv_zero, gaussianPDFReal, sub_zero, Polynomial.eval_C]
    congr 2
    ring
  | succ n ih =>
    obtain ⟨P, hP⟩ := ih
    let Q := P.derivative + (Polynomial.C (-2*a) * Polynomial.X) * P
    refine ⟨Q, fun x => ?_⟩
    rw [iteratedDeriv_succ, funext hP]
    have h := ((P.hasDerivAt x).mul (hasDerivAt_exp_neg_mul_sq a x)).deriv
    change deriv (fun x => P.eval x * Real.exp (-a * x^2)) x = _ at h
    rw [h]
    simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring

private theorem monomial_gaussian_uniform_bound {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∃ C : ℝ, ∀ x : ℝ, ‖x^n * Real.exp (-a * x^2)‖ ≤ C := by
  let f (x : ℝ) := |x| ^ n * Real.exp (-a * x^2)
  have hf : Continuous f := by unfold f; fun_prop
  have heven : Function.Even f := by intro x; simp [f]
  have hT : Tendsto (fun x : ℝ => x ^ (n : ℝ) * Real.exp (-a*x^2)) atTop (𝓝 0) :=
    (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg ha n).tendsto_zero_of_tendsto
      (Real.tendsto_exp_atBot.comp <|
        tendsto_id.const_mul_atTop_of_neg (by norm_num : -(1/2 : ℝ) < 0))
  have hTf : Tendsto f atTop (𝓝 0) := by
    refine hT.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    simp only [Real.rpow_natCast, f, abs_of_nonneg hx]
  have hbounded :=
    (hf.isBounded_range_iff_isBigO_atTop_of_even heven).mpr
      (Asymptotics.isBigO_const_of_tendsto hTf (one_ne_zero : (1 : ℝ) ≠ 0))
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbounded
  refine ⟨C, fun x => ?_⟩
  have hnorm : ‖x^n * Real.exp (-a * x^2)‖ = ‖f x‖ := by
    simp [f, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [hnorm]
  exact hC _ ⟨x, rfl⟩

private theorem polynomial_gaussian_bounds {a : ℝ} (ha : 0 < a) (P : Polynomial ℝ) :
    Integrable (fun x => P.eval x * Real.exp (-a*x^2)) ∧
      ∃ C : ℝ, ∀ x, ‖P.eval x * Real.exp (-a*x^2)‖ ≤ C := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    obtain ⟨hPi, CP, hCP⟩ := hP
    obtain ⟨hQi, CQ, hCQ⟩ := hQ
    simp only [Polynomial.eval_add, add_mul]
    exact ⟨hPi.add hQi, CP+CQ, fun x => (norm_add_le _ _).trans (add_le_add (hCP x) (hCQ x))⟩
  | monomial n c =>
    have hi : Integrable (fun x : ℝ => x^n * Real.exp (-a*x^2)) := by
      simpa only [Real.rpow_natCast] using
        integrable_rpow_mul_exp_neg_mul_sq ha
          ((show (-1 : ℝ) < 0 by norm_num).trans_le (Nat.cast_nonneg n))
    obtain ⟨C, hC⟩ := monomial_gaussian_uniform_bound ha n
    simp only [Polynomial.eval_monomial, mul_assoc]
    exact ⟨hi.const_mul c, ‖c‖*C, fun x => (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _))⟩

private theorem iteratedDeriv_gaussianPDFReal_bounds {v : ℝ≥0} (hv : v ≠ 0) (n : ℕ) :
    Integrable (iteratedDeriv n (gaussianPDFReal 0 v)) ∧
      ∃ C : ℝ, ∀ x, ‖iteratedDeriv n (gaussianPDFReal 0 v) x‖ ≤ C := by
  obtain ⟨P, hP⟩ := iteratedDeriv_gaussianPDFReal_eq_polynomial_mul v n
  rw [funext hP]
  exact polynomial_gaussian_bounds (by positivity : 0 < (2*(v:ℝ))⁻¹) P

private theorem differentiable_iteratedDeriv_gaussianPDFReal (v : ℝ≥0) (n : ℕ) :
    Differentiable ℝ (iteratedDeriv n (gaussianPDFReal 0 v)) := by
  obtain ⟨P, hP⟩ := iteratedDeriv_gaussianPDFReal_eq_polynomial_mul v n
  rw [funext hP]
  fun_prop

private theorem hasDerivAt_gaussianDiagonalDensity_integral (w : Omega) (ε : ℝ)
    (hε : 0 < ε) (n : ℕ) (x : ℝ) :
    HasDerivAt
      (fun z => ∫ y, iteratedDeriv n (gaussianPDFReal 0 ε.toNNReal) (z-y)
        ∂finiteDiagonalLaw thetaOne w)
      (∫ y, iteratedDeriv (n+1) (gaussianPDFReal 0 ε.toNNReal) (x-y)
        ∂finiteDiagonalLaw thetaOne w) x := by
  let μ := finiteDiagonalLaw thetaOne w
  let v := ε.toNNReal
  have hv : v ≠ 0 := (Real.toNNReal_pos.mpr hε).ne'
  let d (m : ℕ) := iteratedDeriv m (gaussianPDFReal 0 v)
  have hdiff (m : ℕ) : Differentiable ℝ (d m) :=
    differentiable_iteratedDeriv_gaussianPDFReal _ _
  have hm (m : ℕ) (z : ℝ) : Measurable (fun y => d m (z-y)) :=
    (hdiff m).continuous.measurable.comp (by fun_prop)
  obtain ⟨C₀, hC₀⟩ := (iteratedDeriv_gaussianPDFReal_bounds hv n).2
  obtain ⟨C₁, hC₁⟩ := (iteratedDeriv_gaussianPDFReal_bounds hv (n+1)).2
  have h_int : Integrable (fun y => d n (x-y)) μ :=
    (integrable_const C₀).mono' (hm _ _).aestronglyMeasurable (ae_of_all μ fun y => hC₀ (x-y))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (s := univ)
    (F := fun z y => d n (z-y)) (F' := fun z y => d (n+1) (z-y))
    (bound := fun _ => C₁) univ_mem
    (Eventually.of_forall fun z => (hm n z).aestronglyMeasurable) h_int
    (hm (n+1) x).aestronglyMeasurable (ae_of_all _ fun y z _ => hC₁ (z-y))
    (integrable_const C₁) (ae_of_all _ fun y z _ => by
      have hd := (hdiff n (z-y)).hasDerivAt.comp z ((hasDerivAt_id' z).sub_const y)
      simpa only [Function.comp_def, mul_one, d, iteratedDeriv_succ] using hd)).2

/-- All one-dimensional derivatives of the regularized density can be computed
by differentiating the Gaussian inside the convolution. -/
theorem iteratedDeriv_gaussianDiagonalDensity (w : Omega) (ε : ℝ) (hε : 0 < ε)
    (n : ℕ) (x : ℝ) :
    iteratedDeriv n (gaussianDiagonalDensity w ε) x =
      ∫ y, iteratedDeriv n (gaussianPDFReal 0 ε.toNNReal) (x-y)
        ∂finiteDiagonalLaw thetaOne w := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ, funext ih]
    exact (hasDerivAt_gaussianDiagonalDensity_integral w ε hε n x).deriv

/-- Positive Gaussian regularization yields a smooth diagonal density. -/
theorem contDiff_gaussianDiagonalDensity (w : Omega) (ε : ℝ) (hε : 0 < ε) :
    ContDiff ℝ ∞ (gaussianDiagonalDensity w ε) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro n _
  rw [funext (iteratedDeriv_gaussianDiagonalDensity w ε hε n)]
  exact fun x => (hasDerivAt_gaussianDiagonalDensity_integral w ε hε n x).differentiableAt

/-- Every derivative of the regularized density is Lebesgue integrable. -/
theorem integrable_iteratedDeriv_gaussianDiagonalDensity (w : Omega) (ε : ℝ)
    (hε : 0 < ε) (n : ℕ) : Integrable (iteratedDeriv n (gaussianDiagonalDensity w ε)) := by
  let μ := finiteDiagonalLaw thetaOne w
  let v := ε.toNNReal
  have hv : v ≠ 0 := (Real.toNNReal_pos.mpr hε).ne'
  let d := iteratedDeriv n (gaussianPDFReal 0 v)
  have hd : Integrable d := (iteratedDeriv_gaussianPDFReal_bounds hv n).1
  let F (p : ℝ × ℝ) := d (p.1-p.2)
  have hF : Measurable F :=
    (differentiable_iteratedDeriv_gaussianPDFReal v n).continuous.measurable.comp (by fun_prop)
  have hFi : Integrable F (volume.prod μ) := by
    apply (integrable_prod_iff' hF.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun y => hd.comp_sub_right y, ?_⟩
    have hnorm (y : ℝ) : (∫ x, ‖F (x,y)‖) = ∫ x, ‖d x‖ := by
      change (∫ x, (fun z => ‖d z‖) (x-y)) = _
      exact integral_sub_right_eq_self (μ := (volume : Measure ℝ)) (fun z : ℝ => ‖d z‖) y
    simp only [hnorm]
    exact integrable_const _
  rw [funext (iteratedDeriv_gaussianDiagonalDensity w ε hε n)]
  exact hFi.integral_prod_left

end ISDE.Approximation
