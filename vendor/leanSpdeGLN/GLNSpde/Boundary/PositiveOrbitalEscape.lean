module

public import GLNSpde.Boundary.PositiveOrbitalContinuity
public import GLNSpde.Entire.PositiveCompact
public import OrbitalBeta.Foundations.DiagonalMoments
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Strict compact escape of the actual positive orbital boundary links.
The scalar argument adapts the checked HP BoundaryEscape Gaussian-envelope
proof, with the positive enhanced-mass compact exhaustion. -/

@[expose] public section
noncomputable section
open Complex Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology BigOperators ZeroAtInfty
namespace GLNSpde
open Draft OrbitalBeta OrbitalBeta.Draft OrbitalBeta.Foundations

private noncomputable def gaussianTest (x : ℝ) : ℝ := Real.exp (-(x ^ 2) / 2)

private theorem norm_exp_real_prod (t x : ℝ) :
    ‖Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)‖ = 1 := by
  rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

private theorem gaussianTest_integral_le_charFun {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    (∫ x, gaussianTest x ∂μ) ≤ ∫ t, ‖charFun μ t‖ ∂gaussianReal 0 1 := by
  let γ := gaussianReal 0 1
  have hG (x : ℝ) : charFun γ x = (gaussianTest x : ℂ) := by
    rw [show γ = gaussianReal 0 1 from rfl, charFun_gaussianReal, gaussianTest, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have hInt : Integrable (Function.uncurry (fun t x : ℝ =>
      Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))) (γ.prod μ) := by
    apply (integrable_const (1 : ℝ)).mono' (by fun_prop)
    exact Eventually.of_forall fun a => (norm_exp_real_prod a.1 a.2).le
  have hEq : (∫ t, charFun μ t ∂γ) = ∫ x, charFun γ x ∂μ := by
    simp_rw [charFun_apply_real]
    refine (integral_integral_swap hInt).trans ?_
    apply integral_congr_ae
    filter_upwards [] with x
    apply integral_congr_ae
    filter_upwards [] with t
    rw [mul_comm (t : ℂ) (x : ℂ)]
  simp_rw [hG] at hEq
  rw [integral_complex_ofReal] at hEq
  calc
    _ ≤ ‖((∫ x, gaussianTest x ∂μ : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact le_abs_self _
    _ = ‖∫ t, charFun μ t ∂γ‖ := by rw [hEq]
    _ ≤ _ := norm_integral_le_integral_norm _

private noncomputable def boundaryEnvelope (D t : ℝ) : ℝ :=
  (Real.sqrt (1 + D * t ^ 2))⁻¹

private theorem envelope_argument_pos {D : ℝ} (hD : 0 ≤ D) (t : ℝ) :
    0 < 1 + D * t ^ 2 :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hD (sq_nonneg _))

private theorem envelope_mem_Icc {D : ℝ} (hD : 0 ≤ D) (t : ℝ) :
    boundaryEnvelope D t ∈ Icc (0 : ℝ) 1 := by
  have h : 1 ≤ Real.sqrt (1 + D * t ^ 2) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    nlinarith [mul_nonneg hD (sq_nonneg t)]
  exact ⟨by unfold boundaryEnvelope; positivity, inv_le_one_of_one_le₀ h⟩

private theorem tendsto_gaussianEnvelope_zero :
    Tendsto (fun k : ℕ => ∫ t, boundaryEnvelope (k : ℝ) t ∂gaussianReal 0 1) atTop (𝓝 0) := by
  let γ := gaussianReal 0 1
  let _ : NullSingletonClass γ := nullSingletonClass_gaussianReal (by norm_num : (1 : ℝ≥0) ≠ 0)
  have hne : ∀ᵐ t ∂γ, t ≠ 0 := ae_iff.mpr (by simp)
  have hLim : Tendsto (fun k : ℕ => ∫ t, boundaryEnvelope (k : ℝ) t ∂γ) atTop
      (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂γ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    · intro k
      exact (show Continuous (boundaryEnvelope k) by
        unfold boundaryEnvelope
        exact (Real.continuous_sqrt.comp
          (continuous_const.add (continuous_const.mul (continuous_id.pow 2)))).inv₀
            (fun t => (Real.sqrt_pos.mpr (envelope_argument_pos (by positivity) t)).ne')).aestronglyMeasurable
    · exact integrable_const _
    · intro k
      filter_upwards [] with t
      have h := envelope_mem_Icc (by positivity : (0 : ℝ) ≤ k) t
      simpa only [Real.norm_of_nonneg h.1] using h.2
    · filter_upwards [hne] with t ht
      have hh := (tendsto_mul_const_atTop_of_pos (sq_pos_of_ne_zero ht)).mpr
        (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop)
      have hs := tendsto_atTop_add_const_left atTop 1 hh
      exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hs)
  simpa only [integral_zero] using hLim

private theorem compact_mass_le_gaussianEnvelope {μ : Measure ℝ} [IsProbabilityMeasure μ] {D : ℝ}
    (hD : 0 ≤ D) (hChi : ∀ t : ℝ, ‖charFun μ t‖ ^ 2 * (1 + D * t ^ 2) ≤ 1)
    {R : ℝ} (hR : 0 ≤ R) :
    gaussianTest R * μ.real (Icc (-R) R) ≤
      ∫ t, boundaryEnvelope D t ∂gaussianReal 0 1 := by
  have hG : Integrable gaussianTest μ := by
    apply (integrable_const (1 : ℝ)).mono'
      (show Continuous gaussianTest by unfold gaussianTest; fun_prop).aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      unfold gaussianTest
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by norm_num))
  have hSub : Icc (-R) R ⊆ {x | gaussianTest R ≤ gaussianTest x} := by
    intro x hx
    unfold gaussianTest
    apply Real.exp_le_exp.mpr
    have hsq := (sq_le_sq₀ (abs_nonneg x) hR).mpr (abs_le.mpr hx)
    rw [sq_abs] at hsq
    linarith
  have hL : gaussianTest R * μ.real (Icc (-R) R) ≤ ∫ x, gaussianTest x ∂μ :=
    (mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hSub)) (Real.exp_pos _).le).trans
      (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ => (Real.exp_pos _).le) hG _)
  have hEnv : Integrable (boundaryEnvelope D) (gaussianReal 0 1) := by
    apply (integrable_const (1 : ℝ)).mono'
    · unfold boundaryEnvelope
      exact ((Real.continuous_sqrt.comp
        (continuous_const.add (continuous_const.mul (continuous_id.pow 2)))).inv₀
          (fun t => (Real.sqrt_pos.mpr (envelope_argument_pos hD t)).ne')).aestronglyMeasurable
    · exact Eventually.of_forall fun t => by
        have h := envelope_mem_Icc hD t
        simpa only [Real.norm_of_nonneg h.1] using h.2
  have hbound (t : ℝ) : ‖charFun μ t‖ ≤ boundaryEnvelope D t := by
    apply (sq_le_sq₀ (norm_nonneg _) (envelope_mem_Icc hD t).1).mp
    unfold boundaryEnvelope
    rw [inv_pow, Real.sq_sqrt (envelope_argument_pos hD t).le, ← one_div]
    exact (le_div_iff₀ (by positivity)).mpr (hChi t)
  exact hL.trans gaussianTest_integral_le_charFun |>.trans
    (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hEnv
      (Eventually.of_forall hbound))

set_option backward.isDefEq.respectTransparency false in
/-- The first-row laws of a boundary family escape compact sets if their
centred second moments equal δ and their characteristic functions have the
Hua–Pickrell modulus bound. -/
theorem glPositiveScalar_compact_escape (ν : UpsilonPlus → ProbabilityMeasure ℝ)
    (hV : ∀ w : UpsilonPlus,
      Integrable (fun x : ℝ => (x - w.val.2) ^ 2) (ν w : Measure ℝ) ∧
      (∫ x, (x - w.val.2) ^ 2 ∂(ν w : Measure ℝ)) = (∑' i, (w.val.1 i)^2))
    (hChi : ∀ (w : UpsilonPlus) (t : ℝ),
      ‖charFun (ν w : Measure ℝ) t‖ ^ 2 * (1 + (∑' i, (w.val.1 i)^2) * t ^ 2) ≤ 1)
    (R : ℝ) : Tendsto (fun w => (ν w : Measure ℝ).real (Icc (-R) R))
      (cocompact UpsilonPlus) (𝓝 0) := by
  by_cases hR : 0 ≤ R
  swap
  · simp only [Icc_eq_empty (show ¬ -R ≤ R by linarith), measureReal_empty]
    exact tendsto_const_nhds
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hG : 0 < gaussianTest R := Real.exp_pos _
  have hNum : ∀ᶠ k : ℕ in atTop,
      (∫ t, boundaryEnvelope (k : ℝ) t ∂gaussianReal 0 1) < ε * gaussianTest R :=
    (tendsto_order.mp tendsto_gaussianEnvelope_zero).2 _ (mul_pos hε hG)
  obtain ⟨k, hk⟩ := eventually_atTop.mp hNum
  let D := (k : ℝ)
  have hD : 0 ≤ D := by unfold D; positivity
  let A := Real.sqrt ((D + 1) / ε)
  have hA : 0 < A := Real.sqrt_pos.mpr (div_pos (by positivity) hε)
  have hA2 : A ^ 2 = (D + 1) / ε := Real.sq_sqrt (by positivity)
  let M := max D (R + A)
  let K : Set UpsilonPlus := {w | w.val.2 ≤ M}
  have hK : IsCompact K := isCompact_positiveMassSublevel M
  have hOut : ∀ᶠ w : UpsilonPlus in cocompact UpsilonPlus, w ∉ K :=
    mem_cocompact.mpr ⟨K, hK, subset_rfl⟩
  filter_upwards [hOut] with w hw
  rw [dist_zero_right, Real.norm_of_nonneg measureReal_nonneg]
  by_cases hδ : D ≤ (∑' i, (w.val.1 i)^2)
  · have hChi' (t : ℝ) : ‖charFun (ν w : Measure ℝ) t‖ ^ 2 * (1 + D * t ^ 2) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right hδ (sq_nonneg t)))
        (sq_nonneg _)).trans (hChi w t)
    have hh := (compact_mass_le_gaussianEnvelope hD hChi' hR).trans_lt (hk _ le_rfl)
    exact (mul_lt_mul_iff_of_pos_left hG).mp (by simpa only [mul_comm ε] using hh)
  · have hm : M < |w.val.2| := by
      apply lt_of_not_ge
      intro hg
      exact hw ((le_abs_self _).trans hg)
    have hSub : Icc (-R) R ⊆ {x : ℝ | A ^ 2 ≤ (x - w.val.2) ^ 2} := by
      intro x hx
      have hR' := abs_le.mpr hx
      have hdist : A ≤ |x - w.val.2| := by
        have ht : |w.val.2| ≤ |x - w.val.2| + |x| := by
          have hh := abs_sub_le w.val.2 x 0
          simpa only [sub_zero, abs_sub_comm w.val.2 x] using hh
        have hh := le_max_right D (R + A)
        change R + A ≤ M at hh
        linarith
      change A ^ 2 ≤ (x - w.val.2) ^ 2
      simpa only [sq_abs] using (sq_le_sq₀ hA.le (abs_nonneg _)).mpr hdist
    have hh := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun x : ℝ => sq_nonneg (x - w.val.2)) (hV w).1 (A ^ 2)
    rw [(hV w).2] at hh
    have hh' : A ^ 2 * (ν w : Measure ℝ).real (Icc (-R) R) ≤ (∑' i, (w.val.1 i)^2) :=
      (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hSub))
        (sq_nonneg _)).trans hh
    have hεA : D + 1 = A ^ 2 * ε := by rw [hA2]; field_simp [hε.ne']
    apply (mul_lt_mul_iff_of_pos_left (by positivity : 0 < A ^ 2)).mp
    exact hh'.trans_lt (by rw [← hεA]; linarith only [lt_of_not_ge hδ])

private theorem gammaFactor_one_norm_sq (u t : ℝ) :
    ‖gammaFactor u 1 t‖ ^ 2 = (1 + u ^ 2 * t ^ 2)⁻¹ := by
  unfold gammaFactor
  simp only [Complex.ofReal_one, div_one, Complex.cpow_one, norm_div, div_pow]
  have hpoly : ‖1 - Complex.I * (u : ℂ) * (t : ℂ)‖ ^ 2 = 1 + u ^ 2 * t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.mul_re, Complex.mul_im]
    ring
  have hw : ‖Complex.exp (-Complex.I * (u : ℂ) * (t : ℂ))‖ = 1 := by
    simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  rw [hpoly, hw, one_pow, one_div]

private theorem one_add_sum_le_prod (b : ℕ → ℝ) (hb : ∀ k, 0 ≤ b k) (n : ℕ) :
    1 + ∑ k ∈ Finset.range n, b k ≤ ∏ k ∈ Finset.range n, (1 + b k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hsum : 0 ≤ ∑ k ∈ Finset.range n, b k := Finset.sum_nonneg fun k _ => hb k
    calc
      _ ≤ (1 + ∑ k ∈ Finset.range n, b k) * (1 + b n) := by
        nlinarith [mul_nonneg hsum (hb n)]
      _ ≤ _ := mul_le_mul_of_nonneg_right ih (add_nonneg zero_le_one (hb n))

private theorem gammaProduct_norm_sq_le (a : ℕ → ℝ) (ha : Summable (fun k => (a k)^2))
    (t : ℝ) :
    ‖∏' k, gammaFactor (a k) 1 t‖ ^ 2 * (1 + (∑' k, (a k)^2) * t ^ 2) ≤ 1 := by
  let b : ℕ → ℝ := fun k => a k ^ 2 * t ^ 2
  have hb (k : ℕ) : 0 ≤ b k := by dsimp [b]; positivity
  have hsum := (ha.mul_right (t ^ 2)).hasSum.tendsto_sum_nat
  have hprod := (multipliable_gammaFactor ha 1 t one_ne_zero).hasProd.tendsto_prod_nat
  have hfinite (n : ℕ) :
      ‖∏ k ∈ Finset.range n, gammaFactor (a k) 1 t‖ ^ 2 *
        (1 + ∑ k ∈ Finset.range n, b k) ≤ 1 := by
    rw [Complex.norm_prod, ← Finset.prod_pow]
    simp_rw [gammaFactor_one_norm_sq]
    change (∏ k ∈ Finset.range n, (1 + b k)⁻¹) * (1 + ∑ k ∈ Finset.range n, b k) ≤ 1
    rw [Finset.prod_inv_distrib]
    have hp : 0 < ∏ k ∈ Finset.range n, (1 + b k) :=
      Finset.prod_pos (fun k _ => by linarith [hb k])
    calc
      _ ≤ (∏ k ∈ Finset.range n, (1 + b k))⁻¹ * (∏ k ∈ Finset.range n, (1 + b k)) :=
        mul_le_mul_of_nonneg_left (one_add_sum_le_prod b hb n) (by positivity)
      _ = 1 := inv_mul_cancel₀ hp.ne'
  have ht := (hprod.norm.pow 2).mul (tendsto_const_nhds (x := (1 : ℝ)) |>.add hsum)
  have hl := le_of_tendsto ht (Eventually.of_forall hfinite)
  rwa [tsum_mul_right] at hl


private theorem glPositiveCharacteristic_norm_sq (v : UpsilonPlus) (t : ℝ) :
    ‖characteristic (positiveOrbitalParameter v) (.finite glOrbitalTheta) t‖ ^ 2 *
      (1 + (∑' i, (v.val.1 i)^2) * t^2) ≤ 1 := by
  have he : characteristic (positiveOrbitalParameter v) (.finite glOrbitalTheta) t =
      Complex.exp (Complex.I * (v.val.2 : ℂ) * (t : ℂ)) * ∏' i, gammaFactor (v.val.1 i) 1 t := by
    simp [characteristic, positiveOrbitalParameter, glOrbitalTheta, gammaFactor]
  rw [he, norm_mul, mul_pow]
  have hn : ‖Complex.exp (Complex.I * (v.val.2 : ℂ) * (t : ℂ))‖ = 1 := by
    simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  rw [hn, one_pow, one_mul]
  exact gammaProduct_norm_sq_le v.val.1 (positiveState_square_summable v) t

private def glPositiveDiagonalProbability (v : UpsilonPlus) : ProbabilityMeasure ℝ :=
  (finiteDiagonalLaw glOrbitalTheta (positiveOrbitalParameter v)).toProbabilityMeasure

private theorem glPositiveDiagonal_centeredSecondMoment (v : UpsilonPlus) :
    Integrable (fun x : ℝ => (x-v.val.2)^2) (glPositiveDiagonalProbability v : Measure ℝ) ∧
      (∫ x, (x-v.val.2)^2 ∂(glPositiveDiagonalProbability v : Measure ℝ)) = ∑' i, (v.val.1 i)^2 := by
  have hL := memLp_two_id_finiteDiagonalLaw glOrbitalTheta (positiveOrbitalParameter v)
  refine ⟨(hL.sub (memLp_const v.val.2)).integrable_sq, ?_⟩
  have hv := variance_id_finiteDiagonalLaw glOrbitalTheta (positiveOrbitalParameter v)
  rw [variance_eq_integral measurable_id.aemeasurable] at hv
  simp only [id_eq] at hv
  rw [integral_id_finiteDiagonalLaw, positiveOrbitalParameter_delta] at hv
  simpa only [glPositiveDiagonalProbability, Measure.coe_toProbabilityMeasure, id_eq,
    positiveOrbitalParameter, glOrbitalTheta, positiveOrbitalParameter_delta, div_one] using hv

/-- The actual first diagonal law escapes every compact interval when the
enhanced positive boundary leaves compact subsets. -/
theorem glPositiveDiagonal_compact_escape (R : ℝ) :
    Tendsto (fun v : UpsilonPlus => (finiteDiagonalLaw glOrbitalTheta (positiveOrbitalParameter v)).real (Icc (-R) R))
      (cocompact UpsilonPlus) (𝓝 0) := by
  apply glPositiveScalar_compact_escape glPositiveDiagonalProbability glPositiveDiagonal_centeredSecondMoment
  intro v t
  rw [glPositiveDiagonalProbability, Measure.coe_toProbabilityMeasure, charFun_finiteDiagonalLaw]
  exact glPositiveCharacteristic_norm_sq v t

private theorem firstRow_le_topRow (a : OrbitalBeta.Draft.Array) (ha : IsInterlacing a) (k : ℕ) :
    (a 0).val 0 ≤ (a k).val 0 := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans ((ha k 0).2)

/-- A bounded top positive coordinate forces the first orbital coordinate
into the same compact scalar interval. -/
theorem glPositiveOrbitalBoundaryLink_top_le_scalar (v : UpsilonPlus) (k : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    glPositiveOrbitalBoundaryLink k v {x | x.val 0 ≤ R} ≤
      finiteDiagonalLaw glOrbitalTheta (positiveOrbitalParameter v) (Icc (-R) R) := by
  let P : Measure OrbitalBeta.Draft.Array := glOrbitalBoundary.pure (positiveOrbitalParameter v)
  have hA : MeasurableSet {x : WPlus (k+1) | x.val 0 ≤ R} :=
    (isClosed_le ((continuous_apply 0).comp continuous_subtype_val) continuous_const).measurableSet
  have hTop : glPositiveOrbitalBoundaryLink k v {x | x.val 0 ≤ R} = P {a | (a k).val 0 ≤ R} := by
    rw [glPositiveOrbitalBoundaryLink, Kernel.map_apply _ continuous_glOrbitalPositivePart.measurable,
      Kernel.comap_apply, Measure.map_apply continuous_glOrbitalPositivePart.measurable hA,
      glSignedOrbitalBoundaryLink_apply]
    change (P.map (fun a => a k)) (glOrbitalPositivePart ⁻¹' {x | x.val 0 ≤ R}) = _
    rw [Measure.map_apply (measurable_pi_apply k) (hA.preimage continuous_glOrbitalPositivePart.measurable)]
    congr 1
    ext a
    change max ((a k).val 0) 0 ≤ R ↔ (a k).val 0 ≤ R
    exact max_le_iff.trans (and_iff_left hR)
  have hzero : ∀ᵐ a ∂P, 0 ≤ (a 0).val 0 := by
    have h := glSignedOrbitalBoundaryLink_nonnegative v 0
    rw [glSignedOrbitalBoundaryLink_apply] at h
    change ∀ᵐ r ∂P.map (fun a => a 0), ∀ i, 0 ≤ r.val i at h
    exact (ae_of_ae_map (measurable_pi_apply 0).aemeasurable h).mono fun a ha => ha 0
  have hLaw := (glOrbitalBoundary.classification.2.2.2.2 (positiveOrbitalParameter v)).2.2 0
  have hd : (fun a : OrbitalBeta.Draft.Array => OrbitalBeta.Draft.diagonal a 0) = fun a => (a 0).val 0 := by
    funext a
    change (∑ j : Fin 1, (a 0).val j) = (a 0).val 0
    rw [Fin.sum_univ_one]
  rw [hd] at hLaw
  have hscalar : Measurable (fun a : OrbitalBeta.Draft.Array => (a 0).val 0) :=
    (measurable_pi_apply 0).comp (measurable_subtype_coe.comp (measurable_pi_apply 0))
  rw [hTop, ← hLaw, Measure.map_apply hscalar measurableSet_Icc]
  apply measure_mono_ae
  filter_upwards [(glOrbitalPure_coherent (positiveOrbitalParameter v)).1, hzero] with a ha hz htop
  exact ⟨(neg_nonpos.mpr hR).trans hz, (firstRow_le_topRow a ha k).trans htop⟩

/-- Every fixed positive finite projection escapes compact sets as the
enhanced boundary leaves compact subsets. This is strict C0 escape. -/
theorem glPositiveOrbitalBoundaryLink_compact_escape (k : ℕ) {K : Set (WPlus (k+1))} (hK : IsCompact K) :
    Tendsto (fun v : UpsilonPlus => (glPositiveOrbitalBoundaryLink k v).real K)
      (cocompact UpsilonPlus) (𝓝 0) := by
  have hc : Continuous (fun x : WPlus (k+1) => x.val 0) :=
    (continuous_apply 0).comp continuous_subtype_val
  obtain ⟨r, hr⟩ := (hK.image hc).bddAbove
  let R := max 0 r
  have hR : 0 ≤ R := le_max_left _ _
  have hsub : K ⊆ {x | x.val 0 ≤ R} := by
    intro x hx
    exact (hr (mem_image_of_mem _ hx)).trans (le_max_right _ _)
  have hb (v : UpsilonPlus) : (glPositiveOrbitalBoundaryLink k v).real K ≤
      (finiteDiagonalLaw glOrbitalTheta (positiveOrbitalParameter v)).real (Icc (-R) R) := by
    exact (measureReal_mono hsub).trans (ENNReal.toReal_mono (measure_ne_top _ _)
      (glPositiveOrbitalBoundaryLink_top_le_scalar v k hR))
  exact squeeze_zero (fun _ => measureReal_nonneg) hb (glPositiveDiagonal_compact_escape R)


private theorem glEscape_kernelAction_zeroAtInfty
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (κ : Kernel X Y) [IsMarkovKernel κ]
    (hescape : ∀ K : Set Y, IsCompact K →
      Tendsto (fun x => (κ x).real K) (cocompact X) (𝓝 0))
    (g : C₀(Y, ℝ)) : Tendsto (HuaPickrell.kernelAction κ g) (cocompact X) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  have hz : Tendsto (fun y => ‖g y‖) (cocompact Y) (𝓝 0) := by
    simpa only [norm_zero] using (zero_at_infty g).norm
  have hsmall : ∀ᶠ y in cocompact Y, ‖g y‖ < ε / 2 :=
    (tendsto_order.mp hz).2 _ hhalf
  obtain ⟨K, hK, hKg⟩ := mem_cocompact.mp hsmall
  have hmass : Tendsto (fun x => ‖g.toBCF‖ * (κ x).real K)
      (cocompact X) (𝓝 0) := by
    simpa only [mul_zero] using (hescape K hK).const_mul ‖g.toBCF‖
  filter_upwards [(tendsto_order.mp hmass).2 _ hhalf] with x hx
  have hi : Integrable g (κ x) := g.toBCF.integrable (κ x)
  have hinside : ‖∫ y in K, g y ∂κ x‖ ≤ ‖g.toBCF‖ * (κ x).real K :=
    norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) (fun y _ => g.toBCF.norm_coe_le_norm y)
  have houtside : ‖∫ y in Kᶜ, g y ∂κ x‖ ≤ ε / 2 := by
    apply (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
      (fun y hy => (hKg hy).le)).trans
    exact (mul_le_mul_of_nonneg_left measureReal_le_one hhalf.le).trans_eq (mul_one _)
  rw [dist_zero_right]
  unfold HuaPickrell.kernelAction
  rw [← integral_add_compl hK.measurableSet hi]
  exact (norm_add_le _ _).trans (add_le_add hinside houtside) |>.trans_lt
    (by linarith)

/-- Actual C0 preservation for every fixed positive boundary projection. -/
theorem glPositiveOrbitalBoundaryLink_mapsC0 (k : ℕ) :
    HuaPickrell.MapsC0 (glPositiveOrbitalBoundaryLink k) := by
  intro g
  have hc : Continuous (HuaPickrell.kernelAction (glPositiveOrbitalBoundaryLink k) g) :=
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction g.toBCF).comp
      (continuous_glPositiveOrbitalBoundaryLink k)
  exact ⟨⟨⟨HuaPickrell.kernelAction (glPositiveOrbitalBoundaryLink k) g, hc⟩,
    glEscape_kernelAction_zeroAtInfty _ (fun _ hK => glPositiveOrbitalBoundaryLink_compact_escape k hK) g⟩,
    fun _ => rfl⟩

end GLNSpde
