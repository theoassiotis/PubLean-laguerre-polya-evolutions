module

public import HuaPickrell.BoundaryTopology
public import HuaPickrell.OrbitalBoundary
public import HuaPickrell.SpectralLinkUniformEscape
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! First-row compact escape from the given characteristic and second-moment bounds. -/

public section

open Complex Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace HuaPickrell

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
theorem boundary_scalar_compact_escape (ν : Boundary → ProbabilityMeasure ℝ)
    (hV : ∀ w : Boundary,
      Integrable (fun x : ℝ => (x - w.val.2.2.1) ^ 2) (ν w : Measure ℝ) ∧
      (∫ x, (x - w.val.2.2.1) ^ 2 ∂(ν w : Measure ℝ)) = w.val.2.2.2)
    (hChi : ∀ (w : Boundary) (t : ℝ),
      ‖charFun (ν w : Measure ℝ) t‖ ^ 2 * (1 + w.val.2.2.2 * t ^ 2) ≤ 1)
    (R : ℝ) : Tendsto (fun w => (ν w : Measure ℝ).real (Icc (-R) R))
      (cocompact Boundary) (𝓝 0) := by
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
  let K : Set Boundary := {w | |w.val.2.2.1| ≤ M ∧ w.val.2.2.2 ≤ M}
  have hK : IsCompact K := Boundary.isCompact_gamma1_delta_le M
  have hOut : ∀ᶠ w : Boundary in cocompact Boundary, w ∉ K :=
    mem_cocompact.mpr ⟨K, hK, subset_rfl⟩
  filter_upwards [hOut] with w hw
  rw [dist_zero_right, Real.norm_of_nonneg measureReal_nonneg]
  by_cases hδ : D ≤ w.val.2.2.2
  · have hChi' (t : ℝ) : ‖charFun (ν w : Measure ℝ) t‖ ^ 2 * (1 + D * t ^ 2) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right hδ (sq_nonneg t)))
        (sq_nonneg _)).trans (hChi w t)
    have hh := (compact_mass_le_gaussianEnvelope hD hChi' hR).trans_lt (hk _ le_rfl)
    exact (mul_lt_mul_iff_of_pos_left hG).mp (by simpa only [mul_comm ε] using hh)
  · have hm : M < |w.val.2.2.1| := by
      apply lt_of_not_ge
      intro hg
      exact hw ⟨hg, (lt_of_not_ge hδ).le.trans (le_max_left _ _)⟩
    have hSub : Icc (-R) R ⊆ {x : ℝ | A ^ 2 ≤ (x - w.val.2.2.1) ^ 2} := by
      intro x hx
      have hR' := abs_le.mpr hx
      have hdist : A ≤ |x - w.val.2.2.1| := by
        have ht : |w.val.2.2.1| ≤ |x - w.val.2.2.1| + |x| := by
          have hh := abs_sub_le w.val.2.2.1 x 0
          simpa only [sub_zero, abs_sub_comm w.val.2.2.1 x] using hh
        have hh := le_max_right D (R + A)
        change R + A ≤ M at hh
        linarith
      change A ^ 2 ≤ (x - w.val.2.2.1) ^ 2
      simpa only [sq_abs] using (sq_le_sq₀ hA.le (abs_nonneg _)).mpr hdist
    have hh := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun x : ℝ => sq_nonneg (x - w.val.2.2.1)) (hV w).1 (A ^ 2)
    rw [(hV w).2] at hh
    have hh' : A ^ 2 * (ν w : Measure ℝ).real (Icc (-R) R) ≤ w.val.2.2.2 :=
      (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hSub))
        (sq_nonneg _)).trans hh
    have hεA : D + 1 = A ^ 2 * ε := by rw [hA2]; field_simp [hε.ne']
    apply (mul_lt_mul_iff_of_pos_left (by positivity : 0 < A ^ 2)).mp
    exact hh'.trans_lt (by rw [← hεA]; linarith only [lt_of_not_ge hδ])

namespace OrbitalBoundary

/-- The first-row orbital β = 2 law satisfies the compact-escape input. -/
theorem scalarBoundaryEscape : ScalarBoundaryEscape := by
  intro R
  exact boundary_scalar_compact_escape boundaryScalarLaw boundaryScalarLaw_centeredSecondMoment
    boundaryScalarLaw_charFun_sq R

theorem boundaryClassificationInput_of_orbital_and_fourier
    (hFourier : BoundaryFourierIdentification) : BoundaryClassificationInput := by
  apply boundaryClassificationInput_of_orbital _ scalarBoundaryEscape hFourier
  intro k
  rw [orbitalAdjacent_eq_spectralLink]
  exact SpectralLink.mapsC0_canonical k

end OrbitalBoundary

end HuaPickrell
