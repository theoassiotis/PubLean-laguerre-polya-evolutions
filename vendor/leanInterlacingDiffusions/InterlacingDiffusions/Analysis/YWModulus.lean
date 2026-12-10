module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Tactic

/-! Analytic preparation for the general Yamada--Watanabe modulus.
Source: Assiotis--O'Connell--Warren, arXiv:1607.07182v3, Appendix 5.1,
(YW) and Proposition 5.2. The continuous-curvature construction below is an
intermediate analytic lemma; deriving its input from reciprocal divergence
is a separate obligation. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal ContDiff
namespace InterlacingDiffusions.Analysis

/-- The source modulus hypothesis, with its improper integral expressed by
arbitrarily large integrals on compact positive intervals. -/
structure YWModulusData (ρ : ℝ → ℝ) : Prop where
  positive : ∀ x, 0 < x → 0 < ρ x
  monotone : MonotoneOn ρ (Ioi 0)
  reciprocal_diverges : ∀ b, 0 < b → ∀ M : ℝ, ∃ a, 0 < a ∧ a < b ∧
    M < ∫ x in a..b, 1 / ρ x

/-- A literal continuous curvature density. Its existence is not asserted by
this record. In particular it is not a disguised YW test-family premise. -/
structure YWCurvature where
  density : ℝ → ℝ
  continuous : Continuous density
  nonnegative : ∀ x, 0 ≤ density x
  radius : ℝ≥0
  positive_radius : 0 < (radius : ℝ)
  support_positive : ∀ x, x ≤ 0 → density x = 0
  support_radius : ∀ x, (radius : ℝ) ≤ x → density x = 0
  mass_one : (∫ x in (0 : ℝ)..(radius : ℝ), density x) = 1

/-- Even reflection of the positive curvature density. -/
def YWCurvature.evenDensity (K : YWCurvature) (x : ℝ) : ℝ := K.density |x|

/-- The actual derivative of the smooth absolute-value approximation. -/
def YWCurvature.slope (K : YWCurvature) (x : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..x, K.evenDensity u

/-- The actual smooth approximation; both integrations are ordinary Lebesgue
interval integrals. -/
def YWCurvature.test (K : YWCurvature) (x : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..x, K.slope u

namespace YWCurvature

lemma continuous_evenDensity (K : YWCurvature) : Continuous K.evenDensity :=
  K.continuous.comp continuous_abs

lemma evenDensity_nonneg (K : YWCurvature) (x : ℝ) : 0 ≤ K.evenDensity x :=
  K.nonnegative |x|

lemma evenDensity_neg (K : YWCurvature) (x : ℝ) : K.evenDensity (-x) = K.evenDensity x := by
  simp [evenDensity]

lemma slope_hasDerivAt (K : YWCurvature) (x : ℝ) :
    HasDerivAt K.slope (K.evenDensity x) x :=
  (K.continuous_evenDensity.integral_hasStrictDerivAt 0 x).hasDerivAt

lemma deriv_slope (K : YWCurvature) : deriv K.slope = K.evenDensity :=
  funext fun x => (K.slope_hasDerivAt x).deriv

lemma continuous_slope (K : YWCurvature) : Continuous K.slope :=
  (show Differentiable ℝ K.slope from fun x => (K.slope_hasDerivAt x).differentiableAt).continuous

lemma test_hasDerivAt (K : YWCurvature) (x : ℝ) :
    HasDerivAt K.test (K.slope x) x :=
  (K.continuous_slope.integral_hasStrictDerivAt 0 x).hasDerivAt

lemma deriv_test (K : YWCurvature) : deriv K.test = K.slope :=
  funext fun x => (K.test_hasDerivAt x).deriv

lemma iteratedDeriv_two_test (K : YWCurvature) : iteratedDeriv 2 K.test = K.evenDensity := by
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero, K.deriv_test, K.deriv_slope]

lemma contDiff_slope (K : YWCurvature) : ContDiff ℝ 1 K.slope := by
  rw [contDiff_one_iff_deriv, K.deriv_slope]
  exact ⟨fun x => (K.slope_hasDerivAt x).differentiableAt, K.continuous_evenDensity⟩

lemma contDiff_test (K : YWCurvature) : ContDiff ℝ 2 K.test := by
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv, K.deriv_test]
  exact ⟨fun x => (K.test_hasDerivAt x).differentiableAt, by simp, K.contDiff_slope⟩

@[simp] lemma slope_zero (K : YWCurvature) : K.slope 0 = 0 := by simp [slope]
@[simp] lemma test_zero (K : YWCurvature) : K.test 0 = 0 := by simp [test]

lemma slope_neg (K : YWCurvature) (x : ℝ) : K.slope (-x) = -K.slope x := by
  have h := intervalIntegral.integral_comp_neg (f := K.evenDensity) (a := (0 : ℝ)) (b := x)
  simp only [K.evenDensity_neg, neg_zero] at h
  change (∫ u in (0 : ℝ)..-x, K.evenDensity u) = -(∫ u in (0 : ℝ)..x, K.evenDensity u)
  rw [h, intervalIntegral.integral_symm]

lemma test_neg (K : YWCurvature) (x : ℝ) : K.test (-x) = K.test x := by
  have h := intervalIntegral.integral_comp_neg (f := K.slope) (a := (0 : ℝ)) (b := x)
  simp only [K.slope_neg, intervalIntegral.integral_neg, neg_zero] at h
  change (∫ u in (0 : ℝ)..-x, K.slope u) = ∫ u in (0 : ℝ)..x, K.slope u
  calc
    (∫ u in (0 : ℝ)..-x, K.slope u) = -(∫ u in -x..(0 : ℝ), K.slope u) :=
      intervalIntegral.integral_symm _ _
    _ = ∫ u in (0 : ℝ)..x, K.slope u := by rw [← h]; ring

lemma slope_nonneg (K : YWCurvature) (x : ℝ) (hx : 0 ≤ x) : 0 ≤ K.slope x :=
  intervalIntegral.integral_nonneg_of_forall hx K.evenDensity_nonneg

lemma slope_nonpos (K : YWCurvature) (x : ℝ) (hx : x ≤ 0) : K.slope x ≤ 0 := by
  have h := K.slope_nonneg (-x) (by linarith)
  rw [K.slope_neg] at h
  linarith

lemma slope_eq_one (K : YWCurvature) (x : ℝ) (hx : (K.radius : ℝ) ≤ x) : K.slope x = 1 := by
  have hzero : (∫ u in (K.radius : ℝ)..x, K.evenDensity u) = 0 := by
    apply intervalIntegral.integral_zero_ae
    apply Filter.Eventually.of_forall
    intro u
    intro hu
    have hu' := (uIoc_of_le hx ▸ hu).1
    rw [evenDensity, abs_of_nonneg (K.positive_radius.le.trans hu'.le)]
    exact K.support_radius u hu'.le
  have hmass : (∫ u in (0 : ℝ)..(K.radius : ℝ), K.evenDensity u) = 1 := by
    convert K.mass_one using 1
    apply intervalIntegral.integral_congr
    intro u hu
    rw [evenDensity, abs_of_nonneg (uIcc_of_le K.positive_radius.le ▸ hu).1]
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (K.continuous_evenDensity.intervalIntegrable (μ := volume) 0 K.radius)
    (K.continuous_evenDensity.intervalIntegrable (μ := volume) K.radius x)
  change (∫ u in (0 : ℝ)..x, K.evenDensity u) = 1
  linarith

lemma slope_le_one (K : YWCurvature) (x : ℝ) (hx : 0 ≤ x) : K.slope x ≤ 1 := by
  by_cases hxr : (K.radius : ℝ) ≤ x
  · exact (K.slope_eq_one x hxr).le
  · have hle := intervalIntegral.integral_mono_interval (a := (0 : ℝ)) (b := x)
      (c := (0 : ℝ)) (d := (K.radius : ℝ)) le_rfl hx (le_of_not_ge hxr)
      (Filter.Eventually.of_forall fun u => K.evenDensity_nonneg u)
      (K.continuous_evenDensity.intervalIntegrable (μ := volume) 0 K.radius)
    have hmass := K.slope_eq_one K.radius le_rfl
    exact hle.trans hmass.le

lemma slope_abs_le_one (K : YWCurvature) (x : ℝ) : |K.slope x| ≤ 1 := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg (K.slope_nonneg x hx)]
    exact K.slope_le_one x hx
  · have h := K.slope_le_one (-x) (by linarith)
    rw [K.slope_neg] at h
    rw [abs_of_nonpos (K.slope_nonpos x hx)]
    exact h

lemma test_nonneg_of_nonneg (K : YWCurvature) (x : ℝ) (hx : 0 ≤ x) : 0 ≤ K.test x := by
  apply intervalIntegral.integral_nonneg hx
  intro u hu
  exact K.slope_nonneg u hu.1

lemma test_nonneg (K : YWCurvature) (x : ℝ) : 0 ≤ K.test x := by
  rcases le_total 0 x with hx | hx
  · exact K.test_nonneg_of_nonneg x hx
  · rw [← K.test_neg x]
    exact K.test_nonneg_of_nonneg (-x) (by linarith)

lemma test_le_self_of_nonneg (K : YWCurvature) (x : ℝ) (hx : 0 ≤ x) : K.test x ≤ x := by
  have h := intervalIntegral.integral_mono_on (μ := volume) hx
    (K.continuous_slope.intervalIntegrable 0 x) (continuous_const.intervalIntegrable 0 x)
    (fun u (hu : u ∈ Icc 0 x) => K.slope_le_one u hu.1)
  simpa [test] using h

lemma test_le_abs (K : YWCurvature) (x : ℝ) : K.test x ≤ |x| := by
  rcases le_total 0 x with hx | hx
  · simpa [abs_of_nonneg hx] using K.test_le_self_of_nonneg x hx
  · have h := K.test_le_self_of_nonneg (-x) (by linarith)
    simpa [K.test_neg, abs_of_nonpos hx] using h

lemma test_ge_sub_radius_of_nonneg (K : YWCurvature) (x : ℝ) (hx : 0 ≤ x) :
    x - (K.radius : ℝ) ≤ K.test x := by
  by_cases hxr : (K.radius : ℝ) ≤ x
  · have htail : (∫ u in (K.radius : ℝ)..x, K.slope u) = x - (K.radius : ℝ) := by
      calc
        (∫ u in (K.radius : ℝ)..x, K.slope u) = ∫ _ in (K.radius : ℝ)..x, (1 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro u hu
          exact K.slope_eq_one u (uIcc_of_le hxr ▸ hu).1
        _ = x - (K.radius : ℝ) := by simp
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (K.continuous_slope.intervalIntegrable (μ := volume) 0 K.radius)
      (K.continuous_slope.intervalIntegrable (μ := volume) K.radius x)
    have hnonneg := K.test_nonneg K.radius
    change (∫ u in (0 : ℝ)..(K.radius : ℝ), K.slope u) ≥ 0 at hnonneg
    change x - (K.radius : ℝ) ≤ ∫ u in (0 : ℝ)..x, K.slope u
    linarith
  · exact (sub_nonpos.mpr (le_of_not_ge hxr)).trans (K.test_nonneg x)

lemma test_bounds (K : YWCurvature) (x : ℝ) :
    |x| - (K.radius : ℝ) ≤ K.test x ∧ K.test x ≤ |x| := by
  refine ⟨?_, K.test_le_abs x⟩
  rcases le_total 0 x with hx | hx
  · simpa [abs_of_nonneg hx] using K.test_ge_sub_radius_of_nonneg x hx
  · have h := K.test_ge_sub_radius_of_nonneg (-x) (by linarith)
    simpa [K.test_neg, abs_of_nonpos hx] using h

lemma exists_curvature_bound (K : YWCurvature) :
    ∃ C : ℝ≥0, ∀ x, ‖iteratedDeriv 2 K.test x‖ ≤ (C : ℝ) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := K.density) (s := Icc (0 : ℝ) (K.radius : ℝ)) K.continuous.continuousOn
  refine ⟨Real.toNNReal C, fun x => ?_⟩
  rw [K.iteratedDeriv_two_test]
  by_cases hx : |x| ≤ (K.radius : ℝ)
  · exact (hC |x| ⟨abs_nonneg x, hx⟩).trans (Real.le_coe_toNNReal C)
  · rw [evenDensity, K.support_radius |x| (le_of_not_ge hx), norm_zero]
    exact (Real.toNNReal C).coe_nonneg

/-- The exact factor in the actual Ito correction. This holds for arbitrary
ρ, provided only its pointwise curvature budget; no linear modulus is used. -/
lemma curvature_noise_bound (K : YWCurvature) (ρ σ : ℝ → ℝ) (c ε : ℝ)
    (hc : 0 ≤ c) (hε : 0 ≤ ε)
    (hbudget : ∀ t, 0 < t → K.density t * ρ t ≤ ε)
    (hnoise : ∀ x y, x ≠ y → (σ x - σ y) ^ 2 ≤ c * ρ |x - y|)
    (x y : ℝ) :
    (1 / 2 : ℝ) * iteratedDeriv 2 K.test (x - y) * (σ x - σ y) ^ 2 ≤ c * ε / 2 := by
  by_cases hxy : x = y
  · subst y
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero]
    positivity
  · rw [K.iteratedDeriv_two_test]
    have hκ := K.evenDensity_nonneg (x - y)
    have h1 := mul_le_mul_of_nonneg_left (hnoise x y hxy) hκ
    have h2 := mul_le_mul_of_nonneg_left
      (hbudget |x - y| (abs_pos.mpr (sub_ne_zero.mpr hxy))) hc
    dsimp [evenDensity] at h1 ⊢
    nlinarith

/-- The exact factor in the actual Ito correction. This holds for arbitrary
ρ, provided only its pointwise curvature budget; no linear modulus is used. -/
lemma curvature_noise_bound_on (K : YWCurvature) (ρ σ : ℝ → ℝ) (D : Set ℝ) (c ε : ℝ)
    (hc : 0 ≤ c) (hε : 0 ≤ ε)
    (hbudget : ∀ t, 0 < t → K.density t * ρ t ≤ ε)
    (hnoise : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → (σ x - σ y) ^ 2 ≤ c * ρ |x - y|)
    (x : ℝ) (hx : x ∈ D) (y : ℝ) (hy : y ∈ D) :
    (1 / 2 : ℝ) * iteratedDeriv 2 K.test (x - y) * (σ x - σ y) ^ 2 ≤ c * ε / 2 := by
  by_cases hxy : x = y
  · subst y
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero]
    positivity
  · rw [K.iteratedDeriv_two_test]
    have hκ := K.evenDensity_nonneg (x - y)
    have h1 := mul_le_mul_of_nonneg_left (hnoise x hx y hy hxy) hκ
    have h2 := mul_le_mul_of_nonneg_left
      (hbudget |x - y| (abs_pos.mpr (sub_ne_zero.mpr hxy))) hc
    dsimp [evenDensity] at h1 ⊢
    nlinarith

end YWCurvature
end InterlacingDiffusions.Analysis
