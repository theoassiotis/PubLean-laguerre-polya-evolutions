module

public import HuaPickrell.ScalarGaugeBounds
public import HuaPickrell.ScalarGaugeBridgeDerivative
import Mathlib.Tactic

/-! Scalar start derivatives and their compact-source integrable envelopes. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace HuaPickrell.ScalarGauge

/-- Explicit initial-endpoint derivative in the Lamperti coordinate. -/
def additiveDensityStartDerivative (c d : ℝ) (t : Time) (x y : ℝ) : ℝ :=
  Real.exp (primitive c d y - primitive c d x) * heatDensity t x y *
    ((-beta c d x / 2 + (y - x) / (2 * (t : ℝ))) * bridgeExpectation (potential c d) t x y +
      bridgeExpectationStartDerivative (potential c d) (potentialDerivative c d) t x y)

def densityStartDerivative (c d : ℝ) (t : Time) (x y : ℝ) : ℝ :=
  additiveDensityStartDerivative c d t (Real.arsinh x) (Real.arsinh y) /
    (Real.cosh (Real.arsinh x) * Real.cosh (Real.arsinh y))

theorem hasDerivAt_heatDensity_start {t : Time} (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (fun z => heatDensity t z y) (heatDensity t x y * ((y - x) / (2 * (t : ℝ)))) x := by
  have h₀ : HasDerivAt (fun z : ℝ => y - z) (-1 : ℝ) x := by
    simpa only [id_eq] using (hasDerivAt_id x).const_sub y
  have h := (((h₀.pow 2).neg.div_const (4 * (t : ℝ))).exp).const_mul (heatPrefactor t)
  convert h using 1
  · funext z
    simp only [heatDensity_formula, heatPrefactor, Pi.neg_apply, Pi.pow_apply]
  · simp only [heatDensity_formula, heatPrefactor, Pi.neg_apply, Pi.pow_apply]
    push_cast
    have hτ : (t : ℝ) ≠ 0 := (show (0 : ℝ) < t from ht).ne'
    field_simp [hτ]
    ring

theorem hasDerivAt_additiveDensity_start (c d : ℝ) {t : Time} (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (fun z => additiveDensity c d t z y) (additiveDensityStartDerivative c d t x y) x := by
  have hP := ((hasDerivAt_const x (primitive c d y)).sub (hasDerivAt_primitive c d x)).exp
  have hH := hasDerivAt_heatDensity_start ht x y
  have hF := hasDerivAt_bridgeExpectation_start (potential c d) (potentialDerivative c d)
    (hasDerivAt_potential c d) (continuous_potentialDerivative c d)
    (abs_potential_le c d) (abs_potentialDerivative_le c d) t x y
  convert (hP.mul hH).mul hF using 1 <;> try rfl
  unfold additiveDensityStartDerivative
  simp only [Pi.sub_apply, Pi.mul_apply]
  ring

theorem hasDerivAt_density_start (c d : ℝ) {t : Time} (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (fun z => density c d t z y) (densityStartDerivative c d t x y) x := by
  have h := ((hasDerivAt_additiveDensity_start c d ht (Real.arsinh x) (Real.arsinh y)).comp x
    (hasDerivAt_arsinh_jacobian x)).div_const (Real.cosh (Real.arsinh y))
  convert h using 1 <;> try rfl
  unfold densityStartDerivative
  field_simp [(Real.cosh_pos (Real.arsinh x)).ne', (Real.cosh_pos (Real.arsinh y)).ne']

theorem continuous_additiveDensityStartDerivative (c d : ℝ) (t : Time) :
    Continuous (fun p : ℝ × ℝ => additiveDensityStartDerivative c d t p.1 p.2) := by
  have hB := continuous_primitive c d
  have hb := continuous_beta c d
  have hH := continuous_heatDensity t
  have hF := continuous_bridgeExpectation _ (continuous_potential c d) (abs_potential_le c d) t
  have hD := continuous_bridgeExpectationStartDerivative (potential c d) (potentialDerivative c d)
    (continuous_potential c d) (continuous_potentialDerivative c d)
    (abs_potential_le c d) (abs_potentialDerivative_le c d) t
  unfold additiveDensityStartDerivative
  fun_prop

theorem continuous_densityStartDerivative (c d : ℝ) (t : Time) :
    Continuous (fun p : ℝ × ℝ => densityStartDerivative c d t p.1 p.2) := by
  have h₁ := Real.continuous_arsinh.comp (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))
  have h₂ := Real.continuous_arsinh.comp (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))
  exact ((continuous_additiveDensityStartDerivative c d t).comp (h₁.prodMk h₂)).div
    ((Real.continuous_cosh.comp h₁).mul (Real.continuous_cosh.comp h₂))
    (fun p => (mul_pos (Real.cosh_pos (Real.arsinh p.1)) (Real.cosh_pos (Real.arsinh p.2))).ne')

theorem continuous_deriv_density_start (c d : ℝ) {t : Time} (ht : 0 < t) :
    Continuous (fun p : ℝ × ℝ => deriv (fun z => density c d t z p.2) p.1) := by
  simpa only [(hasDerivAt_density_start c d ht _ _).deriv] using continuous_densityStartDerivative c d t

theorem abs_additiveDensityStartDerivative_bound (c d : ℝ) {t : Time} (ht : 0 < t) (x y : ℝ) :
    |additiveDensityStartDerivative c d t x y| ≤
      densityEnvelopeConstant c d t * Real.exp (-(y - x) ^ 2 / (8 * (t : ℝ))) *
       (driftBound c d / 2 + |y - x| / (2 * (t : ℝ)) + (t : ℝ) * potentialDerivativeBound c d) := by
  let τ : ℝ := t
  let H := Real.exp (primitive c d y - primitive c d x) * heatDensity t x y
  let J := bridgeExpectation (potential c d) t x y
  let J' := bridgeExpectationStartDerivative (potential c d) (potentialDerivative c d) t x y
  let Q := -beta c d x / 2 + (y - x) / (2 * τ)
  let E := Real.exp (τ * potentialBound c d)
  let A := driftBound c d / 2 + |y - x| / (2 * τ)
  let D := τ * potentialDerivativeBound c d
  have hH : 0 ≤ H := mul_nonneg (Real.exp_nonneg _) (heatDensity_pos ht _ _).le
  have hj := bridgeExpectation_bounds _ (continuous_potential c d) (abs_potential_le c d) t x y
  have hJpos : 0 ≤ J := (Real.exp_nonneg _).trans hj.1
  have hJ : |J| ≤ E := (abs_of_nonneg hJpos).trans_le hj.2
  have hJ' : |J'| ≤ D * E := abs_bridgeExpectationStartDerivative_le _ _
    (abs_potential_le c d) (abs_potentialDerivative_le c d) t x y
  have hQ : |Q| ≤ A := by
    unfold Q A
    have hden : 0 ≤ 2 * τ := mul_nonneg (by norm_num) t.coe_nonneg
    exact (abs_add_le _ _).trans <| by
      rw [abs_div, abs_div, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hden]
      exact add_le_add
        (div_le_div_of_nonneg_right (abs_beta_le c d x) (by norm_num : (0 : ℝ) ≤ 2)) le_rfl
  have hB : H * E ≤ densityEnvelopeConstant c d t * Real.exp (-(y - x) ^ 2 / (8 * τ)) :=
    gaugeGaussian_bound c d ht x y
  have hD : 0 ≤ D := by
    unfold D potentialDerivativeBound driftBound
    have hτ := t.coe_nonneg
    positivity
  change |H * (Q * J + J')| ≤
    (densityEnvelopeConstant c d t * Real.exp (-(y - x) ^ 2 / (8 * τ))) * (A + D)
  rw [abs_mul, abs_of_nonneg hH]
  calc
    _ ≤ H * (A * E + D * E) := by
      apply mul_le_mul_of_nonneg_left _ hH
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      exact add_le_add (mul_le_mul hQ hJ (abs_nonneg _) ((abs_nonneg Q).trans hQ)) hJ'
    _ = (H * E) * (A + D) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hB (add_nonneg ((abs_nonneg Q).trans hQ) hD)

theorem gaussian_shift (ρ : ℝ) (hρ : 0 ≤ ρ) (R u v : ℝ)
    (hu : |u| ≤ R) :
    Real.exp (-ρ * (v - u) ^ 2) ≤ Real.exp (ρ * R ^ 2) * Real.exp (-(ρ / 2) * v ^ 2) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hR : u ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs u]
    exact pow_le_pow_left₀ (abs_nonneg _) hu _
  have hv : v ^ 2 ≤ 2 * (v - u) ^ 2 + 2 * R ^ 2 := by
    nlinarith only [sq_nonneg (v - 2 * u), hR]
  have h := mul_le_mul_of_nonneg_left hv (div_nonneg hρ (by norm_num : (0 : ℝ) ≤ 2))
  nlinarith only [h]

private theorem integrable_affineAbs_gaussian (a b κ : ℝ) (hκ : 0 < κ) :
    Integrable (fun u : ℝ => (a + b * |u|) * Real.exp (-κ * u ^ 2)) volume := by
  have hi : Integrable (fun u : ℝ => |u| * Real.exp (-κ * u ^ 2)) volume := by
    have hi := (integrable_mul_exp_neg_mul_sq hκ).norm
    convert hi using 1
    funext u
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h := ((integrable_exp_neg_mul_sq hκ).const_mul a).add (hi.const_mul b)
  convert h using 1
  funext u
  simp only [Pi.add_apply]
  ring

/-- The physical first-start derivative has a Lebesgue-integrable envelope
uniformly for starts in any given compact interval. -/
theorem density_startDerivative_envelope (c d : ℝ) {t : Time} (ht : 0 < t) (a b : ℝ) :
    ∃ G : ℝ → ℝ, Integrable G volume ∧ (∀ y, 0 ≤ G y) ∧
      ∀ x ∈ Icc a b, ∀ y, ‖deriv (fun z => density c d t z y) x‖ ≤ G y := by
  let τ : ℝ := t
  let ρ : ℝ := (8 * τ)⁻¹
  let R : ℝ := |Real.arsinh a| + |Real.arsinh b|
  let A : ℝ := driftBound c d / 2 + R / (2 * τ) + τ * potentialDerivativeBound c d
  let B : ℝ := (2 * τ)⁻¹
  let K := densityEnvelopeConstant c d t
  let G₀ := fun u : ℝ => (A + B * |u|) * Real.exp (-(ρ / 2) * u ^ 2)
  let G := fun y => (K * Real.exp (ρ * R ^ 2)) *
    (G₀ (Real.arsinh y) / Real.cosh (Real.arsinh y))
  have hτ : 0 < τ := ht
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hA : 0 ≤ A := by unfold A R potentialDerivativeBound driftBound; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hK : 0 ≤ K := densityEnvelopeConstant_nonneg c d t
  have hG (y : ℝ) : 0 ≤ G y := by
    unfold G G₀
    positivity
  refine ⟨G, (integrable_arsinh_jacobian
    (integrable_affineAbs_gaussian A B (ρ / 2) (by positivity))).const_mul _, hG, ?_⟩
  intro x hx y
  let u := Real.arsinh x
  let v := Real.arsinh y
  have hu : |u| ≤ R := by
    have hax : Real.arsinh a ≤ u := Real.arsinh_strictMono.monotone hx.1
    have hxb : u ≤ Real.arsinh b := Real.arsinh_strictMono.monotone hx.2
    apply abs_le.mpr
    constructor
    · exact (by unfold R; linarith only [abs_nonneg (Real.arsinh b)] : -R ≤ -|Real.arsinh a|).trans
        ((neg_abs_le _).trans hax)
    · exact hxb.trans ((le_abs_self _).trans
        (by unfold R; linarith only [abs_nonneg (Real.arsinh a)] : |Real.arsinh b| ≤ R))
  have hvu : |v - u| ≤ |v| + R := (abs_sub _ _).trans (add_le_add le_rfl hu)
  have hF :
      driftBound c d / 2 + |v - u| / (2 * τ) + τ * potentialDerivativeBound c d ≤ A + B * |v| := by
    have h := div_le_div_of_nonneg_right hvu (show 0 ≤ 2 * τ by positivity)
    calc
      _ ≤ driftBound c d / 2 + (|v| + R) / (2 * τ) + τ * potentialDerivativeBound c d :=
        add_le_add (add_le_add le_rfl h) le_rfl
      _ = _ := by unfold A B; ring
  have hExp : Real.exp (-(v - u) ^ 2 / (8 * τ)) ≤
      Real.exp (ρ * R ^ 2) * Real.exp (-(ρ / 2) * v ^ 2) := by
    convert gaussian_shift ρ hρ.le R u v hu using 2
    unfold ρ
    ring
  have huCos := Real.cosh_pos u
  have hvCos := Real.cosh_pos v
  have hphys :
      |densityStartDerivative c d t x y| ≤ |additiveDensityStartDerivative c d t u v| / Real.cosh v := by
    rw [densityStartDerivative, abs_div]
    change |additiveDensityStartDerivative c d t u v| / |Real.cosh u * Real.cosh v| ≤ _
    rw [abs_of_pos (mul_pos huCos hvCos)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hvCos
      (le_mul_of_one_le_left hvCos.le (Real.one_le_cosh u))
  rw [(hasDerivAt_density_start c d ht x y).deriv, Real.norm_eq_abs]
  apply hphys.trans
  apply (div_le_iff₀ hvCos).mpr
  calc
    _ ≤ (K * Real.exp (-(v - u) ^ 2 / (8 * τ))) *
        (driftBound c d / 2 + |v - u| / (2 * τ) + τ * potentialDerivativeBound c d) :=
      abs_additiveDensityStartDerivative_bound c d ht u v
    _ ≤ (K * (Real.exp (ρ * R ^ 2) * Real.exp (-(ρ / 2) * v ^ 2))) * (A + B * |v|) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hExp hK) hF
      · exact add_nonneg
          (add_nonneg (by unfold driftBound; positivity)
            (div_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) hτ.le)))
          (mul_nonneg hτ.le (by unfold potentialDerivativeBound driftBound; positivity))
      · exact mul_nonneg hK (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
    _ = G y * Real.cosh v := by
      change _ = ((K * Real.exp (ρ * R ^ 2)) * (G₀ v / Real.cosh v)) * Real.cosh v
      unfold G₀
      field_simp [hvCos.ne']

end HuaPickrell.ScalarGauge
