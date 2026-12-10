module

public import OrbitalBeta.Foundations.CharacteristicProducts
public import OrbitalBeta.Foundations.GammaTransform

 
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators
namespace OrbitalBeta.Foundations
open Draft

def laplaceGammaFactor (a θ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(a : ℂ)*z) / (1-(a : ℂ)*z/(θ : ℂ))^(θ : ℂ)

def laplaceGammaLog (a θ : ℝ) (z : ℂ) : ℂ :=
  (θ : ℂ)*(-(a : ℂ)*z/(θ : ℂ)-Complex.log (1-(a : ℂ)*z/(θ : ℂ)))

def diagonalLaplaceProduct (t : PositiveTheta) (ω : Omega) (z : ℂ) : ℂ :=
  Complex.exp ((ω.gamma1 : ℂ)*z+(ω.gamma2 : ℂ)*z^2/(2*(t.val : ℂ))) *
    (∏' k, laplaceGammaFactor (ω.alphaPlus k) t.val z) *
    ∏' k, laplaceGammaFactor (-ω.alphaMinus k) t.val z

theorem summable_laplaceGammaLog {a : ℕ → ℝ} (ha : Summable (fun k => (a k)^2))
    (θ : ℝ) (z : ℂ) : Summable (fun k => laplaceGammaLog (a k) θ z) := by
  have hz : Summable (fun k => ‖-(a k : ℂ)*z/(θ : ℂ)‖^2) := by
    convert ha.mul_right (‖z‖^2/|θ|^2) using 1
    funext k
    simp only [norm_div, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      div_pow, mul_pow, sq_abs]
    ring
  have h := (summable_centered_complexLog hz).mul_left (θ : ℂ)
  simpa only [laplaceGammaLog, sub_eq_add_neg, neg_mul, neg_div] using h

theorem laplaceGammaFactor_eq_exp_log (a θ : ℝ) (z : ℂ) (hθ : θ ≠ 0)
    (hb : 1-(a : ℂ)*z/(θ : ℂ) ≠ 0) :
    laplaceGammaFactor a θ z = Complex.exp (laplaceGammaLog a θ z) := by
  unfold laplaceGammaFactor laplaceGammaLog
  rw [Complex.cpow_def_of_ne_zero hb, ← Complex.exp_sub]
  congr 1
  field_simp [show (θ : ℂ) ≠ 0 by exact_mod_cast hθ]

theorem laplaceGamma_base_ne_zero {a θ : ℝ} (hθ : 0 < θ) {z : ℂ}
    (hz : a*z.re < θ) : 1-(a : ℂ)*z/(θ : ℂ) ≠ 0 := by
  have hp : 0 < (1-(a : ℂ)*z/(θ : ℂ)).re := by
    simp only [Complex.sub_re, Complex.one_re, Complex.div_ofReal_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact sub_pos.mpr ((div_lt_one hθ).mpr hz)
  intro h
  simp only [h, Complex.zero_re, lt_self_iff_false] at hp

theorem hasProd_laplaceGammaFactor {a : ℕ → ℝ} (ha : Summable (fun k => (a k)^2))
    {θ : ℝ} (hθ : θ ≠ 0) (z : ℂ) (hb : ∀ k, 1-(a k : ℂ)*z/(θ : ℂ) ≠ 0) :
    HasProd (fun k => laplaceGammaFactor (a k) θ z)
      (Complex.exp (∑' k, laplaceGammaLog (a k) θ z)) :=
  (summable_laplaceGammaLog ha θ z).hasSum.cexp.congr_fun
    fun k => laplaceGammaFactor_eq_exp_log (a k) θ z hθ (hb k)

theorem tendsto_laplaceGammaFactor_prod {a : ℕ → ℝ} (ha : Summable (fun k => (a k)^2))
    {θ : ℝ} (hθ : θ ≠ 0) (z : ℂ) (hb : ∀ k, 1-(a k : ℂ)*z/(θ : ℂ) ≠ 0) :
    Tendsto (fun n => ∏ k ∈ Finset.range n, laplaceGammaFactor (a k) θ z) atTop
      (𝓝 (∏' k, laplaceGammaFactor (a k) θ z)) :=
  (hasProd_laplaceGammaFactor ha hθ z hb).multipliable.hasProd.tendsto_prod_nat

theorem complexMGF_centered_scaled_gammaMeasure {θ : ℝ} (hθ : 0 < θ)
    (a : ℝ) (z : ℂ) (hz : a*z.re < θ) :
    complexMGF (fun y : ℝ => a*(y-1)) (gammaMeasure θ θ) z = laplaceGammaFactor a θ z := by
  have hfun (y : ℝ) : Complex.exp (z*(a*(y-1) : ℝ)) =
      Complex.exp (-(a : ℂ)*z)*Complex.exp (((a : ℂ)*z)*(y : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  unfold complexMGF
  simp_rw [hfun]
  rw [integral_const_mul]
  change Complex.exp (-(a : ℂ)*z)*complexMGF id (gammaMeasure θ θ) ((a : ℂ)*z) = _
  rw [complexMGF_id_gammaMeasure hθ hθ (by simpa using hz)]
  unfold laplaceGammaFactor
  rw [Complex.cpow_neg]
  rfl

theorem omega_signed_alpha_mul_re_lt (t : PositiveTheta) (ω : Omega) (z : ℂ)
    (hz : |z.re| *max (ω.alphaPlus 0) (ω.alphaMinus 0) < t.val) (sign : Bool) (k : ℕ) :
    (if sign then ω.alphaPlus k else -ω.alphaMinus k)*z.re < t.val := by
  have hbound : |if sign then ω.alphaPlus k else -ω.alphaMinus k| ≤
      max (ω.alphaPlus 0) (ω.alphaMinus 0) := by
    cases sign
    · simp only [Bool.false_eq_true, ite_false, abs_neg, abs_of_nonneg (ω.minus_nonneg k)]
      exact (ω.minus_antitone (Nat.zero_le k)).trans (le_max_right _ _)
    · simp only [ite_true, abs_of_nonneg (ω.plus_nonneg k)]
      exact (ω.plus_antitone (Nat.zero_le k)).trans (le_max_left _ _)
  calc
    _ ≤ |(if sign then ω.alphaPlus k else -ω.alphaMinus k)*z.re| := le_abs_self _
    _ = |z.re| *|if sign then ω.alphaPlus k else -ω.alphaMinus k| := by rw [abs_mul, mul_comm]
    _ ≤ |z.re| *max (ω.alphaPlus 0) (ω.alphaMinus 0) :=
      mul_le_mul_of_nonneg_left hbound (abs_nonneg _)
    _ < _ := hz

theorem diagonalLaplaceProductsConverge (t : PositiveTheta) (ω : Omega) (z : ℂ)
    (hz : |z.re| *max (ω.alphaPlus 0) (ω.alphaMinus 0) < t.val) :
    Multipliable (fun k => laplaceGammaFactor (ω.alphaPlus k) t.val z) ∧
      Multipliable (fun k => laplaceGammaFactor (-ω.alphaMinus k) t.val z) := by
  constructor
  · exact (hasProd_laplaceGammaFactor ω.plus_sq_summable t.property.ne' z
      (fun k => laplaceGamma_base_ne_zero t.property
        (omega_signed_alpha_mul_re_lt t ω z hz true k))).multipliable
  · exact (hasProd_laplaceGammaFactor (a := fun k => -ω.alphaMinus k)
      (by simpa only [neg_sq] using ω.minus_sq_summable)
      t.property.ne' z (fun k => laplaceGamma_base_ne_zero t.property
        (omega_signed_alpha_mul_re_lt t ω z hz false k))).multipliable

theorem laplaceGammaFactor_mul_I (a θ x : ℝ) :
    laplaceGammaFactor a θ ((x : ℂ)*Complex.I) = gammaFactor a θ x := by
  unfold laplaceGammaFactor gammaFactor
  congr 1
  · congr 1
    ring
  · congr 1
    ring

theorem diagonalLaplaceProduct_mul_I (t : PositiveTheta) (ω : Omega) (x : ℝ) :
    diagonalLaplaceProduct t ω ((x : ℂ)*Complex.I) = characteristic ω (.finite t) x := by
  unfold diagonalLaplaceProduct characteristic
  simp only [laplaceGammaFactor_mul_I]
  congr 2
  congr 1
  rw [mul_pow, Complex.I_sq]
  ring

end OrbitalBeta.Foundations
