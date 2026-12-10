module

public import OrbitalBeta.Draft.Definitions
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Normed.Group.InfiniteSum



@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology BigOperators
namespace OrbitalBeta.Foundations
open Draft

theorem summable_centered_complexLog {z : ℕ → ℂ}
    (hz : Summable (fun k => ‖z k‖^2)) :
    Summable (fun k => z k - Complex.log (1 + z k)) := by
  apply hz.of_norm_bounded_eventually_nat
  have he : ∀ᶠ k in atTop, ‖z k‖^2 < 1 / 4 :=
    hz.tendsto_atTop_zero.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [he] with k hk
  have hn : ‖z k‖ < 1 / 2 := by nlinarith [norm_nonneg (z k)]
  have hn1 : ‖z k‖ < 1 := by linarith
  have hi : (1 - ‖z k‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith : 0 < 1 - ‖z k‖) two_pos]
    linarith
  calc
    ‖z k - Complex.log (1 + z k)‖ = ‖Complex.log (1 + z k) - z k‖ := norm_sub_rev _ _
    _ ≤ ‖z k‖^2 * (1 - ‖z k‖)⁻¹ / 2 := Complex.norm_log_one_add_sub_self_le hn1
    _ ≤ ‖z k‖^2 := by
      have := mul_le_mul_of_nonneg_left hi (sq_nonneg ‖z k‖)
      linarith

def gammaLog (a θ x : ℝ) : ℂ :=
  (θ : ℂ) * ((-Complex.I * (a : ℂ) * (x : ℂ) / (θ : ℂ)) -
    Complex.log (1 + (-Complex.I * (a : ℂ) * (x : ℂ) / (θ : ℂ))))

theorem gammaFactor_eq_exp_gammaLog (a θ x : ℝ) (hθ : θ ≠ 0) :
    gammaFactor a θ x = Complex.exp (gammaLog a θ x) := by
  have hb : 1 - Complex.I * (a : ℂ) * (x : ℂ) / (θ : ℂ) ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp [Complex.div_re, Complex.normSq_ofReal] at hr
  unfold gammaFactor gammaLog
  rw [Complex.cpow_def_of_ne_zero hb, ← Complex.exp_sub]
  congr 1
  rw [show (1 : ℂ) + -Complex.I * (a : ℂ) * (x : ℂ) / (θ : ℂ) =
    1 - Complex.I * (a : ℂ) * (x : ℂ) / (θ : ℂ) by ring]
  field_simp [show (θ : ℂ) ≠ 0 by exact_mod_cast hθ]

theorem summable_gammaLog {a : ℕ → ℝ} (ha : Summable (fun k => (a k)^2))
    (θ x : ℝ) : Summable (fun k => gammaLog (a k) θ x) := by
  have hz : Summable (fun k => ‖-Complex.I * (a k : ℂ) * (x : ℂ) / (θ : ℂ)‖^2) := by
    convert ha.mul_right (|x|^2 / |θ|^2) using 1
    funext k
    simp only [norm_div, norm_mul, norm_neg, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, one_mul, div_pow, mul_pow, sq_abs]
    ring
  exact (summable_centered_complexLog hz).mul_left (θ : ℂ)

theorem hasProd_gammaFactor {a : ℕ → ℝ} (ha : Summable (fun k => (a k)^2))
    (θ x : ℝ) (hθ : θ ≠ 0) :
    HasProd (fun k => gammaFactor (a k) θ x)
      (Complex.exp (∑' k, gammaLog (a k) θ x)) := by
  exact (summable_gammaLog ha θ x).hasSum.cexp.congr_fun
    fun k => gammaFactor_eq_exp_gammaLog (a k) θ x hθ

theorem multipliable_gammaFactor {a : ℕ → ℝ} (ha : Summable (fun k => (a k)^2))
    (θ x : ℝ) (hθ : θ ≠ 0) : Multipliable (fun k => gammaFactor (a k) θ x) :=
  (hasProd_gammaFactor ha θ x hθ).multipliable

theorem tprod_gammaFactor_eq_exp {a : ℕ → ℝ} (ha : Summable (fun k => (a k)^2))
    (θ x : ℝ) (hθ : θ ≠ 0) :
    (∏' k, gammaFactor (a k) θ x) = Complex.exp (∑' k, gammaLog (a k) θ x) :=
  (hasProd_gammaFactor ha θ x hθ).tprod_eq

theorem tprod_gammaFactor_ne_zero {a : ℕ → ℝ} (ha : Summable (fun k => (a k)^2))
    (θ x : ℝ) (hθ : θ ≠ 0) : (∏' k, gammaFactor (a k) θ x) ≠ 0 := by
  rw [tprod_gammaFactor_eq_exp ha θ x hθ]
  exact Complex.exp_ne_zero _

theorem tendsto_gammaFactor_prod {a : ℕ → ℝ} (ha : Summable (fun k => (a k)^2))
    (θ x : ℝ) (hθ : θ ≠ 0) :
    Tendsto (fun m => ∏ k ∈ Finset.range m, gammaFactor (a k) θ x) atTop
      (𝓝 (∏' k, gammaFactor (a k) θ x)) :=
  (multipliable_gammaFactor ha θ x hθ).hasProd.tendsto_prod_nat

theorem characteristicProductsConverge (t : PositiveTheta) (ω : Omega) :
    CharacteristicProductsConverge t ω := by
  intro x
  constructor
  · exact multipliable_gammaFactor ω.plus_sq_summable t.val x t.property.ne'
  · apply multipliable_gammaFactor (θ := t.val) (x := x) (hθ := t.property.ne')
    simpa only [neg_sq] using ω.minus_sq_summable

end OrbitalBeta.Foundations
