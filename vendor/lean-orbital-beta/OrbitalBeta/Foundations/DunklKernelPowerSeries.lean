module

public import OrbitalBeta.Foundations.HomogeneousPolynomialMultilinear
public import OrbitalBeta.Foundations.DunklComplexification
public import OrbitalBeta.Foundations.DunklTaylorSum
public import OrbitalBeta.Foundations.SymmetricDunklTaylorSum
public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.Analytic.Constructions

/-! An actual complex multilinear power series for the constructed kernel,
with infinite convergence radius. Analyticity follows by construction and
change of origin, without a multivariable holomorphy-to-analyticity premise. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Filter Set
open scoped Topology BigOperators ENNReal
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

def dunklKernelFormalSeries (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℝ) :
    FormalMultilinearSeries ℂ (σ → ℂ) ℂ := fun n =>
  homogeneousPolynomialMultilinear
    (complexifyPolynomial (dunklHomogeneousTaylor κ hκ a n)) n
    ((dunklHomogeneousTaylor_isHomogeneous κ hκ a n).map Complex.ofRealHom)

theorem dunklKernelFormalSeries_diagonal (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) (n : ℕ) (z : σ → ℂ) :
    dunklKernelFormalSeries κ hκ a n (fun _ => z) =
      dunklHomogeneousTaylorEval κ hκ a n z := by
  rw [dunklKernelFormalSeries, homogeneousPolynomialMultilinear_diagonal]
  change eval z (MvPolynomial.map Complex.ofRealHom _) = _
  rw [← eval₂_eq_eval_map]
  rfl

theorem norm_dunklKernelFormalSeries_le (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) (n : ℕ) :
    ‖dunklKernelFormalSeries κ hκ a n‖ ≤
      (((2 : ℝ)^Fintype.card σ)*spectralSize a)^n/(n.factorial : ℝ) := by
  classical
  let q := dunklHomogeneousTaylor κ hκ a n
  let B := spectralSize a^n/(n.factorial : ℝ)
  have hB : 0 ≤ B := div_nonneg (pow_nonneg (spectralSize_nonneg a) _) (by positivity)
  have hcoeff (d : σ →₀ ℕ) : ‖(complexifyPolynomial q).coeff d‖ ≤ B := by
    simpa [complexifyPolynomial, coeff_map, Complex.norm_real, Real.norm_eq_abs] using
      abs_coeff_dunklHomogeneousTaylor_le κ hκ a n d
  have hcard : ((complexifyPolynomial q).support.card : ℝ) ≤
      ((2 : ℝ)^Fintype.card σ)^n := by
    apply (Nat.cast_le.mpr (Finset.card_le_card (support_map_subset Complex.ofRealHom q))).trans
    exact_mod_cast card_support_homogeneous_le_geometric q
      (dunklHomogeneousTaylor_isHomogeneous κ hκ a n)
  have hn := norm_homogeneousPolynomialMultilinear_le (complexifyPolynomial q) n
    ((dunklHomogeneousTaylor_isHomogeneous κ hκ a n).map Complex.ofRealHom)
  change ‖dunklKernelFormalSeries κ hκ a n‖ ≤ _ at hn
  calc
    _ ≤ ∑ d ∈ (complexifyPolynomial q).support, ‖(complexifyPolynomial q).coeff d‖ := hn
    _ ≤ ∑ _d ∈ (complexifyPolynomial q).support, B := Finset.sum_le_sum fun d _ => hcoeff d
    _ = ((complexifyPolynomial q).support.card : ℝ)*B := by simp
    _ ≤ ((2 : ℝ)^Fintype.card σ)^n*B := mul_le_mul_of_nonneg_right hcard hB
    _ = _ := by dsimp [B]; rw [mul_pow]; ring

theorem dunklKernelFormalSeries_radius (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℝ) :
    (dunklKernelFormalSeries κ hκ a).radius = ∞ := by
  apply FormalMultilinearSeries.radius_eq_top_of_summable_norm
  intro r
  apply Summable.of_norm_bounded
    (Real.summable_pow_div_factorial (((2 : ℝ)^Fintype.card σ)*spectralSize a*(r : ℝ)))
  intro n
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg r.coe_nonneg _))]
  apply (mul_le_mul_of_nonneg_right (norm_dunklKernelFormalSeries_le κ hκ a n)
    (pow_nonneg r.coe_nonneg _)).trans_eq
  rw [mul_pow, mul_pow]
  ring

theorem hasFPowerSeriesOnBall_dunklTaylorSum (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℝ) :
    HasFPowerSeriesOnBall (dunklTaylorSum κ hκ a)
      (dunklKernelFormalSeries κ hκ a) 0 ∞ := by
  refine ⟨by rw [dunklKernelFormalSeries_radius], by simp, ?_⟩
  intro z _hz
  simpa only [dunklKernelFormalSeries_diagonal, zero_add, dunklTaylorSum] using
    (summable_dunklHomogeneousTaylorEval κ hκ a z).hasSum

theorem analyticOnNhd_dunklTaylorSum (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℝ) :
    AnalyticOnNhd ℂ (dunklTaylorSum κ hκ a) Set.univ := by
  intro z _hz
  exact (hasFPowerSeriesOnBall_dunklTaylorSum κ hκ a).analyticAt_of_mem (by simp)

theorem analyticOnNhd_symmetricDunklTaylorSum (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℝ) :
    AnalyticOnNhd ℂ (symmetricDunklTaylorSum κ hκ a) Set.univ := by
  intro z _hz
  unfold symmetricDunklTaylorSum
  apply AnalyticAt.mul analyticAt_const
  exact Finset.analyticAt_fun_sum _ (fun e _ => analyticOnNhd_dunklTaylorSum κ hκ (a ∘ e) z (by simp))

end OrbitalBeta.Foundations
