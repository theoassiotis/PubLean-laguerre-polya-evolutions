module

public import OrbitalBeta.Foundations.DiagonalContinuity
public import OrbitalBeta.Foundations.BoundaryPowerSums
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Local logarithmic power series for the actual finite-theta characteristic function. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators ENNReal NNReal
namespace OrbitalBeta.Foundations
open Draft

set_option backward.isDefEq.respectTransparency false

def gammaLogCoefficient (a θ : ℝ) (n : ℕ) : ℂ :=
  (θ : ℂ) * (Complex.I * (a : ℂ) / (θ : ℂ))^(n+2) / (n+2 : ℕ)

set_option maxHeartbeats 1000000 in
theorem hasSum_gammaLog (a θ x : ℝ) (hθ : 0 < θ) (hx : |a| * |x| / θ < 1) :
    HasSum (fun n => gammaLogCoefficient a θ n * (x : ℂ)^(n+2)) (gammaLog a θ x) := by
  let z : ℂ := Complex.I * (a : ℂ) * (x : ℂ) / (θ : ℂ)
  have hz : ‖z‖ < 1 := by
    simpa only [z, norm_div, norm_mul, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, one_mul, abs_of_pos hθ] using hx
  have h := (Complex.hasSum_taylorSeries_neg_log hz)
  have hs : (∑ i ∈ Finset.range 2, z^i/(i : ℂ)) = z := by
    norm_num [Finset.sum_range_succ]
  have htail : HasSum (fun n : ℕ => z^(n+2)/(n+2 : ℕ)) (-Complex.log (1-z)-z) :=
    (hasSum_nat_add_iff 2 (f := fun n : ℕ => z^n/(n : ℂ))
      (g := -Complex.log (1-z)-z)).mpr (by simpa only [hs, sub_add_cancel] using h)
  have ht := htail.mul_left (θ : ℂ)
  convert ht using 1
  · funext n
    dsimp [gammaLogCoefficient, z]
    push_cast
    simp only [mul_pow, div_pow]
    ring
  · unfold gammaLog
    dsimp [z]
    congr 1
    rw [show (1 : ℂ) + -Complex.I * (a : ℂ) * (x : ℂ) / (θ : ℂ) =
      1 - Complex.I * (a : ℂ) * (x : ℂ) / (θ : ℂ) by ring]
    ring

theorem norm_gammaLogCoefficient_mul_pow (a θ x : ℝ) (hθ : 0 < θ) (n : ℕ) :
    ‖gammaLogCoefficient a θ n * (x : ℂ)^(n+2)‖ =
      θ * (|a| * |x| / θ)^(n+2) / (n+2 : ℕ) := by
  simp only [gammaLogCoefficient, norm_mul, norm_div, norm_pow, Complex.norm_I,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hθ, one_mul, Complex.norm_natCast]
  simp only [mul_pow, div_pow]
  ring

theorem summable_gammaLog_double {a : ℕ → ℝ} {θ A x : ℝ} (hθ : 0 < θ)
    (hA : 0 ≤ A) (ha : ∀ k, |a k| ≤ A) (hsq : Summable (fun k => (a k)^2))
    (hx : A * |x| / θ < 1) :
    Summable (fun kn : ℕ × ℕ => gammaLogCoefficient (a kn.1) θ kn.2 * (x : ℂ)^(kn.2+2)) := by
  have hq : 0 ≤ A * |x| / θ := by positivity
  have hg := summable_geometric_of_lt_one hq hx
  have hm := (hsq.mul_of_nonneg hg (fun k => sq_nonneg _) (fun n => pow_nonneg hq n)).mul_left
    (θ * (|x| / θ)^2)
  apply Summable.of_norm_bounded hm
  intro kn
  rw [norm_gammaLogCoefficient_mul_pow _ _ _ hθ]
  have hdiv : (1 : ℝ) ≤ (kn.2+2 : ℕ) := by exact_mod_cast (by omega : 1 ≤ kn.2+2)
  calc
    θ * (|a kn.1| * |x| / θ)^(kn.2+2) / (kn.2+2 : ℕ)
        ≤ θ * (|a kn.1| * |x| / θ)^(kn.2+2) :=
      div_le_self (by positivity) hdiv
    _ = θ * (|x| / θ)^2 * ((a kn.1)^2 * (|a kn.1| * |x| / θ)^kn.2) := by
      rw [pow_add, show (|a kn.1| * |x| / θ)^2 = (a kn.1)^2 * (|x| / θ)^2 by
        rw [mul_div_assoc, mul_pow, sq_abs]]
      ring
    _ ≤ θ * (|x| / θ)^2 * ((a kn.1)^2 * (A * |x| / θ)^kn.2) := by
      gcongr
      exact ha _

def summedGammaLogCoefficient (a : ℕ → ℝ) (θ : ℝ) (n : ℕ) : ℂ :=
  if 2 ≤ n then ∑' k, gammaLogCoefficient (a k) θ (n-2) else 0

@[simp] theorem summedGammaLogCoefficient_add_two (a : ℕ → ℝ) (θ : ℝ) (n : ℕ) :
    summedGammaLogCoefficient a θ (n+2) = ∑' k, gammaLogCoefficient (a k) θ n := by
  simp [summedGammaLogCoefficient]

theorem hasSum_tsum_gammaLog {a : ℕ → ℝ} {θ A x : ℝ} (hθ : 0 < θ)
    (hA : 0 ≤ A) (ha : ∀ k, |a k| ≤ A) (hsq : Summable (fun k => (a k)^2))
    (hx : A * |x| / θ < 1) :
    HasSum (fun n => summedGammaLogCoefficient a θ n * (x : ℂ)^n)
      (∑' k, gammaLog (a k) θ x) := by
  have hd := summable_gammaLog_double hθ hA ha hsq hx
  have ht : HasSum (fun n => ∑' k, gammaLogCoefficient (a k) θ n * (x : ℂ)^(n+2))
      (∑' n, ∑' k, gammaLogCoefficient (a k) θ n * (x : ℂ)^(n+2)) := hd.prod_symm.prod.hasSum
  have he : (∑' n, ∑' k, gammaLogCoefficient (a k) θ n * (x : ℂ)^(n+2)) =
      ∑' k, gammaLog (a k) θ x := by
    have hc : Summable (Function.uncurry (fun k n : ℕ => gammaLogCoefficient (a k) θ n * (x : ℂ)^(n+2))) := hd
    rw [hc.tsum_comm]
    congr 1
    funext k
    exact (hasSum_gammaLog (a k) θ x hθ ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (ha k) (abs_nonneg x)) hθ.le).trans_lt hx)).tsum_eq
  rw [he] at ht
  have hshift : HasSum (fun n => summedGammaLogCoefficient a θ (n+2) * (x : ℂ)^(n+2))
      (∑' k, gammaLog (a k) θ x) := by
    simpa only [summedGammaLogCoefficient_add_two, tsum_mul_right] using ht
  have hfull := (hasSum_nat_add_iff 2 (f := fun n => summedGammaLogCoefficient a θ n * (x : ℂ)^n)
    (g := ∑' k, gammaLog (a k) θ x)).mp hshift
  simpa [Finset.sum_range_succ, summedGammaLogCoefficient] using hfull

def summedGammaLogSeries (a : ℕ → ℝ) (θ : ℝ) : FormalMultilinearSeries ℝ ℝ ℂ :=
  fun n => ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (summedGammaLogCoefficient a θ n)

@[simp] theorem summedGammaLogSeries_apply (a : ℕ → ℝ) (θ x : ℝ) (n : ℕ) :
    summedGammaLogSeries a θ n (fun _ => x) = summedGammaLogCoefficient a θ n * (x : ℂ)^n := by
  simp [summedGammaLogSeries, ContinuousMultilinearMap.mkPiRing_apply, Complex.real_smul,
    Complex.ofReal_pow, mul_comm]

theorem hasFPowerSeriesAt_tsum_gammaLog {a : ℕ → ℝ} {θ A : ℝ} (hθ : 0 < θ)
    (hA : 0 ≤ A) (ha : ∀ k, |a k| ≤ A) (hsq : Summable (fun k => (a k)^2)) :
    HasFPowerSeriesAt (fun x : ℝ => ∑' k, gammaLog (a k) θ x) (summedGammaLogSeries a θ) 0 := by
  let r : ℝ≥0 := ⟨θ / (2*(A+1)), by positivity⟩
  have hr : 0 < (r : ℝ) := by change 0 < θ / (2*(A+1)); positivity
  have hAr : A * (r : ℝ) / θ < 1 := by
    change A * (θ / (2*(A+1))) / θ < 1
    rw [div_lt_iff₀ hθ]
    have hden : 0 < 2*(A+1) := by positivity
    rw [← mul_div_assoc, div_lt_iff₀ hden]
    nlinarith
  have hs := (hasSum_tsum_gammaLog (x := (r : ℝ)) hθ hA ha hsq (by simpa only [abs_of_pos hr] using hAr)).summable.norm
  have hnorm : Summable (fun n => ‖summedGammaLogSeries a θ n‖ * (r : ℝ)^n) := by
    simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
      summedGammaLogSeries, ContinuousMultilinearMap.norm_mkPiRing] using hs
  refine ⟨r, ⟨(summedGammaLogSeries a θ).le_radius_of_summable hnorm,
    by exact_mod_cast hr, ?_⟩⟩
  intro x hx
  have hxr : |x| < (r : ℝ) := by
    have he : ‖x‖₊ < r := by
      simpa only [Metric.mem_eball, edist_lt_coe, nndist_zero_right] using hx
    have he' : ‖x‖ < (r : ℝ) := by exact_mod_cast he
    simpa only [Real.norm_eq_abs] using he' 
  have hAx : A * |x| / θ < 1 := by
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxr.le hA) hθ.le).trans_lt hAr
  simpa only [zero_add, summedGammaLogSeries_apply] using hasSum_tsum_gammaLog hθ hA ha hsq hAx

end OrbitalBeta.Foundations
