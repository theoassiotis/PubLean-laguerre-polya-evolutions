module

public import OrbitalBeta.Foundations.DiagonalPowerSeries
public import OrbitalBeta.Foundations.LocalExponentialUniqueness

/-! Boundary parameters are determined by the actual finite-theta diagonal law. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators
namespace OrbitalBeta.Foundations
open Draft
set_option backward.isDefEq.respectTransparency false

def scalarLogSeries (c : ℕ → ℂ) : FormalMultilinearSeries ℝ ℝ ℂ :=
  fun n => ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (c n)

theorem scalarLogSeries_add (c d : ℕ → ℂ) :
    scalarLogSeries (c+d) = scalarLogSeries c + scalarLogSeries d := by
  funext n
  apply ContinuousMultilinearMap.ext
  intro v
  simp [scalarLogSeries, ContinuousMultilinearMap.mkPiRing_apply, smul_add]

theorem hasFPowerSeriesAt_complex_monomial (c : ℂ) (m : ℕ) :
    HasFPowerSeriesAt (fun x : ℝ => c*(x : ℂ)^m)
      (scalarLogSeries (fun n => if n=m then c else 0)) 0 := by
  rw [hasFPowerSeriesAt_iff]
  apply Eventually.of_forall
  intro x
  have h := hasSum_ite_eq m (c*(x : ℂ)^m)
  convert h using 1
  · funext n
    by_cases hn : n=m <;>
      simp [scalarLogSeries, FormalMultilinearSeries.coeff,
        ContinuousMultilinearMap.mkPiRing_apply, hn, Complex.real_smul, mul_comm]
  · simp

def diagonalLogExponent (t : PositiveTheta) (ω : Omega) (x : ℝ) : ℂ :=
  Complex.I * (ω.gamma1 : ℂ) * (x : ℂ) - (ω.gamma2 : ℂ) * (x : ℂ)^2 / (2*(t.val : ℂ)) +
    (∑' k, gammaLog (ω.alphaPlus k) t.val x) + ∑' k, gammaLog (-ω.alphaMinus k) t.val x

def diagonalLogCoefficient (t : PositiveTheta) (ω : Omega) (n : ℕ) : ℂ :=
  (if n=1 then Complex.I * (ω.gamma1 : ℂ) else 0) +
  (if n=2 then -(ω.gamma2 : ℂ)/(2*(t.val : ℂ)) else 0) +
  summedGammaLogCoefficient ω.alphaPlus t.val n +
  summedGammaLogCoefficient (fun k => -ω.alphaMinus k) t.val n

theorem hasFPowerSeriesAt_diagonalLogExponent (t : PositiveTheta) (ω : Omega) :
    HasFPowerSeriesAt (diagonalLogExponent t ω)
      (scalarLogSeries (diagonalLogCoefficient t ω)) 0 := by
  have hp := hasFPowerSeriesAt_tsum_gammaLog t.property (ω.plus_nonneg 0)
    (fun k => by rw [abs_of_nonneg (ω.plus_nonneg k)]; exact ω.plus_antitone (Nat.zero_le k))
    ω.plus_sq_summable
  have hm := hasFPowerSeriesAt_tsum_gammaLog t.property (ω.minus_nonneg 0)
    (fun k => by rw [abs_neg, abs_of_nonneg (ω.minus_nonneg k)]; exact ω.minus_antitone (Nat.zero_le k))
    (by simpa only [neg_sq] using ω.minus_sq_summable)
  have h := (((hasFPowerSeriesAt_complex_monomial (Complex.I*(ω.gamma1 : ℂ)) 1).add
    (hasFPowerSeriesAt_complex_monomial (-(ω.gamma2 : ℂ)/(2*(t.val : ℂ))) 2)).add hp).add hm
  have hc : scalarLogSeries (diagonalLogCoefficient t ω) =
      scalarLogSeries (fun n => if n=1 then Complex.I*(ω.gamma1 : ℂ) else 0) +
      scalarLogSeries (fun n => if n=2 then -(ω.gamma2 : ℂ)/(2*(t.val : ℂ)) else 0) +
      summedGammaLogSeries ω.alphaPlus t.val +
      summedGammaLogSeries (fun k => -ω.alphaMinus k) t.val := by
    funext n
    apply ContinuousMultilinearMap.ext
    intro v
    simp [diagonalLogCoefficient, scalarLogSeries, summedGammaLogSeries,
      ContinuousMultilinearMap.mkPiRing_apply, smul_add]
  rw [hc]
  convert h using 1
  funext x
  simp only [Pi.add_apply, pow_one, diagonalLogExponent]
  ring

@[simp] theorem diagonalLogExponent_zero (t : PositiveTheta) (ω : Omega) :
    diagonalLogExponent t ω 0 = 0 := by
  simp [diagonalLogExponent, gammaLog]

theorem exp_diagonalLogExponent (t : PositiveTheta) (ω : Omega) (x : ℝ) :
    Complex.exp (diagonalLogExponent t ω x) = characteristic ω (.finite t) x := by
  rw [characteristic, tprod_gammaFactor_eq_exp ω.plus_sq_summable t.val x t.property.ne',
    tprod_gammaFactor_eq_exp (by simpa only [neg_sq] using ω.minus_sq_summable) t.val x t.property.ne',
    ← Complex.exp_add, ← Complex.exp_add]
  rfl

theorem diagonalLogCoefficient_eq_of_characteristic_eq (t : PositiveTheta) {ω η : Omega}
    (h : ∀ x : ℝ, characteristic ω (.finite t) x = characteristic η (.finite t) x) :
    diagonalLogCoefficient t ω = diagonalLogCoefficient t η := by
  apply coefficients_eq_of_exp_eventuallyEq_zero
    (hasFPowerSeriesAt_diagonalLogExponent t ω) (hasFPowerSeriesAt_diagonalLogExponent t η)
    (diagonalLogExponent_zero t ω) (diagonalLogExponent_zero t η)
  exact Eventually.of_forall (fun x => by simpa only [exp_diagonalLogExponent] using h x)

theorem summedGammaLogCoefficient_eq (a : ℕ → ℝ) (θ : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    summedGammaLogCoefficient a θ n =
      ((θ : ℂ) * (Complex.I / (θ : ℂ))^n / (n : ℂ)) * (∑' k, (a k : ℂ)^n) := by
  have hterm (k : ℕ) : gammaLogCoefficient (a k) θ (n-2) =
      ((θ : ℂ) * (Complex.I / (θ : ℂ))^n / (n : ℂ)) * (a k : ℂ)^n := by
    unfold gammaLogCoefficient
    rw [show n-2+2=n by omega,
      show Complex.I * (a k : ℂ) / (θ : ℂ) = (Complex.I / (θ : ℂ)) * (a k : ℂ) by ring,
      mul_pow]
    ring
  simp only [summedGammaLogCoefficient, ite_eq_left hn, hterm, tsum_mul_left]

theorem diagonalLogCoefficient_one (t : PositiveTheta) (ω : Omega) :
    diagonalLogCoefficient t ω 1 = Complex.I * (ω.gamma1 : ℂ) := by
  simp [diagonalLogCoefficient, summedGammaLogCoefficient]

theorem diagonalLogCoefficient_two (t : PositiveTheta) (ω : Omega) :
    diagonalLogCoefficient t ω 2 = -(ω.delta : ℂ)/(2*(t.val : ℂ)) := by
  have ht : (t.val : ℂ) ≠ 0 := by exact_mod_cast t.property.ne'
  simp only [diagonalLogCoefficient, show ¬((2:ℕ)=1) by decide, ite_false, ite_true, zero_add,
    summedGammaLogCoefficient_eq _ _ (le_refl 2), neg_sq, ← Complex.ofReal_pow,
    ← Complex.ofReal_tsum, Omega.delta, Complex.ofReal_add]
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem diagonalLogCoefficient_higher (t : PositiveTheta) (ω : Omega) {n : ℕ} (hn : 3 ≤ n) :
    diagonalLogCoefficient t ω n =
      ((t.val : ℂ) * (Complex.I / (t.val : ℂ))^n / (n : ℂ)) * (boundaryPowerSum ω n : ℂ) := by
  have hn1 : n ≠ 1 := by omega
  have hn2 : n ≠ 2 := by omega
  simp only [diagonalLogCoefficient, hn1, hn2, ite_false, zero_add,
    summedGammaLogCoefficient_eq _ _ (by omega : 2 ≤ n), boundaryPowerSum,
    ← Complex.ofReal_pow, ← Complex.ofReal_tsum, Complex.ofReal_add]
  ring

theorem boundaryPowerSum_eq_of_characteristic_eq (t : PositiveTheta) {ω η : Omega}
    (h : ∀ x : ℝ, characteristic ω (.finite t) x = characteristic η (.finite t) x)
    (n : ℕ) (hn : 0 < n) : boundaryPowerSum ω n = boundaryPowerSum η n := by
  have hc := congrFun (diagonalLogCoefficient_eq_of_characteristic_eq t h) n
  by_cases hn1 : n=1
  · subst n
    rw [diagonalLogCoefficient_one, diagonalLogCoefficient_one] at hc
    exact Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero hc)
  by_cases hn2 : n=2
  · subst n
    rw [diagonalLogCoefficient_two, diagonalLogCoefficient_two] at hc
    have hd : (ω.delta : ℂ) = (η.delta : ℂ) := by
      have ht : (2*(t.val : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast t.property.ne')
      exact neg_injective ((div_left_inj' ht).mp hc)
    exact Complex.ofReal_injective hd
  · have hn3 : 3 ≤ n := by omega
    rw [diagonalLogCoefficient_higher t ω hn3, diagonalLogCoefficient_higher t η hn3] at hc
    have ht : (t.val : ℂ) ≠ 0 := by exact_mod_cast t.property.ne'
    have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    exact Complex.ofReal_injective (mul_left_cancel₀ (div_ne_zero (mul_ne_zero ht
      (pow_ne_zero n (div_ne_zero Complex.I_ne_zero ht))) hnc) hc)

theorem omega_eq_of_characteristic_eq (t : PositiveTheta) {ω η : Omega}
    (h : ∀ x : ℝ, characteristic ω (.finite t) x = characteristic η (.finite t) x) : ω = η :=
  boundaryPowerSums_injective ω η (boundaryPowerSum_eq_of_characteristic_eq t h)

theorem finiteDiagonalLaw_injective (t : PositiveTheta) :
    Function.Injective (finiteDiagonalLaw t) := by
  intro ω η h
  apply omega_eq_of_characteristic_eq t
  intro x
  rw [← charFun_finiteDiagonalLaw, ← charFun_finiteDiagonalLaw, h]

end OrbitalBeta.Foundations
