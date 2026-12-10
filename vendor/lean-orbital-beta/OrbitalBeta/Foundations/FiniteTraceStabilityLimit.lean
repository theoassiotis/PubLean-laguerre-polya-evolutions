module

public import OrbitalBeta.Foundations.FiniteTraceCharacteristicStability
public import OrbitalBeta.Foundations.WeightedTraceRatio
public import OrbitalBeta.Foundations.DiagonalCharacteristic
public import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! Actual Dirichlet-trace second moments remain bounded along every O-V
array, and the explicit one-step characteristic stability scale tends to zero.
No pair independence or joint factorization is assumed here. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators
namespace OrbitalBeta.Foundations
open Draft

/-- The actual trace second moment is variance plus the square of the
normalized top-row sum, with the source rank n+1 displayed. -/
theorem finiteTraceSecondMoment_eq_gamma1_sq_add_variance (t : PositiveTheta)
    (a : Draft.Array) (n : ℕ) :
    finiteTraceSecondMoment t (a n) = (gamma1At a n)^2 +
      variance (weightedTrace (a n).val) (dirichletWeights (n+1) t) := by
  rw [variance_eq_sub (memLp_two_weightedTrace (Nat.succ_pos n) t (a n).val)]
  change finiteTraceSecondMoment t (a n) = (gamma1At a n)^2 +
    ((∫ w, (weightedTrace (a n).val w)^2 ∂dirichletWeights (n+1) t) -
      (∫ w, weightedTrace (a n).val w ∂dirichletWeights (n+1) t)^2)
  rw [integral_weightedTrace_sq_eq t (Nat.succ_pos n) (a n),
    integral_weightedTrace (Nat.succ_pos n) t (a n).val]
  simp only [gamma1At, rowSum, Nat.cast_succ]
  ring

/-- The actual all-rank Dirichlet trace second moments have their finite
O-V limit, hence do not require an assumed uniform moment bound. -/
theorem tendsto_finiteTraceSecondMoment_of_ovLimit (t : PositiveTheta)
    {a : Draft.Array} {ω : Omega} (hω : OVLimit a ω) :
    Tendsto (fun n => finiteTraceSecondMoment t (a n)) atTop
      (𝓝 (ω.gamma1^2+ω.delta/t.val)) := by
  have h := (hω.2.2.1.pow 2).add (tendsto_variance_weightedTrace_of_ovLimit t hω)
  convert h using 1
  funext n
  exact finiteTraceSecondMoment_eq_gamma1_sq_add_variance t a n

/-- The actual scalar Dirichlet trace characteristic functions converge to
the already constructed scalar characteristic product along every O-V array. -/
theorem tendsto_finiteTraceCharacteristic_of_ovLimit (t : PositiveTheta)
    {a : Draft.Array} {ω : Omega} (hω : OVLimit a ω) (s : ℝ) :
    Tendsto (fun n => finiteTraceCharacteristic t (a n) s) atTop
      (𝓝 (characteristic ω (.finite t) s)) := by
  have h := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp
    (tendsto_weightedTraceLaw_of_ovLimit t hω) s
  simpa only [Measure.coe_toProbabilityMeasure, charFun_finiteDiagonalLaw,
    finiteTraceCharacteristic] using h

/-- Every term in the explicit actual one-step characteristic stability
scale vanishes. The source upper row is a(n+1), of length n+2. -/
theorem tendsto_finiteTraceStabilityScale_of_ovLimit (t : PositiveTheta)
    {a : Draft.Array} {ω : Omega} (hω : OVLimit a ω) :
    Tendsto (fun n => finiteTraceStabilityScale t (a (n+1))) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ => 1/((n+1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hinv2 : Tendsto (fun n : ℕ => 1/((n+2 : ℕ) : ℝ)) atTop (𝓝 0) := by
    convert hinv.comp (tendsto_add_atTop_nat 1) using 1
    funext n
    rfl
  have hM := (tendsto_finiteTraceSecondMoment_of_ovLimit t hω).comp (tendsto_add_atTop_nat 1)
  have hδ := hω.2.2.2.comp (tendsto_add_atTop_nat 1)
  have hq : Tendsto (fun n : ℕ => (∑ i, (a (n+1)).val i ^ 2)/((n+2 : ℕ) : ℝ)^2)
      atTop (𝓝 ω.delta) := by
    convert hδ using 1
    funext n
    simp only [Function.comp_apply, deltaAt, div_pow, ← Finset.sum_div]
  have hfirst := (hM.mul hinv).div_const t.val
  have hlast := (hM.mul hinv2).div_const t.val
  have hmiddle := (((hq.const_mul 4).mul hinv2).add
    ((hq.const_mul 3).mul (hinv.pow 2))).div_const t.val
  simp only [mul_zero, zero_div] at hfirst hlast
  simp only [mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, zero_div] at hmiddle
  have hsum := (hfirst.sqrt.add hmiddle.sqrt).add hlast.sqrt
  simpa only [finiteTraceStabilityScale, Function.comp_apply, div_mul_eq_div_div,
    mul_one_div, div_pow, one_pow, Real.sqrt_zero, add_zero] using hsum

/-- Direct L1 stability of the actual scalar trace characteristic function
under one actual DA deletion along an O-V array. -/
theorem tendsto_integral_norm_finiteTraceCharacteristic_sub_of_ovLimit
    (t : PositiveTheta) {a : Draft.Array} {ω : Omega} (hω : OVLimit a ω) (s : ℝ) :
    Tendsto (fun n => ∫ b : Row (n+1),
      ‖finiteTraceCharacteristic t b s - finiteTraceCharacteristic t (a (n+1)) s‖
      ∂OrbitalBeta.dixonAnderson (.finite t) n (a (n+1))) atTop (𝓝 0) := by
  have hb := (tendsto_finiteTraceStabilityScale_of_ovLimit t hω).const_mul |s|
  simp only [mul_zero] at hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
  · intro n
    exact integral_nonneg (fun _ => norm_nonneg _)
  · intro n
    exact integral_norm_finiteTraceCharacteristic_sub_dixonAnderson_le t n (a (n+1)) s

end OrbitalBeta.Foundations
