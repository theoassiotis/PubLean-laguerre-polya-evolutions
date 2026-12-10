module

public import LaguerrePolyaEvolutions.SignedDualMixedKilledDensity

/-! The actual finite-horizon signed Doob law has the normalized full
Vandermonde density of Assiotis–Li, arXiv:2611.08073v1, (39)–(40).
This is a weighted push-forward of the actual killed terminal law. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped BigOperators NNReal ENNReal
namespace LaguerrePolyaEvolutions
open GLNSpde GLNSpde.Draft

/-- Terminal full-Vandermonde weight, truncated at zero off the ordered chamber. -/
def signedDualDoobWeight (a : ℝ) {n : ℕ} (T : Time) (x y : Fin n → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-signedDualVandermondeRate a n*T) * vandermonde y / vandermonde x)

theorem measurable_signedDualDoobWeight (a : ℝ) {n : ℕ} (T : Time) (x : Fin n → ℝ) :
    Measurable (signedDualDoobWeight a T x) :=
  ((continuous_const.mul continuous_vandermonde).div_const _).measurable.ennreal_ofReal

private theorem signedBaseDoobMeasure_eq_restrict_withDensity (a : ℝ) {n : ℕ}
    (x : StrictY n) (T : Time) :
    signedBaseDoobMeasure a x T =
      ((constructedLogBrownianMeasure n).restrict
        (collisionEvent (fun t ω => signedBaseGeometricPath a x.val ω t) T)ᶜ).withDensity
        (fun ω => signedDualDoobWeight a T x.val (signedBaseGeometricPath a x.val ω T)) := by
  have hA := ((signedBaseFiltration n).le T _
    (measurableSet_collisionEvent (signedBaseFiltration n) (fun t ω => signedBaseGeometricPath a x.val ω t)
      (signedBaseGeometricPath_adapted a x.val) (fun ω => (signedBaseGeometricPath a x.val ω).continuous) T)).compl
  unfold signedBaseDoobMeasure
  have he : (fun ω => ENNReal.ofReal (signedBaseKilledWeight a x.val T ω)) =
      (collisionEvent (fun t ω => signedBaseGeometricPath a x.val ω t) T)ᶜ.indicator
        (fun ω => signedDualDoobWeight a T x.val (signedBaseGeometricPath a x.val ω T)) := by
    funext ω
    by_cases hω : ω ∈ (collisionEvent (fun t ω => signedBaseGeometricPath a x.val ω t) T)ᶜ
    · simp only [signedBaseKilledWeight, indicator_of_mem hω, signedBaseVandermonde, signedDualDoobWeight]
    · simp only [signedBaseKilledWeight, indicator_of_notMem hω, ENNReal.ofReal_zero]
  rw [he, withDensity_indicator hA]

/-- The actual terminal marginal is the terminal weight applied to the
actual collision-killed law, before invoking a candidate density. -/
theorem signedBaseDoobMeasure_terminal_weight (a : ℝ) {n : ℕ} (x : StrictY n) (T : Time) :
    (signedBaseDoobMeasure a x T).map (fun ω => signedBaseGeometricPath a x.val ω T) =
      (collisionKilledTerminalLaw (constructedLogBrownianMeasure n)
        (fun t ω => signedBaseGeometricPath a x.val ω t) T).withDensity (signedDualDoobWeight a T x.val) := by
  have hXT : Measurable (fun ω => signedBaseGeometricPath a x.val ω T) :=
    (ContinuousMap.measurable_eval T).comp (measurable_signedBaseGeometricPath a x.val)
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hXT hs, signedBaseDoobMeasure_eq_restrict_withDensity,
    withDensity_apply _ (hs.preimage hXT), withDensity_apply _ hs,
    collisionKilledTerminalLaw, Measure.restrict_map hXT hs,
    lintegral_map (measurable_signedDualDoobWeight a T x.val) hXT]

/-- The actual scalar transition determinant is a measurable terminal density. -/
theorem measurable_signedDual_determinant (a : ℝ) {n : ℕ} (T : Time) (x : Fin n → ℝ) :
    Measurable (determinantKernel (signedDualScalarDensity a n T) x) := by
  unfold determinantKernel
  simp only [Matrix.det_apply', Matrix.of_apply]
  exact Finset.measurable_sum _ fun σ _ => measurable_const.mul
    (Finset.measurable_prod _ fun i _ =>
      (measurable_signedDualScalarDensity a n T (x (σ i))).comp (measurable_pi_apply i))

/-- Exact normalized (40) density of the actual finite-horizon Doob law.
The reference is ordinary Lebesgue measure on the strict ordered chamber. -/
theorem signedBaseDoobMeasure_terminal_density (a : ℝ) {n : ℕ} {x : Fin n → ℝ}
    {ℓ : Fin (n+1)} (hx : x ∈ signedDualChamber ℓ) {T : Time} (hT : T ≠ 0) :
    (signedBaseDoobMeasure a ⟨x, hx.1⟩ T).map (fun ω => signedBaseGeometricPath a x ω T) =
      (volume.restrict (strictChamber n)).withDensity
        (fun y => ENNReal.ofReal (signedDualDoobDensity a T x y)) := by
  rw [signedBaseDoobMeasure_terminal_weight a (⟨x, hx.1⟩ : StrictY n) T,
    signedBaseGeometric_killed_terminalLaw a hx hT,
    ← withDensity_mul _ (measurable_signedDual_determinant a T x).ennreal_ofReal
      (measurable_signedDualDoobWeight a T x)]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_strictChamber n)] with y hy
  have hweight : 0 ≤ Real.exp (-signedDualVandermondeRate a n*T) * vandermonde y / vandermonde x :=
    div_nonneg (mul_nonneg (Real.exp_nonneg _) (vandermonde_pos hy).le) (vandermonde_pos hx.1).le
  change ENNReal.ofReal (determinantKernel (signedDualScalarDensity a n T) x y) *
    ENNReal.ofReal (Real.exp (-signedDualVandermondeRate a n*T) * vandermonde y / vandermonde x) = _
  rw [← ENNReal.ofReal_mul' hweight]
  congr 1
  unfold signedDualDoobDensity
  rw [neg_mul, Real.exp_neg, mul_inv]
  ring

/-- The same actual marginal uses exactly the original sign chamber as its
Lebesgue reference. No mass is assigned to another sign count. -/
theorem signedBaseDoobMeasure_terminal_signed_density (a : ℝ) {n : ℕ} {x : Fin n → ℝ}
    {ℓ : Fin (n+1)} (hx : x ∈ signedDualChamber ℓ) {T : Time} (hT : T ≠ 0) :
    (signedBaseDoobMeasure a ⟨x, hx.1⟩ T).map (fun ω => signedBaseGeometricPath a x ω T) =
      (volume.restrict (signedDualChamber ℓ)).withDensity
        (fun y => ENNReal.ofReal (signedDualDoobDensity a T x y)) := by
  rw [signedBaseDoobMeasure_terminal_density a hx hT,
    ← withDensity_indicator (measurableSet_strictChamber n),
    ← withDensity_indicator (isOpen_signedDualChamber ℓ).measurableSet]
  apply withDensity_congr_ae
  apply ae_of_all
  intro y
  by_cases hy : y ∈ signedDualChamber ℓ
  · simp only [indicator_of_mem hy, indicator_of_mem (show y ∈ strictChamber n from hy.1)]
  · by_cases hys : y ∈ strictChamber n
    · rw [indicator_of_mem hys, indicator_of_notMem hy]
      simp only [signedDualDoobDensity,
        signedDual_determinant_eq_zero_off_chamber a T hx hys hy, zero_mul, mul_zero, ENNReal.ofReal_zero]
    · simp only [indicator_of_notMem hys, indicator_of_notMem hy]

/-- The normalized full Vandermonde density is a probability measure on the
exact sign chamber because it is the actual Doob terminal marginal. -/
theorem isProbabilityMeasure_signedDualDoobDensity (a : ℝ) {n : ℕ} {x : Fin n → ℝ}
    {ℓ : Fin (n+1)} (hx : x ∈ signedDualChamber ℓ) {T : Time} (hT : T ≠ 0) :
    IsProbabilityMeasure ((volume.restrict (signedDualChamber ℓ)).withDensity
      (fun y => ENNReal.ofReal (signedDualDoobDensity a T x y))) := by
  rw [← signedBaseDoobMeasure_terminal_signed_density a hx hT]
  exact (Measure.isProbabilityMeasure_map_iff
    (((ContinuousMap.measurable_eval T).comp (measurable_signedBaseGeometricPath a x)).aemeasurable)).mpr
      inferInstance

/-- The constructed global continuous Doob law has exactly the same
normalized full-Vandermonde terminal density at every positive real horizon. -/
theorem signedBaseGlobalDoobLaw_terminal_density (a : ℝ) {n : ℕ} (ℓ : Fin (n+1))
    (x : Fin n → ℝ) (hx : x ∈ signedDualChamber ℓ) {T : Time} (hT : T ≠ 0) :
    (signedBaseGlobalDoobLaw a ℓ x hx).map (fun p => p T) =
      (volume.restrict (signedDualChamber ℓ)).withDensity
        (fun y => ENNReal.ofReal (signedDualDoobDensity a T x y)) := by
  have hclip : Measurable (fun ω => clipContinuousPath T (signedBaseGeometricPath a x ω)) :=
    (clipContinuousPath_continuous T).measurable.comp (measurable_signedBaseGeometricPath a x)
  calc
    _ = ((signedBaseGlobalDoobLaw a ℓ x hx).map (clipContinuousPath T)).map (fun p => p T) := by
      rw [Measure.map_map (ContinuousMap.measurable_eval T) (clipContinuousPath_continuous T).measurable]
      congr 1
      funext p
      exact (congrArg p (min_self T)).symm
    _ = ((signedBaseDoobMeasure a ⟨x, hx.1⟩ T).map
        (fun ω => clipContinuousPath T (signedBaseGeometricPath a x ω))).map (fun p => p T) :=
      congrArg (fun ν : Measure (Path (Fin n → ℝ)) => ν.map (fun p => p T))
        (signedBaseGlobalDoobLaw_clipped a ℓ x hx T)
    _ = (signedBaseDoobMeasure a ⟨x, hx.1⟩ T).map
        (fun ω => signedBaseGeometricPath a x ω T) := by
      rw [Measure.map_map (ContinuousMap.measurable_eval T) hclip]
      congr 1
      funext ω
      exact congrArg (signedBaseGeometricPath a x ω) (min_self T)
    _ = _ := signedBaseDoobMeasure_terminal_signed_density a hx hT

end LaguerrePolyaEvolutions
