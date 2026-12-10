module

public import InterlacingDiffusions.Analysis.ScalarDiffusionScale

/-! Exact exchange of the nonnegative extended-real integral tests appearing
in the Appendix, arXiv:1607.07182v3, p. 56, lines 7026–7067. These identities
also cover infinite tests; no finiteness or improper Bochner-integrability
assumption is introduced. Identifying the tests with endpoint behavior of an
actual diffusion is a separate probabilistic theorem, not asserted here. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace InterlacingDiffusions

/-- The source's `N` test on a measurable part of the left interior. -/
def scalarFellerN (a b : ℝ → ℝ) (c k x : ℝ) (D : Set ℝ) : ℝ≥0∞ :=
  ∫⁻ y in D, ENNReal.ofReal ((scalarScalePrimitive a b c k x -
    scalarScalePrimitive a b c k y) * scalarSpeedDensity a b c k y)

/-- The source's `Σ` test on a measurable part of the left interior. -/
def scalarFellerSigma (a b : ℝ → ℝ) (c k x : ℝ) (D : Set ℝ) : ℝ≥0∞ :=
  ∫⁻ y in D, ENNReal.ofReal ((scalarSpeedPrimitive a b c k x -
    scalarSpeedPrimitive a b c k y) * scalarScaleDensity a b c k y)

namespace ScalarDiffusionRegularOn
variable {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
include R

/-- Scale increments are actual interval integrals, independently of the anchor. -/
theorem scalePrimitive_sub {c k x y : ℝ} (hc : c ∈ I) (hx : x ∈ I) (hy : y ∈ I) :
    scalarScalePrimitive a b c k x - scalarScalePrimitive a b c k y =
      ∫ z in y..x, scalarScaleDensity a b c k z := by
  exact intervalIntegral.integral_interval_sub_left
    (((R.scaleDensity_continuousOn hc k).mono (R.ordConnected.uIcc_subset hc hx)).intervalIntegrable)
    (((R.scaleDensity_continuousOn hc k).mono (R.ordConnected.uIcc_subset hc hy)).intervalIntegrable)

/-- Speed increments are actual interval integrals. -/
theorem speedPrimitive_sub {c k x y : ℝ} (hc : c ∈ I) (hk : 0 < k)
    (hx : x ∈ I) (hy : y ∈ I) :
    scalarSpeedPrimitive a b c k x - scalarSpeedPrimitive a b c k y =
      ∫ z in y..x, scalarSpeedDensity a b c k z := by
  exact intervalIntegral.integral_interval_sub_left
    (((R.speedDensity_continuousOn hc hk).mono (R.ordConnected.uIcc_subset hc hx)).intervalIntegrable)
    (((R.speedDensity_continuousOn hc hk).mono (R.ordConnected.uIcc_subset hc hy)).intervalIntegrable)

/-- Thus `ofReal` in the left-endpoint `N` test loses no negative part. -/
theorem fellerN_integrand_nonneg {c k x y : ℝ} (hc : c ∈ I) (hk : 0 < k)
    (hx : x ∈ I) (hy : y ∈ I) (hyx : y ≤ x) :
    0 ≤ (scalarScalePrimitive a b c k x - scalarScalePrimitive a b c k y) *
      scalarSpeedDensity a b c k y := by
  rw [R.scalePrimitive_sub hc hx hy]
  apply mul_nonneg _ (R.speedDensity_pos hk hy).le
  exact intervalIntegral.integral_nonneg_of_forall hyx
    (fun z => (scalarScaleDensity_pos a b c hk z).le)

/-- `ofReal` likewise preserves the source `Σ` integrand on the left interior. -/
theorem fellerSigma_integrand_nonneg {c k x y : ℝ} (hc : c ∈ I) (hk : 0 < k)
    (hx : x ∈ I) (hy : y ∈ I) (hyx : y ≤ x) :
    0 ≤ (scalarSpeedPrimitive a b c k x - scalarSpeedPrimitive a b c k y) *
      scalarScaleDensity a b c k y := by
  rw [R.speedPrimitive_sub hc hk hx hy]
  apply mul_nonneg _ (scalarScaleDensity_pos a b c hk y).le
  apply intervalIntegral.integral_nonneg hyx
  intro z hz
  exact (R.speedDensity_pos hk (R.ordConnected.out hy hx hz)).le

/-- Exact `N̂=Σ`, with constants compatible at the common interior basepoint.
`D` may approach a finite or infinite endpoint. -/
theorem dual_fellerN {c k x : ℝ} (hc : c ∈ I) (hk : 0 < k) (hx : x ∈ I)
    {D : Set ℝ} (hD : MeasurableSet D) (hDI : D ⊆ I) :
    scalarFellerN a (fun y => deriv a y - b y) c (1 / (a c * k)) x D =
      scalarFellerSigma a b c k x D := by
  apply setLIntegral_congr_fun hD
  intro y hy
  dsimp only
  rw [R.dual_scalePrimitive hc hx hk, R.dual_scalePrimitive hc (hDI hy) hk,
    R.dual_speedDensity hc (hDI hy) hk]

/-- Exact `Σ̂=N`, including the possibility of value `∞`. -/
theorem dual_fellerSigma {c k x : ℝ} (hc : c ∈ I) (hk : 0 < k) (hx : x ∈ I)
    {D : Set ℝ} (hD : MeasurableSet D) (hDI : D ⊆ I) :
    scalarFellerSigma a (fun y => deriv a y - b y) c (1 / (a c * k)) x D =
      scalarFellerN a b c k x D := by
  apply setLIntegral_congr_fun hD
  intro y hy
  dsimp only
  rw [R.dual_speedPrimitive hc hx hk, R.dual_speedPrimitive hc (hDI hy) hk,
    R.dual_scaleDensity hc (hDI hy) hk]

end ScalarDiffusionRegularOn
end InterlacingDiffusions
