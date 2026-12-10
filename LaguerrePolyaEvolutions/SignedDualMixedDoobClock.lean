module

public import LaguerrePolyaEvolutions.SignedDualMixedKilledPath
public import LaguerrePolyaEvolutions.SignedDualMixedLogGenerator

/-! The killed signed Doob weight on the original, unit-variance Brownian
clock. A unit-clock horizon `T` corresponds to physical horizon `T / 2`. -/

@[expose] public section

noncomputable section

open Filter GLNSpde GLNSpde.Draft InterlacingDiffusions MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace LaguerrePolyaEvolutions

variable {n : ℕ}

private theorem two_mul_half (t : Time) : 2 * (t / 2) = t := by
  rw [mul_comm, div_mul_cancel₀ _ two_ne_zero]

private theorem signedBaseFiltration_half (t : Time) :
    signedBaseFiltration n (t / 2) = constructedLogBrownianFiltration n t := by
  change constructedLogBrownianFiltration n (2 * (t / 2)) = _
  rw [two_mul_half]

/-- The actual geometric-path survival weight in unit-clock time. -/
def signedUnitKilledWeight (a : ℝ) (x : Fin n → ℝ) (t : Time) (ω : ConstructedLogBrownianSpace n) : ℝ :=
  signedBaseKilledWeight a x (t / 2) ω

theorem signedUnitKilledWeight_adapted (a : ℝ) (x : Fin n → ℝ) :
    StronglyAdapted (constructedLogBrownianFiltration n) (signedUnitKilledWeight a x) := by
  intro t
  have h := signedBaseKilledWeight_adapted a x (t / 2)
  rwa [signedBaseFiltration_half] at h

theorem signedUnitKilledWeight_martingale (a : ℝ) (x : Fin n → ℝ) :
    Martingale (signedUnitKilledWeight a x) (constructedLogBrownianFiltration n)
      (constructedLogBrownianMeasure n) := by
  refine ⟨signedUnitKilledWeight_adapted a x, ?_⟩
  intro s t hst
  have h := (signedBaseKilledWeight_martingale a x).condExp_ae_eq
    (div_le_div_of_nonneg_right hst (by norm_num : (0 : Time) ≤ 2))
  rwa [signedBaseFiltration_half] at h

theorem signedUnitKilledWeight_continuous (a : ℝ) (x : Fin n → ℝ)
    (ω : ConstructedLogBrownianSpace n) : Continuous (fun t => signedUnitKilledWeight a x t ω) := by
  have hBase : Continuous (fun t => signedBaseKilledWeight a x t ω) := by
    rw [continuous_iff_continuousAt]
    intro t
    let T := t + 1
    let τ := cappedCollisionTime (fun r ω => signedBaseGeometricPath a x ω r) T ω
    have hc : Continuous (fun s => signedBaseVandermonde a x (min s τ) ω / vandermonde x) :=
      ((signedBaseVandermonde_continuous a x ω).comp (continuous_id.min continuous_const)).div_const _
    apply hc.continuousAt.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds (show t < T from lt_add_of_pos_right t zero_lt_one)] with s hs
    have h := signedBaseKilledWeight_eq_stopped a x hs.le ω
    change signedBaseKilledWeight a x s ω =
      signedBaseVandermonde a x (min (s : WithTop Time) (τ : WithTop Time)).untopA ω / vandermonde x at h
    rw [← WithTop.coe_min] at h
    simpa only [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe] using h
  exact hBase.comp (continuous_id.div_const _)

theorem signedUnitKilledWeight_nonneg (a : ℝ) (x : Fin n → ℝ) (hx : StrictMono x)
    (t : Time) (ω : ConstructedLogBrownianSpace n) : 0 ≤ signedUnitKilledWeight a x t ω :=
  signedBaseKilledWeight_nonneg a x hx (t / 2) ω

@[simp] theorem signedUnitKilledWeight_zero (a : ℝ) (x : Fin n → ℝ) (hx : StrictMono x)
    (ω : ConstructedLogBrownianSpace n) : signedUnitKilledWeight a x 0 ω = 1 := by
  simpa only [signedUnitKilledWeight, zero_div] using signedBaseKilledWeight_zero a x hx ω

/-- The finite signed Doob measure at a unit-clock horizon. -/
def signedUnitDoobMeasure (a : ℝ) (x : StrictY n) (T : Time) : Measure (ConstructedLogBrownianSpace n) :=
  (constructedLogBrownianMeasure n).withDensity (fun ω => ENNReal.ofReal (signedUnitKilledWeight a x.val T ω))

theorem signedUnitDoobMeasure_eq_signedBaseDoobMeasure (a : ℝ) (x : StrictY n) (T : Time) :
    signedUnitDoobMeasure a x T = signedBaseDoobMeasure a x (T / 2) := rfl

instance signedUnitDoobMeasure_probability (a : ℝ) (x : StrictY n) (T : Time) :
    IsProbabilityMeasure (signedUnitDoobMeasure a x T) := by
  rw [signedUnitDoobMeasure_eq_signedBaseDoobMeasure]
  infer_instance

/-- The finite tilts agree on the original earlier past. -/
theorem signedUnitDoobMeasure_consistent (a : ℝ) (x : StrictY n) {s T : Time} (hsT : s ≤ T)
    {A : Set (ConstructedLogBrownianSpace n)} (hA : MeasurableSet[constructedLogBrownianFiltration n s] A) :
    signedUnitDoobMeasure a x s A = signedUnitDoobMeasure a x T A := by
  rw [signedUnitDoobMeasure_eq_signedBaseDoobMeasure, signedUnitDoobMeasure_eq_signedBaseDoobMeasure]
  apply (signedBaseDoobMeasure_consistent a x
    (div_le_div_of_nonneg_right hsT (by norm_num : (0 : Time) ≤ 2)) ?_).symm
  rwa [signedBaseFiltration_half]

/-- The exact chart in physical time, keeping the reference path at twice
that time. -/
theorem signedBaseGeometricPath_eq_signedExpRow (a : ℝ) (x : Fin n → ℝ) (t : Time)
    (ω : ConstructedLogBrownianSpace n) :
    signedBaseGeometricPath a x ω t =
      signedExpRow x (constructedIndependentLogBrownian (-2 * a) 0 (2 * t) ω) := rfl

theorem signedBaseGeometricPath_half_eq_signedExpRow (a : ℝ) (x : Fin n → ℝ) (t : Time)
    (ω : ConstructedLogBrownianSpace n) :
    signedBaseGeometricPath a x ω (t / 2) =
      signedExpRow x (constructedIndependentLogBrownian (-2 * a) 0 t ω) := by
  rw [signedBaseGeometricPath_eq_signedExpRow, two_mul_half]

private theorem signedUnitVandermonde_zero (x : Fin n → ℝ) : signedLogVandermonde x 0 = vandermonde x := by
  have hrow : signedExpRow x 0 = x := funext fun i => by simp [signedExpRow]
  rw [signedLogVandermonde, hrow]

/-- The killed density is exactly the logarithmic eigenweight on every
strictly positive Vandermonde prefix. -/
theorem signedUnitKilledWeight_eq_of_positive_prefix (a : ℝ) (x : Fin n → ℝ) (t : Time)
    (ω : ConstructedLogBrownianSpace n)
    (h : ∀ r ≤ t, 0 < signedLogVandermonde x (constructedIndependentLogBrownian (-2 * a) 0 r ω)) :
    signedUnitKilledWeight a x t ω = Real.exp (-glVandermondeRate (-2 * a) n * (t : ℝ)) *
      signedLogVandermonde x (constructedIndependentLogBrownian (-2 * a) 0 t ω) / signedLogVandermonde x 0 := by
  have hno : ω ∈ (collisionEvent (fun r ω => signedBaseGeometricPath a x ω r) (t / 2))ᶜ := by
    rintro ⟨r, hr, hbad⟩
    have hle : 2 * r ≤ t := (mul_le_mul_of_nonneg_left hr (by norm_num : (0 : Time) ≤ 2)).trans_eq
      (two_mul_half t)
    apply hbad
    change Function.Injective (signedBaseGeometricPath a x ω r)
    rw [signedBaseGeometricPath_eq_signedExpRow]
    exact Matrix.det_vandermonde_ne_zero_iff.mp (h (2 * r) hle).ne'
  have hrate : -signedDualVandermondeRate a n * ((t / 2 : Time) : ℝ) =
      -glVandermondeRate (-2 * a) n * (t : ℝ) := by
    simp only [signedDualVandermondeRate, NNReal.coe_div, NNReal.coe_ofNat]
    ring
  rw [signedUnitKilledWeight, signedBaseKilledWeight, indicator_of_mem hno, signedBaseVandermonde,
    hrate, signedBaseGeometricPath_half_eq_signedExpRow, signedUnitVandermonde_zero]
  rfl

/-- Every prefix of the tilted reference Brownian path lies in the prescribed
strict sign chamber after the signed exponential chart. -/
theorem signedUnitDoobMeasure_chamber (a : ℝ) (ℓ : Fin (n + 1))
    (x : Fin n → ℝ) (hx : x ∈ signedDualChamber ℓ) (T : Time) :
    ∀ᵐ ω ∂signedUnitDoobMeasure a ⟨x, hx.1⟩ T, ∀ t ≤ T,
      signedExpRow x (constructedIndependentLogBrownian (-2 * a) 0 t ω) ∈ signedDualChamber ℓ := by
  rw [signedUnitDoobMeasure_eq_signedBaseDoobMeasure]
  filter_upwards [signedBaseDoobMeasure_chamber a ℓ x hx (T / 2)] with ω hω t ht
  rw [← signedBaseGeometricPath_half_eq_signedExpRow]
  exact hω (t / 2) (div_le_div_of_nonneg_right ht (by norm_num))

theorem signedUnitDoobMeasure_ae_positive_vandermonde (a : ℝ) (ℓ : Fin (n + 1))
    (x : Fin n → ℝ) (hx : x ∈ signedDualChamber ℓ) (T : Time) :
    ∀ᵐ ω ∂signedUnitDoobMeasure a ⟨x, hx.1⟩ T, ∀ t ≤ T,
      0 < signedLogVandermonde x (constructedIndependentLogBrownian (-2 * a) 0 t ω) :=
  (signedUnitDoobMeasure_chamber a ℓ x hx T).mono fun _ hω t ht => vandermonde_pos (hω t ht).1

end LaguerrePolyaEvolutions
