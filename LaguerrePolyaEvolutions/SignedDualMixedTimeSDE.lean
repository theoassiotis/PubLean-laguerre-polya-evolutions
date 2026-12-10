import LaguerrePolyaEvolutions.SignedDualEndpoints
import LaguerrePolyaEvolutions.SignedDualMixedLogDrift
import LaguerrePolyaEvolutions.SignedDualMixedLogSDE

/-! Deterministic time doubling transfers the unit-volatility signed
logarithmic equation to the physical coefficients of (38). -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open GLNSpde GLNSpde.Draft LaguerreGeneral.Internal
open scoped Topology

namespace LaguerrePolyaEvolutions

/-- The signed logarithmic drift on the unit-volatility clock. -/
def signedDualUnitLogDrift {n : ℕ} (a : ℝ) (x z : Fin n → ℝ) (i : Fin n) : ℝ :=
  glLogDrift (-2 * a) n + vectorPartial (signedLogVandermonde x) i z / signedLogVandermonde x z

private theorem continuous_signedExpRow {n : ℕ} (x : Fin n → ℝ) : Continuous (signedExpRow x) :=
  continuous_pi fun i => (Real.continuous_exp.comp (continuous_apply i)).const_mul (x i)

/-- The physical path obtained from unit-volatility log increments after
doubling the time and restoring the fixed sign in each coordinate. -/
def signedDualDoubledPhysicalPath {n : ℕ} (x : Fin n → ℝ) (p : LogRowPath n) :
    Path (Fin n → ℝ) :=
  (⟨signedExpRow x, continuous_signedExpRow x⟩ : C(Fin n → ℝ, Fin n → ℝ)).comp (doublePath p)

@[simp] theorem signedDualDoubledPhysicalPath_apply {n : ℕ} (x : Fin n → ℝ) (p : LogRowPath n)
    (t : Time) : signedDualDoubledPhysicalPath x p t = signedExpRow x (p (2 * t)) := rfl

theorem measurable_signedDualDoubledPhysicalPath {n : ℕ} (x : Fin n → ℝ) :
    Measurable (signedDualDoubledPhysicalPath x) :=
  (ContinuousMap.continuous_postcomp _).measurable.comp measurable_doublePath

/-- A signed logarithmic law on the unit-volatility clock supplies the exact
physical law after doubling time and rescaling its Brownian family. -/
theorem signedDualLawSpec_of_unitLogResidual {Ω : Type} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (a : ℝ) (ℓ : Fin (n + 1)) (x : Fin n → ℝ) (P : ProbabilityMeasure Ω)
    (F : Filtration Time mΩ) (Z : Ω → LogRowPath n) (B : Fin n → Ω → Path ℝ)
    (hZ : Measurable Z) (hZa : ∀ t, Measurable[F t] (fun ω => Z ω t))
    (hstart : ∀ᵐ ω ∂(P : Measure Ω), Z ω 0 = 0)
    (hchamber : ∀ᵐ ω ∂(P : Measure Ω), ∀ t, signedExpRow x (Z ω t) ∈ signedDualChamber ℓ)
    (hB : isBrownianFamily (P : Measure Ω) F B)
    (hres : ∀ i t, (fun ω => Z ω t i - Z ω 0 i -
      timeIntegral (fun r => signedDualUnitLogDrift a x (Z ω r) i) t) =ᵐ[(P : Measure Ω)]
        fun ω => B i ω t - B i ω 0) :
    SignedDualLawSpec a ℓ x (P.map (signedDualDoubledPhysicalPath x ∘ Z)) := by
  let Y := signedDualDoubledPhysicalPath x ∘ Z
  let Zd := fun ω t => Z ω (2 * t)
  let Bd := fun i ω => doubleBrownianPath (B i ω)
  refine signedDualLawSpec_of_logIncrementResidual a ℓ x P (doubleFiltration F) Y Zd Bd
    ((measurable_signedDualDoubledPhysicalPath x).comp hZ) ?_ ?_ ?_
    (ae_of_all _ fun _ _ _ => rfl) (doubleBrownianFamily hB) ?_
  · intro t
    exact (continuous_signedExpRow x).measurable.comp (hZa (2 * t))
  · filter_upwards [hstart] with ω hω
    simp only [Y, Function.comp_apply, signedDualDoubledPhysicalPath_apply, mul_zero, hω]
    ext i
    simp [signedExpRow]
  · filter_upwards [hchamber] with ω hω
    exact fun t => hω (2 * t)
  · intro i t
    filter_upwards [hchamber, hres i (2 * t)] with ω hω hr
    have hcoeff (r : Time) :
        signedDualLogDrift a (Y ω r) i = 2 * signedDualUnitLogDrift a x (Z ω (2 * r)) i :=
      signedDualLogDrift_eq_logDoob a x (Z ω (2 * r)) (hω (2 * r)).1.injective i
        (signedDualChamber_ne_zero (hω (2 * r)) i)
    have hint :
        timeIntegral (fun r => signedDualLogDrift a (Y ω r) i) t =
          timeIntegral (fun r => signedDualUnitLogDrift a x (Z ω r) i) (2 * t) := by
      rw [show (fun r => signedDualLogDrift a (Y ω r) i) =
        (fun r => 2 * signedDualUnitLogDrift a x (Z ω (2 * r)) i) from funext hcoeff]
      exact timeIntegral_double (fun r => signedDualUnitLogDrift a x (Z ω r) i) t
    have hsqrt : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    change Z ω (2 * t) i - Z ω (2 * 0) i -
      timeIntegral (fun r => signedDualLogDrift a (Y ω r) i) t =
        Real.sqrt 2 * ((Real.sqrt 2)⁻¹ * B i ω (2 * t) -
          (Real.sqrt 2)⁻¹ * B i ω (2 * 0))
    rw [mul_zero, hint, ← mul_sub, ← mul_assoc, mul_inv_cancel₀ hsqrt, one_mul]
    exact hr

/-- The corresponding existence conclusion in the weak-law formulation. -/
theorem exists_signedDualLaw_of_unitLogResidual {Ω : Type} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (a : ℝ) (ℓ : Fin (n + 1)) (x : Fin n → ℝ) (P : ProbabilityMeasure Ω)
    (F : Filtration Time mΩ) (Z : Ω → LogRowPath n) (B : Fin n → Ω → Path ℝ)
    (hZ : Measurable Z) (hZa : ∀ t, Measurable[F t] (fun ω => Z ω t))
    (hstart : ∀ᵐ ω ∂(P : Measure Ω), Z ω 0 = 0)
    (hchamber : ∀ᵐ ω ∂(P : Measure Ω), ∀ t, signedExpRow x (Z ω t) ∈ signedDualChamber ℓ)
    (hB : isBrownianFamily (P : Measure Ω) F B)
    (hres : ∀ i t, (fun ω => Z ω t i - Z ω 0 i -
      timeIntegral (fun r => signedDualUnitLogDrift a x (Z ω r) i) t) =ᵐ[(P : Measure Ω)]
        fun ω => B i ω t - B i ω 0) :
    ∃ μ : PathLaw (Fin n → ℝ), SignedDualLawSpec a ℓ x μ :=
  ⟨_, signedDualLawSpec_of_unitLogResidual a ℓ x P F Z B hZ hZa hstart hchamber hB hres⟩

end LaguerrePolyaEvolutions
