module

public import HuaPickrell.ScalarGaugeIdentification
public import HuaPickrell.ScalarGaugeEulerLimit
import Mathlib.Tactic

/-! Continuous likelihood on the canonical Wiener space at the physical horizon. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace HuaPickrell.ScalarGauge

open ScalarGaugeEulerLimit

/-- The Itô limit of the uniform-grid likelihood is precisely the
positive free-path weight used in the bridge disintegration. -/
theorem exp_gaugeLog_eq_freeGaugeWeight (c d x : ℝ) (T : Time) (hT : 0 < T) (w : WienerPath) :
    Real.exp (gaugeLog (beta c d) (primitive c d) (scaledWiener T) x T w) =
      freeGaugeWeight c d T x w := by
  have hp : (fun y => beta c d y ^ 2 / 4 + deriv (beta c d) y / 2) = potential c d :=
    funext fun y => (potential_eq_deriv c d y).symm
  unfold gaugeLog freeGaugeWeight freeWeight
  rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
  have he : referencePath (scaledWiener T) x T w = freeEndpoint T x w :=
    sqrt_scaledWiener_eq_freeEndpoint T hT x w
  rw [he]
  have hi : (∫ r in Ioc (0 : ℝ) (T : ℝ),
      (beta c d (referencePath (scaledWiener T) x r.toNNReal w) ^ 2 / 4 +
        deriv (beta c d) (referencePath (scaledWiener T) x r.toNNReal w) / 2)) =
      (T : ℝ) * ∫ u in (0 : ℝ)..1, potential c d (freePoint T x w u) := by
    change (∫ r in Ioc (0 : ℝ) (T : ℝ), (fun y => beta c d y ^ 2 / 4 + deriv (beta c d) y / 2)
      (referencePath (scaledWiener T) x r.toNNReal w)) = _
    rw [hp]
    exact integral_scaledWiener_eq_unit (potential c d) T hT x w
  rw [hi, neg_mul]

/-- The fixed-time Gaussian Euler likelihood converges in probability to the
bridge weight on the canonical Wiener space. -/
theorem likelihood_tendsto_freeGaugeWeight (c d x : ℝ) (T : Time) (hT : 0 < T) :
    TendstoInMeasure wienerMeasure
      (fun m w => Real.exp (logLikelihood (beta c d) (scaledWiener T) x T m w)) atTop
      (freeGaugeWeight c d T x) := by
  let D := scaledWienerBasis T hT
  obtain ⟨C, hC⟩ := exists_nat_ge (driftBound c d)
  have hB : IsBrownianReal (scaledWiener T) wienerMeasure := scaledWiener_isBrownianReal T hT
  have hBa : StronglyAdapted D.filtration (scaledWiener T) := D.adapted 0
  have hInd : ∀ s t : Time, s ≤ t →
      Indep (MeasurableSpace.comap (fun w => scaledWiener T t w - scaledWiener T s w)
        inferInstance) (D.filtration s) wienerMeasure := D.coordinateIncrementIndependent 0
  have hF (z : ℝ) : deriv (primitive c d) z = beta c d z / 2 :=
    (hasDerivAt_primitive c d z).deriv
  have h₁ (z : ℝ) : ‖beta c d z‖ ≤ ((C : ℝ≥0) : ℝ) := by
    rw [Real.norm_eq_abs, NNReal.coe_natCast]
    exact (abs_beta_le c d z).trans hC
  have h₂ (z : ℝ) : ‖deriv (beta c d) z‖ ≤ ((C : ℝ≥0) : ℝ) := by
    rw [Real.norm_eq_abs, (hasDerivAt_beta c d z).deriv, NNReal.coe_natCast]
    exact (abs_betaDerivative_le c d z).trans hC
  simpa only [exp_gaugeLog_eq_freeGaugeWeight c d x T hT] using
    likelihood_tendstoInMeasure hB D.filtration hBa hInd (beta c d) (primitive c d)
      (contDiff_primitive_two c d) hF C C h₁ h₂ x T

end HuaPickrell.ScalarGauge
