module

public import HuaPickrell.ScalarGaugeItoLimit
public import HuaPickrell.ScalarGaugeEulerChain
import Mathlib.Tactic

/-! The finite Gaussian chain and the pathwise Euler scheme use the same grid. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ENNReal ProbabilityTheory Topology

namespace HuaPickrell.ScalarGauge

open ScalarGaugeEuler ScalarGaugeEulerLimit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The drifted Gaussian chain is the single coordinate of the exact additive iterator. -/
theorem scalarEuler_eq_iterate (D : BrownianBasis 1 Ω μ) (c d x : ℝ)
    (h : Time) (k : ℕ) (ω : Ω) :
    scalarEuler (beta c d) D h x k ω =
      (AdditiveEuler.iterate (ScalarEndpoint.additiveDrift c d) h
        (fun _ => x) (fun u i => Real.sqrt 2 * D.B i u ω) k) 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [scalarEuler_succ, AdditiveEuler.iterate_succ, ih]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, additiveDrift_eq_beta,
      brownianNoise, Nat.cast_succ, add_mul, one_mul]
    ring

/-- The exact grid has its terminal point at the nominated physical time. -/
theorem euler_horizon (T : Time) (m : ℕ) :
    ((m + 1 : ℕ) : Time) * (T / (m + 1)) = T := by
  push_cast
  rw [mul_comm, div_mul_cancel₀ _ (by positivity)]

/-- The raw chain starts with a centered Brownian increment. On the
Brownian zero-start event it agrees with the uncentered reference path at the grid. -/
theorem freeWalk_eq_referencePath (D : BrownianBasis 1 Ω μ) (x : ℝ)
    (T : Time) (m k : ℕ) (ω : Ω) (h0 : D.B 0 0 ω = 0) :
    freeWalk D (T / (m + 1)) x k ω =
      referencePath (D.B 0) x (LaguerreGeneral.Internal.uniformItoTime T m k) ω := by
  rw [uniformItoTime_eq_euler_grid]
  simp [freeWalk, referencePath, h0]

/-- The finite product of Gaussian likelihoods is the exponential of the exact
Itô-grid logarithm. -/
theorem likelihoodChain_eq_logLikelihood (D : BrownianBasis 1 Ω μ) (β : ℝ → ℝ) (x : ℝ)
    (T : Time) (m : ℕ) (ω : Ω) (h0 : D.B 0 0 ω = 0) :
    likelihoodChain β D (T / (m + 1)) x (m + 1) ω =
      ENNReal.ofReal (Real.exp (logLikelihood β (D.B 0) x T m ω)) := by
  let h : Time := T / (m + 1)
  let Y := fun k => freeWalk D h x k ω
  let H := fun k => β (Y k) * (Y (k + 1) - Y k) / 2 - (h : ℝ) * β (Y k) ^ 2 / 4
  have hs (k : ℕ) : likelihoodChain β D h x k ω =
      ENNReal.ofReal (Real.exp (∑ i ∈ Finset.range k, H i)) := by
    induction k with
    | zero => simp [likelihoodChain]
    | succ k ih =>
      rw [likelihoodChain_succ, ih, Finset.sum_range_succ, Real.exp_add,
        ENNReal.ofReal_mul (Real.exp_nonneg _)]
      rfl
  change likelihoodChain β D h x (m + 1) ω = _
  rw [hs]
  congr 2
  unfold logLikelihood
  apply Finset.sum_congr rfl
  intro i hi
  dsimp only [H, Y, h]
  rw [freeWalk_eq_referencePath D x T m i ω h0,
    freeWalk_eq_referencePath D x T m (i + 1) ω h0]
  simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
  ring

end HuaPickrell.ScalarGauge
