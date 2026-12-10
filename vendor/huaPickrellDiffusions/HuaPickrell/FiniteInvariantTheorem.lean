module

public import HuaPickrell.KilledGaussianComparison
public import HuaPickrell.FiniteInvariant
public import HuaPickrell.AdditiveEndpoint
import Mathlib.Tactic

/-! The finite invariant law and the precise remaining Lemma 4.2 bridge. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ProbabilityTheory

namespace HuaPickrell

universe u

/-- Every supplied continuous primal density is the exact affine gauge density
at every positive time. -/
theorem primal_density_eq_of_isScalarDiffusion (s : ℂ) (n : ℕ)
    {P : MarkovSemigroup ℝ} {p : TransitionDensity}
    (hP : IsScalarDiffusion.{u} (drift s n) P p) {t : Time} (ht : 0 < t) :
    p t = ScalarGauge.primalDensity s n t := by
  have hS : P = ScalarEndpoint.semigroup (ScalarGauge.primalSlope s n) (ScalarGauge.primalIntercept s) :=
    ScalarEndpoint.semigroup_eq_of_isScalarDiffusion _ _ hP
  subst P
  funext x y
  exact ScalarGauge.positive_time_density_eq_of_common_semigroup hP
    (ScalarGauge.isScalarDiffusion_primal.{u} s n) ht x y

/-- Scalar speed balance and strict total positivity for every admitted
finite-level primal density. -/
theorem scalarInvariantInput : ScalarInvariantInput.{u} := by
  intro s n hn hs P p hP
  refine ⟨fun t ht x y => ?_, ⟨1, by norm_num, ?_⟩⟩
  · rw [primal_density_eq_of_isScalarDiffusion s n hP ht]
    exact ScalarGauge.primalDensity_speed_balance s n t x y
  · intro x hx
    apply Eventually.of_forall
    intro y hy
    have ht : (0 : Time) < 1 := by norm_num
    have hp := primal_density_eq_of_isScalarDiffusion s n hP ht
    unfold karlinMcGregor
    rw [hp]
    exact ScalarGauge.affine_karlinMcGregor_pos (ScalarGauge.primalSlope s n)
      (ScalarGauge.primalIntercept s) ht x.val y.val hx hy

 
theorem proposition44 : Proposition44.{u} :=
  proposition44_of_scalarInvariantInput scalarInvariantInput

/-- Identifying the actual finite SDE's positive-time strict kernel with the
Vandermonde transform suffices for the exact finite existence and uniqueness theorem. -/
theorem lemma42_of_strict_kernel_identification
    (h : ∀ (s : ℂ) (n : ℕ) (hn : 0 < n),
      HasHPInteriorDensity s (ScalarGauge.primalDensity s n) (hpMarkovSemigroup s n hn)) :
    Lemma42.{u} :=
  lemma42_of_canonicalInteriorDensities fun s n hn =>
    ⟨_, _, ScalarGauge.isScalarDiffusion_primal s n, h s n hn⟩

end HuaPickrell
