module

public import HuaPickrell.DeterminantExtension
public import HuaPickrell.ScalarGaugeLaw
public import HuaPickrell.ScalarGaugeHighEnvelope
public import HuaPickrell.ScalarGaugeIntertwining
import Mathlib.Tactic

/-! # Lemma 4.3 by normalized determinant confluence

Positive-time density uniqueness transfers the scalar Gaussian-bridge
smoothness and derivative envelopes to the exact supplied scalar density.
Canonical collision-block confluence, normalization, and Scheffé prove the
closed-chamber fixed-time conclusion. The existing SDE estimates give the
time-zero and compact-escape parts.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace HuaPickrell

universe u

set_option backward.isDefEq.respectTransparency false

 
theorem lemma43 : Lemma43.{u} := by
  intro s n hn P hP
  obtain ⟨p, S, hScalar, hInterior, hReal⟩ := hP
  let c := 2 - 2 * (n : ℝ) - 2 * s.re
  let d := 2 * s.im
  have hSeq : S = ScalarEndpoint.semigroup c d :=
    ScalarEndpoint.semigroup_eq_of_isScalarDiffusion c d hScalar
  have hScalar' : IsScalarDiffusion.{u} (drift s n) (ScalarEndpoint.semigroup c d) p :=
    hSeq ▸ hScalar
  have hpEq (t : Time) (ht : 0 < t) : p t = ScalarGauge.density c d t := by
    funext x y
    exact ScalarGauge.positive_time_density_eq_of_common_semigroup hScalar'
      (ScalarGauge.isScalarDiffusion_affine.{u} c d) ht x y
  apply DeterminantExtension.isFeller_of_scalar_momentEnvelopes hn P hInterior hReal hScalar.2.1
  · intro t ht y
    rw [hpEq t ht]
    exact contDiff_infty.mp (ScalarGauge.contDiff_density_start c d t y) (n - 1)
  · intro t ht k hk a b
    obtain ⟨G, hG, hMom, hD⟩ := ScalarGauge.density_iteratedDeriv_envelope c d ht k a b
    refine ⟨G, hG, hMom, ?_⟩
    intro x hx y
    simpa only [hpEq t ht] using hD x hx y

end HuaPickrell
