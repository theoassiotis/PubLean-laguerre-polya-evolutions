import InverseWishart.FactorialRecovery
import ISDE.StateTopology
import ISDE.PathConvergence
import Batteries.Tactic.OpenPrivate

/-! The positive subspace of the inverse-Wishart spectral parameters and
the compact factorial tests of Proposition 4.2 on the ISDE carrier. -/

open Filter MeasureTheory Set
open scoped Topology NNReal

open private exists_lower_support boundedLabels mem_boundedLabels labelTerm_eq_zero_of_lt
  labelTerm_tendsto finiteFactorialTest_eq_tsum from InverseWishart.FactorialRecovery

namespace ISDE

/-- Preserve the positive row and first mass coordinate, and use its
exact squared mass as the second spectral moment. -/
noncomputable def inverseWishartPositiveState (a : OmegaPlus) : InverseWishart.Omega :=
  ⟨(((particles a).val, fun _ => 0), ((gamma a : ℝ), ∑' i, ((particles a).val i)^2)),
    (particles a).property.1, antitone_const, (particles a).property.2, fun _ => le_rfl,
    summable_particle_sq a, by simp, tsum_nonneg (fun i => sq_nonneg _), by simp⟩

theorem measurable_inverseWishartPositiveState : Measurable inverseWishartPositiveState := by
  apply Measurable.subtype_mk
  have hp : Measurable (fun a : OmegaPlus => (particles a).val) :=
    measurable_subtype_coe.comp continuous_particles.measurable
  have hm : Measurable (fun a : OmegaPlus => (gamma a : ℝ)) :=
    measurable_subtype_coe.comp continuous_gamma.measurable
  exact (hp.prodMk measurable_const).prodMk
    (hm.prodMk (Measurable.tsum fun i => ((measurable_pi_apply i).comp hp).pow_const 2))

theorem inverseWishartPositiveState_mem_omegaPlusZero {a : OmegaPlus}
    (ha : MassIsExact a) (hpos : ∀ i, 0 < (particles a).val i) :
    inverseWishartPositiveState a ∈ InverseWishart.omegaPlusZero := by
  refine ⟨fun _ => rfl, hpos, ?_, summable_particles a, ha.symm⟩
  simp [InverseWishart.gamma2, InverseWishart.delta, InverseWishart.alphaPlus,
    InverseWishart.alphaMinus, inverseWishartPositiveState]

/-- On a finite embedding the infinite factorial test is the exact
finite label sum after the single prescribed division by rank. -/
theorem factorialTest_inverseWishartPositiveState_embedUnscaled {N r : ℕ}
    (b : WFin N) (φ : (Fin r → InverseWishart.Positive) → ℝ) :
    InverseWishart.factorialTest φ (inverseWishartPositiveState (embedUnscaled b)) =
      InverseWishart.Draft.finiteFactorialTest φ (fun i => b.val i / (N : ℝ)) := by
  unfold InverseWishart.factorialTest
  symm
  apply finiteFactorialTest_eq_tsum
  · intro i
    exact particle_embedUnscaled b i
  · intro i hi
    change pad (scaleFiniteRow b) i = 0
    exact dite_eq_right (not_lt_of_ge hi)

/-- Compact support away from zero lets the same finite set of labels
compute the late tests and the limiting test. The argument uses the
companion's checked finite-head reduction with the ISDE topology. -/
theorem tendsto_factorialTest_inverseWishartPositiveState {u : ℕ → OmegaPlus} {a : OmegaPlus}
    (hu : Tendsto u atTop (𝓝 a)) {r : ℕ} {φ : (Fin r → InverseWishart.Positive) → ℝ}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) :
    Tendsto (fun n => InverseWishart.factorialTest φ (inverseWishartPositiveState (u n)))
      atTop (𝓝 (InverseWishart.factorialTest φ (inverseWishartPositiveState a))) := by
  obtain ⟨d, hd, hcut⟩ := exists_lower_support hs
  let x (z : OmegaPlus) := (particles z).val
  have ht (i : ℕ) : Tendsto (fun N => x (u N) i) atTop (𝓝 (x a i)) :=
    (((continuous_apply i).comp (continuous_subtype_val.comp continuous_particles)).tendsto a).comp hu
  obtain ⟨k, hk⟩ := ((tendsto_order.mp (summable_particles a).tendsto_atTop_zero).2 d hd).exists
  let L := boundedLabels r k
  have hsum (z : OmegaPlus) (hz : x z k < d) :
      InverseWishart.factorialTest φ (inverseWishartPositiveState z) =
        ∑ e ∈ L, InverseWishart.factorialLabelTerm φ (x z) e := by
    change (∑' e : Fin r ↪ ℕ, InverseWishart.factorialLabelTerm φ (x z) e) = _
    apply tsum_eq_sum
    intro e he
    obtain ⟨j, hj⟩ := not_forall.mp (fun h => he ((mem_boundedLabels e).mpr h))
    exact labelTerm_eq_zero_of_lt hcut _ e
      (((particles z).property.1 (Nat.le_of_not_gt hj)).trans_lt hz)
  rw [hsum a hk]
  apply (tendsto_finsetSum L (fun e _ => labelTerm_tendsto hφ hd hcut ht e)).congr'
  filter_upwards [(tendsto_order.mp (ht k)).2 d hk] with n hn
  exact (hsum (u n) hn).symm

end ISDE
