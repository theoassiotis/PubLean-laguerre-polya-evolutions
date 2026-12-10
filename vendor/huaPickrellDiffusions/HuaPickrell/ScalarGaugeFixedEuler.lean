module

public import HuaPickrell.ScalarEndpoint
public import HuaPickrell.ScalarGaugeCoefficients
import Mathlib.Tactic

/-! Exact uniform-mesh Euler convergence for the scalar gauge identification. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace HuaPickrell.ScalarGauge

/-- Without the rational-horizon rounding needed for joint measurability, an exact
uniform Euler grid converges to the same additive solution. -/
theorem tendsto_exactEuler {n : ℕ} {b : AdditiveEuler.Row n → AdditiveEuler.Row n} {L : ℝ≥0}
    {x : AdditiveEuler.Row n} {W : AdditiveEuler.Field n} {X : Time → AdditiveEuler.Row n} {T : Time}
    (hX : AdditiveEuler.IsSolutionOn b x W X T) (hb : LipschitzWith L b) :
    Tendsto (fun m : ℕ => AdditiveEuler.iterate b (T / (m + 1)) x W (m + 1)) atTop (𝓝 (X T)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let K : ℝ := (T : ℝ) * Real.exp ((T : ℝ) * L)
  have hK : 0 ≤ K := by positivity
  let η : ℝ := ε / (K + 1)
  have hη : 0 < η := div_pos hε (by linarith)
  obtain ⟨δ, hδ, hbound⟩ := hX.uniform_error_bound hb hη
  have hlim : Tendsto (fun m : ℕ => (T : ℝ) / (m + 1)) atTop (𝓝 0) := by
    convert (tendsto_const_div_atTop_nhds_zero_nat (T : ℝ)).comp (tendsto_add_atTop_nat 1) using 1
    funext m
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hδ))
  refine ⟨N, fun m hm => ?_⟩
  have hq : ((m + 1 : ℕ) : Time) ≠ 0 := by positivity
  have ht : ((m + 1 : ℕ) : Time) * (T / (m + 1)) = T := by
    push_cast at hq ⊢
    rw [mul_comm, div_mul_cancel₀ _ hq]
  have hh : ((T / (m + 1) : Time) : ℝ) < δ := by
    simpa only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_one, NNReal.coe_natCast] using hN m hm
  have H := hbound (T / (m + 1)) (m + 1) ht.le hh
  have hco : ((m + 1 : ℕ) : ℝ) * ((T / (m + 1) : Time) : ℝ) = (T : ℝ) := by exact_mod_cast ht
  rw [ht, hco] at H
  rw [dist_eq_norm]
  calc
    _ ≤ ((T : ℝ) * η) * Real.exp ((T : ℝ) * L) := H
    _ = η * K := by dsimp only [K]; ring
    _ < ε := by
      dsimp only [η]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < K + 1)]
      nlinarith only [hε]

/-- The scalar endpoint's row drift is the Lamperti drift used in the Gaussian gauge. -/
theorem additiveDrift_eq_beta (c d : ℝ) (z : Fin 1 → ℝ) (i : Fin 1) :
    ScalarEndpoint.additiveDrift c d z i = beta c d (z i) := by
  have hEmpty : Finset.univ.erase i = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
    fun j hj => (Finset.ne_of_mem_erase hj) (Subsingleton.elim j i)
  unfold ScalarEndpoint.additiveDrift lampertiRemainder ScalarEndpoint.parameter
  rw [hEmpty, Finset.sum_empty, add_zero, beta_eq_tanh]
  simp only [Nat.cast_one]
  ring

/-- The differentiability required by the Brownian Itô limit of the Gaussian likelihood. -/
theorem contDiff_primitive_two (c d : ℝ) : ContDiff ℝ 2 (primitive c d) := by
  have hC : ContDiff ℝ 2 Real.cosh := Real.contDiff_cosh
  have hLog := hC.log (fun y => (Real.cosh_pos y).ne')
  have hA : ContDiff ℝ 2 (fun y => Real.arctan (Real.sinh y)) :=
    Real.contDiff_arctan.comp Real.contDiff_sinh
  exact (contDiff_const.mul hLog).add (contDiff_const.mul hA)

end HuaPickrell.ScalarGauge
