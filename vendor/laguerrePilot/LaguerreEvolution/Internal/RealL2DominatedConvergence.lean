module

public import LaguerreEvolution.Internal.ItoL2Extension
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! A dominated convergence producer for actual real L² classes. -/

public section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace LaguerreGeneral.Internal

lemma realL2_dominated_limit {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : ℕ → α → ℝ) (g h : α → ℝ) (hf : ∀ n, MemLp (f n) 2 μ)
    (hh : MemLp h 2 μ) (hbound : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ ‖h x‖)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (nhds (g x))) :
    ∃ hg : MemLp g 2 μ,
      Tendsto (fun n => (hf n).toLp (f n)) atTop (nhds (hg.toLp g)) := by
  have hgmeas : AEStronglyMeasurable g μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hf n).aestronglyMeasurable) hlim
  have hgbound : ∀ᵐ x ∂μ, ‖g x‖ ≤ ‖h x‖ := by
    filter_upwards [hlim, ae_all_iff.mpr hbound] with x hx hb
    exact le_of_tendsto hx.norm (Filter.Eventually.of_forall hb)
  have hg : MemLp g 2 μ := hh.of_le hgmeas hgbound
  refine ⟨hg, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have hsq : Tendsto (fun n => ∫ x, (f n x - g x) ^ 2 ∂μ) atTop (nhds 0) := by
    have hdom (n) : ∀ᵐ x ∂μ, ‖(f n x - g x) ^ 2‖ ≤ 4 * (h x) ^ 2 := by
      filter_upwards [hbound n, hgbound] with x hfx hgx
      have hd : ‖f n x - g x‖ ≤ 2 * ‖h x‖ :=
        (norm_sub_le _ _).trans (by linarith only [hfx, hgx])
      calc
        _ = ‖f n x - g x‖ ^ 2 := norm_pow _ _
        _ ≤ (2 * ‖h x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hd 2
        _ = 4 * h x ^ 2 := by rw [mul_pow, Real.norm_eq_abs, sq_abs]; ring
    have hc := tendsto_integral_of_dominated_convergence
      (F := fun n x => (f n x - g x) ^ 2) (f := fun _ => (0 : ℝ)) (fun x => 4 * h x ^ 2)
      (fun n => ((hf n).aestronglyMeasurable.sub hgmeas).pow 2)
      (hh.integrable_sq.const_mul 4) hdom (by
        filter_upwards [hlim] with x hx
        simpa only [sub_self, zero_pow (by decide : 2 ≠ 0)] using
          (hx.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => g x) atTop (nhds (g x)))).pow 2)
    simpa only [integral_zero] using hc
  have heq (n) : ‖(hf n).toLp (f n) - hg.toLp g‖ ^ 2 = ∫ x, (f n x - g x) ^ 2 ∂μ := by
    rw [realL2_norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub ((hf n).toLp (f n)) (hg.toLp g),
      (hf n).coeFn_toLp, hg.coeFn_toLp] with x hsub hfn hgn
    simpa only [Pi.sub_apply, hfn, hgn] using congrArg (fun r : ℝ => r ^ 2) hsub
  have hnormsq : Tendsto (fun n => ‖(hf n).toLp (f n) - hg.toLp g‖ ^ 2) atTop (nhds 0) := by
    simpa only [heq] using hsq
  have hc := (Real.continuous_sqrt.tendsto 0).comp hnormsq
  change Tendsto (fun n => Real.sqrt (‖(hf n).toLp (f n) - hg.toLp g‖ ^ 2)) atTop
    (nhds (Real.sqrt 0)) at hc
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hc

end LaguerreGeneral.Internal
