module

public import LaguerreEvolution.Internal.LaguerreStrictInitialApproximation
public import LaguerreEvolution.Internal.JacobiLimitDriftIntegrability
import Mathlib.Tactic

/-! The actual synchronous contraction of a strict source family gives L1
convergence to its common weak-start limit, by nonnegative Fatou. -/

public section

open Set Filter MeasureTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

lemma laguerreStrictInitialState_pair_l1_bound (n : ℕ) (x : Fin n → ℝ) (k m : ℕ) :
    (∑ i, |laguerreStrictInitialState n x k i-laguerreStrictInitialState n x (k+m) i|) ≤
      2*(n : ℝ)^2*(1/16 : ℝ)^k := by
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    abs_sub_le (laguerreStrictInitialState n x k i) (x i) (laguerreStrictInitialState n x (k+m) i)
  rw [Finset.sum_add_distrib] at ht
  simp only [abs_sub_comm (x _)] at ht
  have hk := laguerreStrictInitialState_l1 n x k
  have hm := laguerreStrictInitialState_l1 n x (k+m)
  have hp : (1/16 : ℝ)^(k+m) ≤ (1/16 : ℝ)^k := by
    rw [pow_add]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have hh := mul_le_mul_of_nonneg_left hp (sq_nonneg (n : ℝ))
  nlinarith only [ht,hk,hm,hh]

set_option backward.isDefEq.respectTransparency false in
lemma laguerre_weak_limit_l1_of_pair_contraction
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (n : ℕ) (x : Fin n → ℝ)
    (X : ℕ → ℝ≥0 → Ω → Fin n → ℝ) (Y : ℝ≥0 → Ω → Fin n → ℝ)
    (hconv : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun k => X k t ω) atTop (𝓝 (Y t ω)))
    (hpair : ∀ k m T, Integrable (fun ω => ∑ i, |X k T ω i-X m T ω i|) P ∧
      (∫ ω, ∑ i, |X k T ω i-X m T ω i| ∂P) ≤
        ∑ i, |laguerreStrictInitialState n x k i-laguerreStrictInitialState n x m i|) :
    ∀ k T, Integrable (fun ω => ∑ i, |X k T ω i-Y T ω i|) P ∧
      (∫ ω, ∑ i, |X k T ω i-Y T ω i| ∂P) ≤ 2*(n : ℝ)^2*(1/16 : ℝ)^k := by
  intro k T
  apply nonnegative_ae_limit_integrable_of_uniform_integral_bound P
    (fun m ω => ∑ i, |X k T ω i-X (k+m) T ω i|)
    (fun ω => ∑ i, |X k T ω i-Y T ω i|)
    (fun m => (hpair k (k+m) T).1)
    (fun m => Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    _ _ (fun m => (hpair k (k+m) T).2.trans (laguerreStrictInitialState_pair_l1_bound n x k m))
  filter_upwards [hconv] with ω hc
  have ht : Tendsto (fun m => X (k+m) T ω) atTop (𝓝 (Y T ω)) := by
    simpa only [Function.comp_def,Nat.add_comm] using (hc T).comp (tendsto_add_atTop_nat k)
  apply tendsto_finsetSum
  intro i _
  exact (tendsto_const_nhds.sub (((continuous_apply i).tendsto _).comp ht)).abs

end LaguerreGeneral.Internal
