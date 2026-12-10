module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-! A finite positive sum has the same common logarithmic growth rate as
its summands. This deterministic lemma keeps all time variables continuous. -/

@[expose] public section

open Set Filter
open scoped NNReal Topology BigOperators

namespace MatrixBougerol.RowNormDecayFiniteSum

theorem finite_positive_sum_log_rate
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → ℝ≥0 → ℝ) (L : ℝ) (hpos : ∀ i t, 0 < f i t)
    (hlim : ∀ i, Tendsto (fun t : ℝ≥0 => Real.log (f i t) / (t : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun t : ℝ≥0 => Real.log (∑ i, f i t) / (t : ℝ)) atTop (𝓝 L) := by
  classical
  let m := fun t : ℝ≥0 => Finset.univ.sup' Finset.univ_nonempty
    (fun i : ι => Real.log (f i t) / (t : ℝ))
  have hm : Tendsto m atTop (𝓝 L) := by
    simpa only [Finset.sup'_const] using
      (Filter.Tendsto.finset_sup'_nhds_apply Finset.univ_nonempty (fun i _ => hlim i))
  have hcard : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hs (t) : 0 < ∑ i, f i t := Finset.sum_pos (fun i _ => hpos i t) Finset.univ_nonempty
  let i₀ : ι := Classical.choice inferInstance
  have hlo : ∀ᶠ t : ℝ≥0 in atTop, Real.log (f i₀ t) / (t : ℝ) ≤
      Real.log (∑ i, f i t) / (t : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with t ht
    have ht0 : 0 < (t : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one ht)
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (hpos i₀ t) (Finset.single_le_sum (fun i _ => (hpos i t).le) (Finset.mem_univ i₀))) ht0.le
  have hhi : ∀ᶠ t : ℝ≥0 in atTop, Real.log (∑ i, f i t) / (t : ℝ) ≤
      m t + Real.log (Fintype.card ι : ℝ) / (t : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with t ht
    have ht0 : 0 < (t : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one ht)
    have hf (i : ι) : f i t ≤ Real.exp ((t : ℝ) * m t) := by
      rw [← Real.exp_log (hpos i t)]
      apply Real.exp_le_exp.mpr
      have h := Finset.le_sup' (fun i : ι => Real.log (f i t) / (t : ℝ)) (Finset.mem_univ i)
      exact (div_le_iff₀ ht0).mp h |>.trans_eq (mul_comm _ _)
    have hsum : ∑ i, f i t ≤ (Fintype.card ι : ℝ) * Real.exp ((t : ℝ) * m t) := by
      have hh := Finset.sum_le_sum (s := (Finset.univ : Finset ι)) (fun i _ => hf i)
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hh
    calc
      _ ≤ Real.log ((Fintype.card ι : ℝ) * Real.exp ((t : ℝ) * m t)) / (t : ℝ) :=
        div_le_div_of_nonneg_right (Real.log_le_log (hs t) hsum) ht0.le
      _ = _ := by
        rw [Real.log_mul hcard.ne' (Real.exp_ne_zero _), Real.log_exp]
        field_simp
        ring
  have hzero : Tendsto (fun t : ℝ≥0 => Real.log (Fintype.card ι : ℝ) / (t : ℝ)) atTop (𝓝 0) :=
    (NNReal.tendsto_coe_atTop.mpr tendsto_id).const_div_atTop _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim i₀) (by simpa only [add_zero] using hm.add hzero) hlo hhi

end MatrixBougerol.RowNormDecayFiniteSum
