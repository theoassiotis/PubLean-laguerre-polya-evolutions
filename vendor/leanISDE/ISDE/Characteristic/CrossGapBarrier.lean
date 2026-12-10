import ISDE.StateTopology
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Interval.Finset.Fin

/-! The finite characteristic-polynomial gap barrier (112)–(113).
The cut is the first index in the lower group, with zero-based indices. -/

open Filter Finset Set Topology
open scoped Topology

namespace ISDE

variable {N : ℕ}

/-- The cross-cut reverse characteristic product in §4.1. -/
noncomputable def crossGapProduct (cut : Fin N) (x : WFin N) : ℝ :=
  ∏ i ∈ Finset.Iio cut, ∏ j ∈ Finset.Ici cut, (1 - x.val j / x.val i)

/-- The paper's nonintersection Lyapunov function (112). -/
noncomputable def crossGapBarrier (cut : Fin N) (x : WFin N) : ℝ :=
  -Real.log (crossGapProduct cut x)

private theorem crossGapFactor_mem (x : WFin N) (hs : StrictAnti x.val) {i j : Fin N} (hij : i < j) :
    1 - x.val j / x.val i ∈ Ioc (0:ℝ) 1 := by
  have hi : 0 < x.val i := (x.property.2 j).trans_lt (hs hij)
  have hq : x.val j / x.val i < 1 := (div_lt_one hi).mpr (hs hij)
  exact ⟨sub_pos.mpr hq,sub_le_self _ (div_nonneg (x.property.2 j) hi.le)⟩

theorem crossGapProduct_mem (cut : Fin N) (x : WFin N) (hs : StrictAnti x.val) :
    crossGapProduct cut x ∈ Ioc (0:ℝ) 1 := by
  have h (i : Fin N) (hi : i ∈ Finset.Iio cut) (j : Fin N) (hj : j ∈ Finset.Ici cut) :=
    crossGapFactor_mem x hs ((Finset.mem_Iio.mp hi).trans_le (Finset.mem_Ici.mp hj))
  refine ⟨prod_pos fun i hi => prod_pos fun j hj => (h i hi j hj).1,?_⟩
  exact prod_le_one₀ (fun i hi => (prod_pos fun j hj => (h i hi j hj).1).le)
    (fun i hi => prod_le_one₀ (fun j hj => (h i hi j hj).1.le) (fun j hj => (h i hi j hj).2))

private theorem prod_le_factor_of_mem {I : Type*} [DecidableEq I] {s : Finset I} {f : I → ℝ}
    {i : I} (hi : i ∈ s) (h : ∀ j ∈ s, f j ∈ Icc (0:ℝ) 1) : ∏ j ∈ s, f j ≤ f i := by
  calc
    ∏ j ∈ s, f j ≤ ∏ j ∈ ({i} : Finset I), f j :=
      prod_mono_of_subset_of_le_one₀ (singleton_subset_iff.mpr hi)
        (fun j hj => (h j hj).1) (fun _ _ => le_rfl) (fun j hj _ => (h j hj).2)
    _ = f i := by rw [Finset.prod_singleton]

/-- A small cross-cut relative gap forces the barrier above its logarithmic
threshold. The adjacent pair at the cut gives the pointwise input to (113). -/
theorem log_inv_le_crossGapBarrier_of_gap_le (cut : Fin N) (x : WFin N)
    (hs : StrictAnti x.val) {i j : Fin N} (hi : i < cut) (hj : cut ≤ j)
    {δ : ℝ} (hgap : 1 - x.val j / x.val i ≤ δ) :
    Real.log δ⁻¹ ≤ crossGapBarrier cut x := by
  have h (a : Fin N) (ha : a ∈ Finset.Iio cut) (b : Fin N) (hb : b ∈ Finset.Ici cut) :=
    crossGapFactor_mem x hs ((Finset.mem_Iio.mp ha).trans_le (Finset.mem_Ici.mp hb))
  have hprod : crossGapProduct cut x ≤ 1 - x.val j / x.val i := by
    unfold crossGapProduct
    apply (prod_le_factor_of_mem (Finset.mem_Iio.mpr hi) ?_).trans
    · exact prod_le_factor_of_mem (Finset.mem_Ici.mpr hj) fun b hb =>
        ⟨(h i (Finset.mem_Iio.mpr hi) b hb).1.le,(h i (Finset.mem_Iio.mpr hi) b hb).2⟩
    · intro a ha
      exact ⟨prod_nonneg fun b hb => (h a ha b hb).1.le,
        prod_le_one₀ (fun b hb => (h a ha b hb).1.le) (fun b hb => (h a ha b hb).2)⟩
  rw [Real.log_inv, crossGapBarrier]
  exact neg_le_neg (Real.log_le_log (crossGapProduct_mem cut x hs).1 (hprod.trans hgap))

theorem crossGapBarrier_nonneg (cut : Fin N) (x : WFin N) (hs : StrictAnti x.val) :
    0 ≤ crossGapBarrier cut x := by
  have h := crossGapProduct_mem cut x hs
  exact neg_nonneg.mpr (Real.log_nonpos h.1.le h.2)

/-- A deterministic mass bound on the logarithmic barrier, independent of
the tail length. `a` bounds the head below and `δ` bounds each relative
cross-gap below. This supplies a uniform initial bound for §4.1. -/
theorem crossGapBarrier_le_of_mass (cut : Fin N) (x : WFin N) (hs : StrictAnti x.val)
    (a δ : ℝ) (ha : 0 < a) (hδ : 0 < δ) (hhead : ∀ i < cut, a ≤ x.val i)
    (hgap : ∀ i < cut, ∀ j ≥ cut, δ ≤ 1 - x.val j / x.val i) :
    crossGapBarrier cut x ≤ (cut.val : ℝ) * ((gamma (embedScaled x) : ℝ) / (a * δ)) := by
  have h (i : Fin N) (hi : i ∈ Finset.Iio cut) (j : Fin N) (hj : j ∈ Finset.Ici cut) :=
    crossGapFactor_mem x hs ((Finset.mem_Iio.mp hi).trans_le (Finset.mem_Ici.mp hj))
  have he : crossGapBarrier cut x =
      ∑ i ∈ Finset.Iio cut, ∑ j ∈ Finset.Ici cut, -Real.log (1 - x.val j / x.val i) := by
    unfold crossGapBarrier crossGapProduct
    rw [Real.log_prod (fun i hi => (prod_pos fun j hj => (h i hi j hj).1).ne')]
    rw [← Finset.sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    rw [Real.log_prod (fun j hj => (h i hi j hj).1.ne'), ← Finset.sum_neg_distrib]
  have hb (i : Fin N) (hi : i ∈ Finset.Iio cut) (j : Fin N) (hj : j ∈ Finset.Ici cut) :
      -Real.log (1 - x.val j / x.val i) ≤ x.val j / (a * δ) := by
    let r := x.val j / x.val i
    have hp : 0 < 1-r := (h i hi j hj).1
    have hx : a ≤ x.val i := hhead i (Finset.mem_Iio.mp hi)
    have hh : δ ≤ 1-r := hgap i (Finset.mem_Iio.mp hi) j (Finset.mem_Ici.mp hj)
    calc
      _ = Real.log (1-r)⁻¹ := (Real.log_inv _).symm
      _ ≤ (1-r)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
      _ = r/(1-r) := by field_simp; ring
      _ = x.val j / (x.val i * (1-r)) := by rw [div_div]
      _ ≤ _ := div_le_div_of_nonneg_left (x.property.2 j) (mul_pos ha hδ)
        (mul_le_mul hx hh hδ.le (ha.le.trans hx))
  have hTail : ∑ j ∈ Finset.Ici cut, x.val j / (a*δ) ≤
      (gamma (embedScaled x) : ℝ) / (a*δ) := by
    rw [gamma_embedScaled, div_eq_mul_inv, Finset.sum_mul]
    simp_rw [div_eq_mul_inv]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => div_nonneg (x.property.2 j) (mul_pos ha hδ).le)
  rw [he]
  calc
    _ ≤ ∑ i ∈ Finset.Iio cut, ∑ j ∈ Finset.Ici cut, x.val j / (a*δ) :=
      sum_le_sum fun i hi => sum_le_sum fun j hj => hb i hi j hj
    _ ≤ ∑ _i ∈ Finset.Iio cut, (gamma (embedScaled x) : ℝ) / (a*δ) := sum_le_sum fun _ _ => hTail
    _ = _ := by rw [sum_const, Fin.card_Iio, nsmul_eq_mul]

/-- At a fixed adjacent cut of a strict positive limit, enhanced convergence
bounds the initial barriers of the finite approximations uniformly over ranks. -/
theorem eventually_crossGapBarrier_le_of_tendsto {ranks : ℕ → ℕ} {k : ℕ}
    (x : (n : ℕ) → WFin (ranks n)) (hk : ∀ n, k + 1 < ranks n)
    (a : OmegaPlus) (ha : IsStrict (particles a))
    (hx : Tendsto (fun n => embedScaled (x n)) atTop (𝓝 a))
    (hStrict : ∀ᶠ n in atTop, StrictAnti (x n).val) :
    ∃ C : ℝ, ∀ᶠ n in atTop, crossGapBarrier ⟨k + 1, hk n⟩ (x n) ≤ C := by
  let i (n : ℕ) : Fin (ranks n) := ⟨k, (Nat.lt_succ_self k).trans (hk n)⟩
  let j (n : ℕ) : Fin (ranks n) := ⟨k+1, hk n⟩
  let u := (particles a).val k
  let v := (particles a).val (k+1)
  have hu : 0 < u := ha.2 k
  have huv : v < u := ha.1 (Nat.lt_succ_self k)
  have hCoord (l : ℕ) (hl : ∀ n, l < ranks n) :
      Tendsto (fun n => (x n).val ⟨l, hl n⟩) atTop (𝓝 ((particles a).val l)) := by
    have h := (((continuous_apply l).comp (continuous_subtype_val.comp continuous_particles)).tendsto a).comp hx
    exact h.congr fun n => dite_eq_left (hl n)
  have hi : Tendsto (fun n => (x n).val (i n)) atTop (𝓝 u) := hCoord k fun n => (i n).isLt
  have hj : Tendsto (fun n => (x n).val (j n)) atTop (𝓝 v) := hCoord (k+1) hk
  have hMass := ((continuous_subtype_val.comp continuous_gamma).tendsto a).comp hx
  let b : ℝ := u / 2
  let δ : ℝ := (1 - v/u) / 2
  have hb : 0 < b := half_pos hu
  have hδ : 0 < δ := half_pos (sub_pos.mpr ((div_lt_one hu).mpr huv))
  have hiLo : ∀ᶠ n in atTop, b < (x n).val (i n) := hi.eventually_const_lt (by dsimp [b]; linarith)
  have hGapLim : Tendsto (fun n => 1 - (x n).val (j n) / (x n).val (i n)) atTop (𝓝 (1 - v/u)) :=
    tendsto_const_nhds.sub (hj.div hi hu.ne')
  have hGap : ∀ᶠ n in atTop, δ < 1 - (x n).val (j n) / (x n).val (i n) := hGapLim.eventually_const_lt (by
    change 0 < (1-v/u)/2 at hδ
    dsimp [δ]
    linarith)
  have hMassHi : ∀ᶠ n in atTop, (gamma (embedScaled (x n)) : ℝ) < (gamma a : ℝ) + 1 :=
    hMass.eventually_lt_const (lt_add_one _)
  refine ⟨(k+1 : ℕ) * (((gamma a : ℝ)+1) / (b*δ)), ?_⟩
  filter_upwards [hStrict, hiLo, hGap, hMassHi] with n hn hni hng hnm
  have hmi (m : Fin (ranks n)) (hm : m < j n) : m ≤ i n := by
    change m.val < k+1 at hm
    change m.val ≤ k
    omega
  refine (crossGapBarrier_le_of_mass (j n) (x n) hn b δ hb hδ ?_ ?_).trans ?_
  · intro m hm
    exact hni.le.trans ((x n).property.1 (hmi m hm))
  · intro m hm l hl
    have hxmi : (x n).val (i n) ≤ (x n).val m := (x n).property.1 (hmi m hm)
    have hxjl : (x n).val l ≤ (x n).val (j n) := (x n).property.1 hl
    have hRatio : (x n).val l / (x n).val m ≤ (x n).val (j n) / (x n).val (i n) :=
      (div_le_div_of_nonneg_right hxjl ((hb.trans hni).le.trans hxmi)).trans
        (div_le_div_of_nonneg_left ((x n).property.2 (j n)) (hb.trans hni) hxmi)
    exact hng.le.trans (sub_le_sub_left hRatio 1)
  · exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnm.le (mul_pos hb hδ).le) (by positivity)

end ISDE
