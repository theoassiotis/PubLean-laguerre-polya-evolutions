module

public import GLNSpde.Finite.LogBridgeShiftSupportGaussian
public import Mathlib.Topology.ContinuousMap.Compact

/-! Finite Brownian covariance shifts contain the polygonal interpolants
of every continuous function with zero endpoints. -/

@[expose] public section

noncomputable section

open Finset
open scoped NNReal BigOperators

namespace GLNSpde
open Draft

private theorem exists_mesh_cell {N : ℕ} (hN : 0 < N) {u h : ℝ}
    (hu : 0 ≤ u) (huN : u ≤ (N : ℝ) * h) :
    ∃ i < N, (i : ℝ) * h ≤ u ∧ u ≤ ((i + 1 : ℕ) : ℝ) * h := by
  let p : ℕ → Prop := fun i => u ≤ ((i + 1 : ℕ) : ℝ) * h
  have hex : ∃ i, p i := ⟨N - 1, by
    change u ≤ ((N - 1 + 1 : ℕ) : ℝ) * h
    rw [Nat.sub_add_cancel hN]
    exact huN⟩
  classical
  let i := Nat.find hex
  have hi : p i := Nat.find_spec hex
  have hiN : i < N := by
    have hb : i ≤ N - 1 := Nat.find_min' hex (by
      change u ≤ ((N - 1 + 1 : ℕ) : ℝ) * h
      rw [Nat.sub_add_cancel hN]
      exact huN)
    omega
  refine ⟨i, hiN, ?_, hi⟩
  by_cases h0 : i = 0
  · simpa [h0] using hu
  · have hlt : i - 1 < i := by omega
    have hbad : ¬ p (i - 1) := Nat.find_min hex hlt
    change ¬ (u ≤ ((i - 1 + 1 : ℕ) : ℝ) * h) at hbad
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at hbad
    exact (lt_of_not_ge hbad).le

private theorem mesh_linear_ramp {N i : ℕ} {u h : ℝ} (hh : 0 < h) (hi : i < N)
    (hlo : (i : ℝ) * h ≤ u) (hhi : u ≤ ((i + 1 : ℕ) : ℝ) * h)
    (a : ℕ → ℝ) :
    (∑ j ∈ range N, (a (j + 1) - a j) / h *
        (min u (((j + 1 : ℕ) : ℝ) * h) - min u ((j : ℝ) * h))) =
      a i - a 0 + (a (i + 1) - a i) / h * (u - (i : ℝ) * h) := by
  let F (j : ℕ) : ℝ := (a (j + 1) - a j) / h *
    (min u (((j + 1 : ℕ) : ℝ) * h) - min u ((j : ℝ) * h))
  have hpre (j : ℕ) (hj : j ∈ range i) : F j = a (j+1) - a j := by
    have hji : j + 1 ≤ i := Nat.succ_le_of_lt (mem_range.mp hj)
    have hs : ((j + 1 : ℕ) : ℝ) * h ≤ u :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hji) hh.le).trans hlo
    have ht : (j : ℝ) * h ≤ u :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_succ j)) hh.le).trans hs
    dsimp only [F]
    rw [min_eq_right hs, min_eq_right ht]
    have he : ((j + 1 : ℕ) : ℝ) * h - (j : ℝ) * h = h := by
      push_cast
      ring
    rw [he, div_mul_cancel₀ _ hh.ne']
  have hpost (j : ℕ) (hj : j ∈ Ico (i + 1) N) : F j = 0 := by
    have hij : i + 1 ≤ j := (mem_Ico.mp hj).1
    have hs : u ≤ (j : ℝ) * h := hhi.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hh.le)
    have ht : u ≤ ((j + 1 : ℕ) : ℝ) * h := hs.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_succ j)) hh.le)
    dsimp only [F]
    rw [min_eq_left ht, min_eq_left hs, sub_self, mul_zero]
  change (∑ j ∈ range N, F j) = _
  rw [← sum_range_add_sum_Ico F (Nat.succ_le_of_lt hi), sum_range_succ,
    sum_congr rfl hpost, sum_const_zero, add_zero, sum_congr rfl hpre,
    sum_range_sub]
  dsimp only [F]
  rw [min_eq_left hhi, min_eq_right hlo]

private theorem sum_sub_real {ι : Type} (s : Finset ι) (f g : ι → ℝ) :
    (∑ i ∈ s, (f i - g i)) = (∑ i ∈ s, f i) - ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi hs =>
    simp only [sum_insert hi, hs]
    ring

/-- A continuous path on the window beginning and ending at zero has,
for each positive tolerance, a uniform approximation by a finite sum of
bridge covariance paths and their scalar multiples. -/
theorem exists_bridgeCovarianceShift_approx {T : Time} (hT : 0 < T)
    (f : C(Window 0 T, ℝ))
    (h0 : f ⟨0, le_rfl, hT.le⟩ = 0) (h1 : f ⟨T, hT.le, le_rfl⟩ = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (m : Fin N → Time) (c : Fin N → ℝ),
      (∀ j, m j ≤ T) ∧
      ∀ t : Window 0 T, |(∑ j, c j • bridgeCovariancePath T (m j)) t.val - f t| < ε := by
  obtain ⟨δ, hδ, hcont⟩ := f.uniform_continuity (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (max 0 ((T : ℝ) / δ))
  have hN' : (0 : ℝ) < N := (le_max_left 0 _).trans_lt hN
  have hN0 : 0 < N := by exact_mod_cast hN'
  let h : Time := T / N
  have hh : 0 < (h : ℝ) := by
    change 0 < (T : ℝ) / (N : ℝ)
    exact div_pos (show 0 < (T : ℝ) from hT) hN'
  have hδh : (h : ℝ) < δ := by
    change (T : ℝ) / (N : ℝ) < δ
    rw [div_lt_iff₀ hN']
    have hn := (div_lt_iff₀ hδ).mp ((le_max_right _ _).trans_lt hN)
    linarith only [hn]
  let m₀ (j : ℕ) : Time := j * h
  have hTN : m₀ N = T := by
    apply NNReal.coe_injective
    change (N : ℝ) * ((T : ℝ) / (N : ℝ)) = T
    rw [mul_comm, div_mul_cancel₀ _ hN'.ne']
  have hmesh (j : ℕ) (hj : j ≤ N) : m₀ j ≤ T := by
    rw [← hTN]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) bot_le
  let r (j : ℕ) : Window 0 T := ⟨min (m₀ j) T, bot_le, min_le_right _ _⟩
  let a (j : ℕ) := f (r j)
  have hr (j : ℕ) (hj : j ≤ N) : (r j).val = m₀ j := min_eq_left (hmesh j hj)
  have ha0 : a 0 = 0 := by
    exact (congrArg f (Subtype.ext (show (min (m₀ 0) T) = 0 by simp [m₀]))).trans h0
  have haN : a N = 0 := by
    exact (congrArg f (Subtype.ext (show (min (m₀ N) T) = T by simp [hTN]))).trans h1
  let c₀ (j : ℕ) := (a (j+1) - a j) / (h : ℝ)
  let m (index : Fin (N + N)) : Time :=
    Fin.addCases (fun j => m₀ (j.val+1)) (fun j => m₀ j.val) index
  let c (index : Fin (N + N)) : ℝ :=
    Fin.addCases (fun j => c₀ j.val) (fun j => -c₀ j.val) index
  refine ⟨N + N, m, c, ?_, ?_⟩
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa only [m, Fin.addCases_left] using hmesh (i.val+1) (Nat.succ_le_of_lt i.isLt)
    · simpa only [m, Fin.addCases_right] using hmesh i.val i.isLt.le
  intro t
  have htop : (t.val : ℝ) ≤ (N : ℝ) * ↑h := by
    exact (t.property.2.trans_eq hTN.symm : t.val ≤ m₀ N)
  obtain ⟨i, hiN, hlow, hhigh⟩ :=
    exists_mesh_cell (u := NNReal.toReal t.val) hN0 t.val.2 htop
  have hmeshGap (j : ℕ) :
      ((m₀ (j+1) : Time) : ℝ) - (m₀ j : ℝ) = (h : ℝ) := by
    change ((j + 1 : ℕ) : ℝ) * ↑h - (j : ℝ) * ↑h = ↑h
    push_cast
    ring
  have he :
      (∑ j : Fin (N+N), c j • bridgeCovariancePath T (m j)) t.val =
        a i + (a (i+1) - a i) / (h : ℝ) * ((t.val : ℝ) - (i : ℝ) * ↑h) := by
    rw [Fin.sum_univ_add]
    simp only [m, c, Fin.addCases_left, Fin.addCases_right, ContinuousMap.add_apply,
      ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
    have hc j : bridgeCovariancePath T (m₀ j) t.val =
        min (t.val : ℝ) ((j : ℝ) * h) - (t.val : ℝ) / (T : ℝ) * ((j : ℝ) * h) := by
      change bridgeCov T (min t.val T) (m₀ j) = _
      rw [min_eq_left t.property.2]
      unfold bridgeCov
      simp only [NNReal.coe_min, m₀, NNReal.coe_mul, NNReal.coe_natCast]
      ring
    rw [← Finset.sum_add_distrib]
    let F (j : ℕ) := c₀ j * bridgeCovariancePath T (m₀ (j+1)) t.val +
      -c₀ j * bridgeCovariancePath T (m₀ j) t.val
    change (∑ j : Fin N, F j.val) = _
    rw [Fin.sum_univ_eq_sum_range F]
    have hterm j :
        c₀ j * bridgeCovariancePath T (m₀ (j+1)) t.val +
          -c₀ j * bridgeCovariancePath T (m₀ j) t.val =
          (a (j+1) - a j) / (h : ℝ) *
            (min (t.val : ℝ) (((j + 1 : ℕ) : ℝ) * h) -
              min (t.val : ℝ) ((j : ℝ) * h)) -
            ((t.val : ℝ) / (T : ℝ)) * (a (j+1) - a j) := by
      rw [hc, hc]
      dsimp only [c₀]
      push_cast
      field_simp [hh.ne']
      ring
    rw [sum_congr rfl (fun j _ => hterm j), sum_sub_real, ← Finset.mul_sum,
      sum_range_sub]
    simp only [haN, ha0, sub_zero, mul_zero]
    simpa only [ha0, sub_zero] using mesh_linear_ramp hh hiN hlow hhigh a
  have hdistLeft : dist (r i) t < δ := by
    change |((r i).val : ℝ) - (t.val : ℝ)| < δ
    rw [hr i hiN.le]
    change |((i : ℝ) * ↑h) - (t.val : ℝ)| < δ
    rw [abs_of_nonpos (show (i : ℝ) * ↑h - (t.val : ℝ) ≤ 0 from sub_nonpos.mpr hlow)]
    have hi' : (((i + 1 : ℕ) : ℝ) * ↑h) - (i : ℝ) * ↑h = ↑h := hmeshGap i
    have hbound : -((i : ℝ) * ↑h - (t.val : ℝ)) ≤ ↑h := by
      rw [neg_sub]
      exact (sub_le_sub_right hhigh ((i : ℝ) * ↑h)).trans_eq hi'
    exact hbound.trans_lt hδh
  have hdistRight : dist (r (i+1)) t < δ := by
    change |((r (i+1)).val : ℝ) - (t.val : ℝ)| < δ
    rw [hr (i+1) (Nat.succ_le_of_lt hiN)]
    change |(((i + 1 : ℕ) : ℝ) * ↑h) - (t.val : ℝ)| < δ
    rw [abs_of_nonneg (show ((i + 1 : ℕ) : ℝ) * ↑h - (t.val : ℝ) ≥ 0 from sub_nonneg.mpr hhigh)]
    have hi' : (((i + 1 : ℕ) : ℝ) * ↑h) - (i : ℝ) * ↑h = ↑h := hmeshGap i
    exact ((sub_le_sub_left hlow (((i + 1 : ℕ) : ℝ) * ↑h)).trans_eq hi').trans_lt hδh
  have ha : |a i - f t| < ε / 2 := hcont hdistLeft
  have hb : |a (i+1) - f t| < ε / 2 := hcont hdistRight
  let u := ((t.val : ℝ) - (i : ℝ) * ↑h) / (h : ℝ)
  have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hlow) hh.le
  have hu1 : u ≤ 1 := by
    have hh' : (((i + 1 : ℕ) : ℝ) * ↑h) - (i : ℝ) * ↑h = ↑h := hmeshGap i
    apply (div_le_one hh).mpr
    exact (sub_le_sub_right hhigh ((i : ℝ) * ↑h)).trans_eq hh'
  rw [he]
  have hlin :
      a i + (a (i+1) - a i) / (h : ℝ) * ((t.val : ℝ) - (i : ℝ) * ↑h) - f t =
        (1-u) * (a i - f t) + u * (a (i+1) - f t) := by
    dsimp only [u]
    ring
  rw [hlin]
  have hn : 0 ≤ 1-u := sub_nonneg.mpr hu1
  calc
    _ ≤ |(1-u) * (a i - f t)| + |u * (a (i+1) - f t)| := abs_add_le _ _
    _ = (1-u) * |a i - f t| + u * |a (i+1) - f t| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hn, abs_of_nonneg hu0]
    _ ≤ (1-u) * (ε / 2) + u * (ε / 2) :=
      add_le_add (mul_le_mul_of_nonneg_left ha.le hn) (mul_le_mul_of_nonneg_left hb.le hu0)
    _ < ε := by nlinarith only [hε]

end GLNSpde
