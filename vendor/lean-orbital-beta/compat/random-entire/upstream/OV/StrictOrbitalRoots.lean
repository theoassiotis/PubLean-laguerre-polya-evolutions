module

public import OV.OrbitalPolynomial
public import OV.StateSpaces
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

open Finset Polynomial
open scoped Topology

namespace OV.Orbital

/-- The polynomial of an ordered root tuple, with every multiplicity retained. -/
noncomputable def rootPolynomial {N : ℕ} (x : Tuple N) : ℝ[X] :=
  ∏ i, (X - C (x.x i))

theorem rootPolynomial_monic {N : ℕ} (x : Tuple N) : (rootPolynomial x).Monic :=
  monic_prod_X_sub_C x.x _

theorem rootPolynomial_natDegree {N : ℕ} (x : Tuple N) : (rootPolynomial x).natDegree = N := by
  unfold rootPolynomial
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (x.x i))]
  simp

/-- The sign of the delete-one product for a strictly decreasing top row. -/
theorem delete_product_sign {N : ℕ} (y : Tuple (N + 1)) (hy : StrictAnti y.x)
    (j : Fin (N + 1)) :
    0 < (-1 : ℝ) ^ j.val * ∏ k ∈ Finset.univ.erase j, (y.x j - y.x k) := by
  classical
  have hs : (Finset.univ : Finset (Fin (N + 1))).erase j = Finset.Iio j ∪ Finset.Ioi j := by
    ext k
    simp only [mem_erase, mem_univ, and_true, mem_union, mem_Iio, mem_Ioi]
    exact ne_iff_lt_or_gt
  have hd : Disjoint (Finset.Iio j) (Finset.Ioi j) := (Finset.disjoint_Ioi_Iio j).symm
  have he : (∏ k ∈ Finset.Iio j, (y.x j - y.x k)) =
      (-1 : ℝ) ^ j.val * ∏ k ∈ Finset.Iio j, (y.x k - y.x j) := by
    rw [← Fin.card_Iio j, ← Finset.prod_neg]
    apply Finset.prod_congr rfl
    intro k _
    ring
  rw [hs, Finset.prod_union hd, he]
  have hsq : (-1 : ℝ) ^ j.val * (-1 : ℝ) ^ j.val = 1 := by
    rw [← mul_pow]
    norm_num
  have hp : 0 < ∏ k ∈ Finset.Iio j, (y.x k - y.x j) :=
    Finset.prod_pos (fun k hk => sub_pos.mpr (hy (Finset.mem_Iio.mp hk)))
  have hq : 0 < ∏ k ∈ Finset.Ioi j, (y.x j - y.x k) :=
    Finset.prod_pos (fun k hk => sub_pos.mpr (hy (Finset.mem_Ioi.mp hk)))
  calc
    0 < (∏ k ∈ Finset.Iio j, (y.x k - y.x j)) *
        (∏ k ∈ Finset.Ioi j, (y.x j - y.x k)) := mul_pos hp hq
    _ = ((-1 : ℝ) ^ j.val * (-1 : ℝ) ^ j.val) *
        ((∏ k ∈ Finset.Iio j, (y.x k - y.x j)) *
          (∏ k ∈ Finset.Ioi j, (y.x j - y.x k))) := by rw [hsq, one_mul]
    _ = _ := by ring

/-- A strictly positive weight gives the alternating nonzero endpoint values. -/
theorem weighted_eval_sign {N : ℕ} (y : Tuple (N + 1)) (hy : StrictAnti y.x)
    (d : Fin (N + 1) → ℝ) (hd : ∀ j, 0 < d j) (j : Fin (N + 1)) :
    0 < (-1 : ℝ) ^ j.val * (weightedDeletePolynomial y d).eval (y.x j) := by
  rw [weightedDeletePolynomial_eval_entry]
  have := mul_pos (hd j) (delete_product_sign y hy j)
  nlinarith

/-- For simple top rows and strictly positive weights there is a root in every
open gap. The general closed-gap result is obtained later by compactness. -/
theorem exists_root_in_gap {N : ℕ} (y : Tuple (N + 1)) (hy : StrictAnti y.x)
    (d : Fin (N + 1) → ℝ) (hd : ∀ j, 0 < d j) (i : Fin N) :
    ∃ t ∈ Set.Ioo (y.x i.succ) (y.x i.castSucc), (weightedDeletePolynomial y d).eval t = 0 := by
  let f (t : ℝ) := (-1 : ℝ) ^ i.val * (weightedDeletePolynomial y d).eval t
  have ha : f (y.x i.succ) < 0 := by
    have h := weighted_eval_sign y hy d hd i.succ
    simp only [Fin.val_succ, pow_succ] at h
    dsimp [f]
    nlinarith
  have hb : 0 < f (y.x i.castSucc) := weighted_eval_sign y hy d hd i.castSucc
  have hab : y.x i.succ < y.x i.castSucc := hy (by exact Fin.castSucc_lt_succ)
  have hc : Continuous f := continuous_const.mul (weightedDeletePolynomial y d).continuous
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc hab.le hc.continuousOn ⟨ha.le, hb.le⟩
  have hta : y.x i.succ < t := lt_of_le_of_ne ht.1 (by intro h; subst t; linarith)
  have htb : t < y.x i.castSucc := lt_of_le_of_ne ht.2 (by intro h; subst t; linarith)
  refine ⟨t, ⟨hta, htb⟩, ?_⟩
  have hn : (-1 : ℝ) ^ i.val ≠ 0 := pow_ne_zero _ (by norm_num)
  exact (mul_eq_zero.mp he).resolve_left hn

/-- A monic degree-N polynomial with N distinct displayed roots is their product. -/
theorem eq_rootPolynomial_of_distinct_roots {N : ℕ} (p : ℝ[X]) (hp : p.Monic)
    (hdeg : p.natDegree ≤ N) (x : Tuple N) (hx : Function.Injective x.x)
    (hr : ∀ i, p.eval (x.x i) = 0) : p = rootPolynomial x := by
  classical
  let s : Multiset ℝ := (Finset.univ : Finset (Fin N)).val.map x.x
  have hs : s.Nodup := Multiset.Nodup.map hx Finset.univ.nodup
  have hsle : s ≤ p.roots := (Multiset.le_iff_subset hs).mpr (by
    intro r hr'
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hr'
    exact (Polynomial.mem_roots hp.ne_zero).mpr (hr i))
  have hdvd := (s.prod_X_sub_C_dvd_iff_le_roots hp.ne_zero).mpr hsle
  have hprod : (s.map (fun r => X - C r)).prod = rootPolynomial x := by
    simp only [s, Multiset.map_map, Function.comp_def, rootPolynomial]
    rfl
  rw [hprod] at hdvd
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le (rootPolynomial_monic x) hp hdvd
    (by rw [rootPolynomial_natDegree]; exact hdeg)

/-- Strict-case ordered real-root representation. -/
theorem exists_strict_interlacing_roots {N : ℕ} (y : Tuple (N + 1)) (hy : StrictAnti y.x)
    (d : Fin (N + 1) → ℝ) (hd : ∀ j, 0 < d j) (hs : ∑ j, d j = 1) :
    ∃ x : Tuple N, Interlaces x y ∧ weightedDeletePolynomial y d = rootPolynomial x := by
  classical
  choose r hrgap hrzero using exists_root_in_gap y hy d hd
  have hro : StrictAnti r := by
    intro i j hij
    have hm : i.succ ≤ j.castSucc := by change i.val + 1 ≤ j.val; omega
    exact (hrgap j).2.trans_le ((y.ordered hm).trans (hrgap i).1.le)
  let x : Tuple N := ⟨r, hro.antitone⟩
  refine ⟨x, ?_, eq_rootPolynomial_of_distinct_roots _ (weightedDeletePolynomial_monic y d hs)
    (weightedDeletePolynomial_natDegree_le y d) x hro.injective hrzero⟩
  intro i
  exact ⟨(hrgap i).2.le, (hrgap i).1.le⟩

end OV.Orbital
