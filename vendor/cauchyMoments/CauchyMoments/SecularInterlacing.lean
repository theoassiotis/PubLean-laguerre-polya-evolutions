module
public import CauchyMoments.InterlacingVandermonde
public import CauchyMoments.SecularJacobian
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Order.Hom.Set
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
/-!
# Secular polynomial and strict interlacing

For a strictly increasing real node tuple, the literal trace-and-residue
map is a bijection from strictly interlacing root tuples onto a free real
trace coordinate and strictly positive residues. The zero-node case is
included.

Finite polynomial interpolation reconstructs the secular polynomial from
its prospective roots and proves injection. Alternating signs at the nodes,
polynomial intermediate values and positive leading-term growth supply one
root in each ordered region, proving surjection and the exact image.

These are real scalar-coordinate results, with no matrix spectral or Weyl
integration formula assumed or asserted.
-/

public section
noncomputable section
open Polynomial MeasureTheory Set Finset Filter
namespace CauchyMoments

@[expose] def strictSecularInterlacing {n : ℕ} (x : Fin n → ℝ)
    (lam : Fin (n+1) → ℝ) : Prop :=
  ∀ i : Fin n, lam i.castSucc < x i ∧ x i < lam i.succ

theorem strictMono_of_strictSecularInterlacing {n : ℕ} (x : Fin n → ℝ)
    (lam : Fin (n+1) → ℝ) (h : strictSecularInterlacing x lam) : StrictMono lam := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  exact lt_trans (h i).1 (h i).2

@[expose] def secularPolynomial {n : ℕ} (x : Fin n → ℝ) (a : ℝ) (r : Fin n → ℝ) : ℝ[X] :=
  (X-C a)*(∏ i : Fin n, (X-C (x i))) -
    ∑ i : Fin n, C (r i)*(∏ k ∈ Finset.univ.erase i, (X-C (x k)))

private theorem monic_nodes_product {n : ℕ} (x : Fin n → ℝ) :
    (∏ i : Fin n, (X-C (x i))).Monic := by
  exact monic_prod_of_monic _ _ (fun i hi => monic_X_sub_C (x i))

private theorem natDegree_nodes_product {n : ℕ} (x : Fin n → ℝ) :
    (∏ i : Fin n, (X-C (x i))).natDegree = n := by
  rw [natDegree_prod_of_monic _ _ (fun i hi => monic_X_sub_C (x i))]
  simp

private theorem natDegree_erased_nodes_product {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    (∏ k ∈ Finset.univ.erase i, (X-C (x k))).natDegree = n-1 := by
  rw [natDegree_prod_of_monic _ _ (fun k hk => monic_X_sub_C (x k))]
  simp

theorem secularPolynomial_isMonicOfDegree {n : ℕ} (x : Fin n → ℝ) (a : ℝ) (r : Fin n → ℝ) :
    IsMonicOfDegree (secularPolynomial x a r) (n+1) := by
  have hp : IsMonicOfDegree (∏ i : Fin n, (X-C (x i))) n :=
    ⟨natDegree_nodes_product x, monic_nodes_product x⟩
  have hm : IsMonicOfDegree ((X-C a)*(∏ i : Fin n, (X-C (x i)))) (n+1) := by
    have hh := (show IsMonicOfDegree (X-C a : ℝ[X]) 1 from
      ⟨natDegree_X_sub_C a, monic_X_sub_C a⟩).mul hp
    simpa only [Nat.add_comm] using hh
  apply hm.sub
  apply Nat.lt_succ_of_le
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_le _ _).trans ((natDegree_erased_nodes_product x i).le.trans (by omega))

theorem coeff_secularPolynomial_degree_pred {n : ℕ} (x : Fin n → ℝ) (a : ℝ) (r : Fin n → ℝ) :
    (secularPolynomial x a r).coeff n = -a-∑ i, x i := by
  rw [secularPolynomial, coeff_sub, finsetSum_coeff]
  have hs : (∑ i : Fin n, (C (r i)*(∏ k ∈ Finset.univ.erase i, (X-C (x k)))).coeff n) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    apply coeff_eq_zero_of_natDegree_lt
    exact (natDegree_C_mul_le _ _).trans_lt (by
      rw [natDegree_erased_nodes_product]
      have := i.isLt
      omega)
  rw [hs, sub_zero]
  have hp : (X-C a)*(∏ i : Fin n, (X-C (x i))) = ∏ i : Fin (n+1), (X-C (Fin.cons a x i)) := by
    rw [Fin.prod_univ_succ]
    simp
  rw [hp]
  have hd := natDegree_nodes_product (Fin.cons a x)
  have hn := prod_X_sub_C_nextCoeff (s := Finset.univ) (Fin.cons a x)
  rw [nextCoeff, hd, ite_eq_right (by omega : ¬n+1=0), Nat.add_sub_cancel] at hn
  rw [hn, Fin.sum_univ_succ]
  simp
  ring

theorem secularPolynomial_eval_node {n : ℕ} (x : Fin n → ℝ)
    (a : ℝ) (r : Fin n → ℝ) (i : Fin n) :
    (secularPolynomial x a r).eval (x i) =
      -r i*(∏ k ∈ Finset.univ.erase i, (x i-x k)) := by
  simp only [secularPolynomial, eval_sub, eval_mul, eval_X, eval_C,
    eval_prod, eval_finsetSum]
  have hp : (∏ k : Fin n, (x i-x k)) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp
  rw [hp, mul_zero, zero_sub]
  rw [Finset.sum_eq_single i]
  · ring
  · intro j hj hji
    have he : (∏ k ∈ Finset.univ.erase j, (x i-x k)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hji, Finset.mem_univ i⟩)
      simp
    rw [he, mul_zero]
  · simp

private theorem alternating_product_pos {ι : Type*} [DecidableEq ι]
    (s t : Finset ι) (hd : Disjoint s t) (f : ι → ℝ)
    (hs : ∀ i ∈ s, 0<f i) (ht : ∀ i ∈ t, f i<0) :
    0 < (-1:ℝ)^t.card * ∏ i ∈ s∪t, f i := by
  have he : (-1:ℝ)^t.card * ∏ i ∈ s∪t, f i =
      (∏ i ∈ s, f i)*(∏ i ∈ t, -f i) := by
    rw [Finset.prod_union hd, Finset.prod_neg]
    ring
  rw [he]
  exact mul_pos (Finset.prod_pos hs) (Finset.prod_pos (fun i hi => neg_pos.mpr (ht i hi)))

private theorem erased_univ_eq_Iio_union_Ioi {n : ℕ} (i : Fin n) :
    Finset.univ.erase i = Finset.Iio i ∪ Finset.Ioi i := by
  ext k
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
    Finset.mem_Iio, Finset.mem_Ioi]
  exact ne_iff_lt_or_gt

private theorem Iio_disjoint_Ioi {n : ℕ} (i : Fin n) :
    Disjoint (Finset.Iio i) (Finset.Ioi i) := by
  apply Finset.disjoint_left.mpr
  intro k hk hk'
  exact (not_lt_of_gt (Finset.mem_Iio.mp hk)) (Finset.mem_Ioi.mp hk')

theorem secularDenominator_alternating_pos {n : ℕ} (x : Fin n → ℝ)
    (hx : StrictMono x) (i : Fin n) :
    0 < (-1:ℝ)^(n-1-i.val)*secularDenominator x i := by
  have h := alternating_product_pos (Finset.Iio i) (Finset.Ioi i) (Iio_disjoint_Ioi i)
    (fun k => x i-x k)
    (fun k hk => sub_pos.mpr (hx (Finset.mem_Iio.mp hk)))
    (fun k hk => sub_neg.mpr (hx (Finset.mem_Ioi.mp hk)))
  rw [Fin.card_Ioi, ←erased_univ_eq_Iio_union_Ioi] at h
  exact h

theorem nodes_product_alternating_pos {m : ℕ} (u : Fin m → ℝ) (k : Fin m) (t : ℝ)
    (hl : ∀ j : Fin m, j ≤ k → u j<t) (hr : ∀ j : Fin m, k<j → t<u j) :
    0 < (-1:ℝ)^(m-1-k.val)*∏ j : Fin m, (t-u j) := by
  have hd : Disjoint (Finset.Iic k) (Finset.Ioi k) := by
    apply Finset.disjoint_left.mpr
    intro j hj hj'
    exact (not_lt_of_ge (Finset.mem_Iic.mp hj)) (Finset.mem_Ioi.mp hj')
  have hu : Finset.Iic k ∪ Finset.Ioi k = Finset.univ := by
    ext j
    simp only [Finset.mem_union, Finset.mem_Iic, Finset.mem_Ioi, Finset.mem_univ,
      iff_true]
    exact le_or_gt j k
  have h := alternating_product_pos (Finset.Iic k) (Finset.Ioi k) hd (fun j => t-u j)
    (fun j hj => sub_pos.mpr (hl j (Finset.mem_Iic.mp hj)))
    (fun j hj => sub_neg.mpr (hr j (Finset.mem_Ioi.mp hj)))
  rw [Fin.card_Ioi, hu] at h
  exact h

theorem secularForward_residue_pos {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x)
    (lam : Fin (n+1) → ℝ) (hinter : strictSecularInterlacing x lam) (i : Fin n) :
    0 < (secularForward x hx.injective lam).2 i := by
  have hlam := strictMono_of_strictSecularInterlacing x lam hinter
  have hnum := nodes_product_alternating_pos lam i.castSucc (x i)
    (fun j hj => lt_of_le_of_lt (hlam.monotone hj) (hinter i).1)
    (fun j hj => lt_of_lt_of_le (hinter i).2 (hlam.monotone (by
      change i.val+1 ≤ j.val
      have : i.val<j.val := hj
      omega)))
  have hden := secularDenominator_alternating_pos x hx i
  have he : (n+1)-1-i.castSucc.val = (n-1-i.val)+1 := by
    simp only [Fin.val_castSucc]
    have := i.isLt
    omega
  rw [he, pow_succ] at hnum
  change 0 < -(∏ j, (x i-lam j))/secularDenominator x i
  have hz := secularDenominator_ne_zero x hx.injective i
  have hp : (-1:ℝ)^(n-1-i.val) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hratio : -(∏ j, (x i-lam j))/secularDenominator x i =
      (((-1:ℝ)^(n-1-i.val))*(-(∏ j, (x i-lam j)))) /
        (((-1:ℝ)^(n-1-i.val))*secularDenominator x i) := by
    field_simp
  rw [hratio]
  apply div_pos _ hden
  nlinarith only [hnum]

theorem secularPolynomial_forward_eq_nodes_product {n : ℕ} (x : Fin n → ℝ)
    (hx : Function.Injective x) (lam : Fin (n+1) → ℝ) :
    secularPolynomial x (secularForward x hx lam).1 (secularForward x hx lam).2 =
      ∏ j : Fin (n+1), (X-C (lam j)) := by
  let Q := secularPolynomial x (secularForward x hx lam).1 (secularForward x hx lam).2
  let P : ℝ[X] := ∏ j : Fin (n+1), (X-C (lam j))
  have hQ : IsMonicOfDegree Q (n+1) := secularPolynomial_isMonicOfDegree _ _ _
  have hP : IsMonicOfDegree P (n+1) := by
    constructor
    · dsimp only [P]
      rw [natDegree_prod_of_monic _ _ (fun j hj => monic_X_sub_C (lam j))]
      simp
    · exact monic_prod_of_monic _ _ (fun j hj => monic_X_sub_C (lam j))
  have hcP : P.coeff n = -∑ j, lam j := by
    have hh := prod_X_sub_C_nextCoeff (s := Finset.univ) lam
    rw [nextCoeff, hP.natDegree_eq, ite_eq_right (by omega : ¬n+1=0), Nat.add_sub_cancel] at hh
    exact hh
  have hcQ : Q.coeff n = -∑ j, lam j := by
    rw [coeff_secularPolynomial_degree_pred]
    simp only [secularForward]
    ring
  have hd : (Q-P).natDegree < n+1 := hQ.natDegree_sub_lt (by omega) hP
  have hc : (Q-P).coeff n = 0 := by rw [coeff_sub, hcQ, hcP, sub_self]
  have heval (i : Fin n) : (Q-P).eval (x i) = 0 := by
    dsimp only [Q, P]
    rw [eval_sub, secularPolynomial_eval_node]
    simp only [secularForward, eval_prod, eval_sub, eval_X, eval_C]
    change -(-(∏ j, (x i-lam j))/secularDenominator x i)*secularDenominator x i -
      (∏ j, (x i-lam j)) = 0
    field_simp [secularDenominator_ne_zero x hx i]
    ring
  by_cases hh : Q-P=0
  · exact sub_eq_zero.mp hh
  have hdn : (Q-P).natDegree < n := by
    by_contra hge
    have heq : (Q-P).natDegree = n := by omega
    have hl := leadingCoeff_ne_zero.mpr hh
    rw [←coeff_natDegree, heq, hc] at hl
    exact hl rfl
  have hz := eq_zero_of_natDegree_lt_card_of_eval_eq_zero (Q-P) hx heval
    (by simpa only [Fintype.card_fin] using hdn)
  exact (hh hz).elim

theorem secularForward_injOn_interlacing {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x) :
    Set.InjOn (secularForward x hx.injective) {lam | strictSecularInterlacing x lam} := by
  intro lam hlam mu hmu heq
  have hp : (∏ j : Fin (n+1), (X-C (lam j))) =
      (∏ j : Fin (n+1), (X-C (mu j)) : ℝ[X]) := by
    rw [←secularPolynomial_forward_eq_nodes_product x hx.injective lam,
      ←secularPolynomial_forward_eq_nodes_product x hx.injective mu, heq]
  apply (strictMono_of_strictSecularInterlacing x lam hlam).eq_of_range_eq
    (strictMono_of_strictSecularInterlacing x mu hmu)
  have hroot (v : Fin (n+1) → ℝ) (t : ℝ) :
      t ∈ Set.range v ↔ (∏ j : Fin (n+1), (X-C (v j)) : ℝ[X]).eval t = 0 := by
    simp only [eval_prod, eval_sub, eval_X, eval_C, Finset.prod_eq_zero_iff,
      Finset.mem_univ, true_and, sub_eq_zero, Set.mem_range]
    exact exists_congr (fun j => eq_comm)
  ext t
  rw [hroot, hroot, hp]


theorem secularForward_mapsTo_positive {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x) :
    Set.MapsTo (secularForward x hx.injective) {lam | strictSecularInterlacing x lam}
      {y : ℝ×(Fin n → ℝ) | ∀ i, 0<y.2 i} := by
  intro lam hlam i
  exact secularForward_residue_pos x hx lam hlam i

theorem secularPolynomial_eval_node_alternating_pos {n : ℕ} (x : Fin n → ℝ)
    (hx : StrictMono x) (a : ℝ) (r : Fin n → ℝ) (hr : ∀ i, 0<r i) (i : Fin n) :
    0 < (-1:ℝ)^(n-i.val)*(secularPolynomial x a r).eval (x i) := by
  rw [secularPolynomial_eval_node]
  have he : n-i.val=(n-1-i.val)+1 := by have := i.isLt; omega
  rw [he, pow_succ]
  have hd := mul_pos (hr i) (secularDenominator_alternating_pos x hx i)
  change 0 < (-1)^(n-1-i.val)*(-1)*(-r i*secularDenominator x i)
  nlinarith only [hd]

private theorem exists_root_Ioo_of_eval_mul_neg (q : ℝ[X]) (a b : ℝ) (hab : a<b)
    (hprod : q.eval a*q.eval b<0) : ∃ t ∈ Ioo a b, q.eval t=0 := by
  by_cases ha : q.eval a<0
  · have hb : 0<q.eval b := by
      by_contra hb
      have hm := mul_nonneg_of_nonpos_of_nonpos ha.le (not_lt.mp hb)
      exact (not_lt_of_ge hm) hprod
    exact intermediate_value_Ioo hab.le q.continuous.continuousOn ⟨ha,hb⟩
  · have hane : q.eval a ≠ 0 := by
      intro he
      rw [he,zero_mul] at hprod
      exact (lt_irrefl 0) hprod
    have ha' : 0<q.eval a := lt_of_le_of_ne (not_lt.mp ha) hane.symm
    have hb : q.eval b<0 := by
      by_contra hb
      have hm := mul_nonneg ha'.le (not_lt.mp hb)
      exact (not_lt_of_ge hm) hprod
    exact intermediate_value_Ioo' hab.le q.continuous.continuousOn ⟨hb,ha'⟩

theorem exists_secularPolynomial_root_between {m : ℕ} (x : Fin (m+1) → ℝ)
    (hx : StrictMono x) (a : ℝ) (r : Fin (m+1) → ℝ) (hr : ∀ i, 0<r i) (i : Fin m) :
    ∃ t ∈ Ioo (x i.castSucc) (x i.succ), (secularPolynomial x a r).eval t=0 := by
  apply exists_root_Ioo_of_eval_mul_neg _ _ _ (hx (by
    change i.val < i.val + 1
    omega))
  have hleft := secularPolynomial_eval_node_alternating_pos x hx a r hr i.castSucc
  have hright := secularPolynomial_eval_node_alternating_pos x hx a r hr i.succ
  have he : (m+1)-i.castSucc.val=((m+1)-i.succ.val)+1 := by
    simp only [Fin.val_castSucc, Fin.val_succ]
    have := i.isLt
    omega
  rw [he,pow_succ] at hleft
  rcases neg_one_pow_eq_or ℝ ((m+1)-i.succ.val) with hs|hs
  · rw [hs] at hleft hright
    norm_num at hleft hright
    exact mul_neg_of_neg_of_pos hleft hright
  · rw [hs] at hleft hright
    norm_num at hleft hright
    exact mul_neg_of_pos_of_neg hleft hright

private theorem monic_eval_eventually_pos (q : ℝ[X]) (hq : q.Monic) (hd : 0<q.natDegree) :
    ∀ b : ℝ, ∃ t : ℝ, b<t ∧ 0<q.eval t := by
  have ht := q.tendsto_atTop_of_leadingCoeff_nonneg
    (natDegree_pos_iff_degree_pos.mp hd) (by rw [hq.leadingCoeff]; norm_num)
  intro b
  have hp : ∀ᶠ t : ℝ in atTop, b<t ∧ 0<q.eval t :=
    (eventually_gt_atTop b).and (ht.eventually_gt_atTop 0)
  exact hp.exists

theorem exists_secularPolynomial_root_right {m : ℕ} (x : Fin (m+1) → ℝ)
    (hx : StrictMono x) (a : ℝ) (r : Fin (m+1) → ℝ) (hr : ∀ i, 0<r i) :
    ∃ t, x (Fin.last m)<t ∧ (secularPolynomial x a r).eval t=0 := by
  let q := secularPolynomial x a r
  have hq : IsMonicOfDegree q ((m+1)+1) := secularPolynomial_isMonicOfDegree x a r
  obtain ⟨b,hxb,hb⟩ := monic_eval_eventually_pos q hq.monic (by rw [hq.natDegree_eq]; omega)
    (x (Fin.last m))
  have hxsign := secularPolynomial_eval_node_alternating_pos x hx a r hr (Fin.last m)
  simp only [Fin.val_last, Nat.add_sub_cancel_left, pow_one, neg_mul, one_mul] at hxsign
  have hxneg : q.eval (x (Fin.last m))<0 := by dsimp only [q]; linarith
  obtain ⟨t,ht,hqt⟩ := exists_root_Ioo_of_eval_mul_neg q _ _ hxb
    (mul_neg_of_neg_of_pos hxneg hb)
  exact ⟨t,ht.1,hqt⟩

theorem exists_secularPolynomial_root_left {m : ℕ} (x : Fin (m+1) → ℝ)
    (hx : StrictMono x) (a : ℝ) (r : Fin (m+1) → ℝ) (hr : ∀ i, 0<r i) :
    ∃ t, t<x 0 ∧ (secularPolynomial x a r).eval t=0 := by
  let q := secularPolynomial x a r
  let u : ℝ := (-1)^((m+1)+1)
  let p : ℝ[X] := C u*q.comp (-X)
  have hq : IsMonicOfDegree q ((m+1)+1) := secularPolynomial_isMonicOfDegree x a r
  have hu : u≠0 := pow_ne_zero _ (by norm_num)
  have hpdeg : p.natDegree=(m+1)+1 := by
    dsimp only [p]
    rw [natDegree_C_mul hu, natDegree_comp]
    simp [natDegree_neg, hq.natDegree_eq]
  have hpmonic : p.Monic := by
    rw [Monic]
    dsimp only [p]
    rw [leadingCoeff_mul, leadingCoeff_C, comp_neg_X_leadingCoeff_eq,
      hq.natDegree_eq, hq.monic.leadingCoeff, mul_one]
    dsimp only [u]
    rw [←pow_add, ←two_mul, pow_mul]
    norm_num
  obtain ⟨b,hxb,hb⟩ := monic_eval_eventually_pos p hpmonic (by rw [hpdeg]; omega) (-x 0)
  have hxsign := secularPolynomial_eval_node_alternating_pos x hx a r hr 0
  simp only [Fin.val_zero, Nat.sub_zero] at hxsign
  have hb' : 0<u*q.eval (-b) := by
    simpa only [p, eval_mul, eval_C, eval_comp, eval_neg, eval_X] using hb
  have hprod : q.eval (-b)*q.eval (x 0)<0 := by
    change 0<(-1:ℝ)^(m+1)*(q.eval (x 0)) at hxsign
    dsimp only [u] at hb'
    rw [pow_succ] at hb'
    rcases neg_one_pow_eq_or ℝ (m+1) with hs|hs
    · rw [hs] at hxsign hb'
      norm_num at hxsign hb'
      exact mul_neg_of_neg_of_pos hb' hxsign
    · rw [hs] at hxsign hb'
      norm_num at hxsign hb'
      exact mul_neg_of_pos_of_neg hb' hxsign
  obtain ⟨t,ht,hqt⟩ := exists_root_Ioo_of_eval_mul_neg q (-b) (x 0) (by linarith) hprod
  exact ⟨t,ht.2,hqt⟩


theorem secularPolynomial_eq_nodes_product_of_roots {n : ℕ} (x : Fin n → ℝ)
    (a : ℝ) (r : Fin n → ℝ) (lam : Fin (n+1) → ℝ) (hlam : Function.Injective lam)
    (hroots : ∀ j, (secularPolynomial x a r).eval (lam j)=0) :
    secularPolynomial x a r = ∏ j : Fin (n+1), (X-C (lam j)) := by
  let q := secularPolynomial x a r
  let p : ℝ[X] := ∏ j : Fin (n+1), (X-C (lam j))
  have hq : IsMonicOfDegree q (n+1) := secularPolynomial_isMonicOfDegree _ _ _
  have hp : IsMonicOfDegree p (n+1) := by
    constructor
    · rw [natDegree_prod_of_monic _ _ (fun j hj => monic_X_sub_C (lam j))]
      simp
    · exact monic_prod_of_monic _ _ (fun j hj => monic_X_sub_C (lam j))
  have hd := hq.natDegree_sub_lt (by omega : n+1 ≠ 0) hp
  apply sub_eq_zero.mp
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero (q-p) hlam
  · intro j
    rw [eval_sub,hroots]
    have he : p.eval (lam j)=0 := by
      simp only [p, eval_prod, eval_sub, eval_X, eval_C]
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp
    rw [he,sub_self]
  · simpa only [Fintype.card_fin] using hd

theorem secularForward_of_polynomial_factorization {n : ℕ} (x : Fin n → ℝ)
    (hx : Function.Injective x) (a : ℝ) (r : Fin n → ℝ) (lam : Fin (n+1) → ℝ)
    (hpoly : secularPolynomial x a r = ∏ j : Fin (n+1), (X-C (lam j))) :
    secularForward x hx lam = (a,r) := by
  have hpdeg : (∏ j : Fin (n+1), (X-C (lam j)) : ℝ[X]).natDegree = n+1 := by
    rw [natDegree_prod_of_monic _ _ (fun j hj => monic_X_sub_C (lam j))]
    simp
  have hcP : (∏ j : Fin (n+1), (X-C (lam j)) : ℝ[X]).coeff n = -∑ j,lam j := by
    have hn := prod_X_sub_C_nextCoeff (s := Finset.univ) lam
    rw [nextCoeff, hpdeg, ite_eq_right (by omega : ¬n+1=0), Nat.add_sub_cancel] at hn
    exact hn
  apply Prod.ext
  · have hc := congrArg (fun p : ℝ[X] => p.coeff n) hpoly
    rw [coeff_secularPolynomial_degree_pred, hcP] at hc
    change (∑ j,lam j)-(∑ i,x i)=a
    linarith
  · funext i
    have he := congrArg (fun p : ℝ[X] => p.eval (x i)) hpoly
    rw [secularPolynomial_eval_node] at he
    simp only [eval_prod,eval_sub,eval_X,eval_C] at he
    change -(∏ j,(x i-lam j))/secularDenominator x i = r i
    apply (div_eq_iff (secularDenominator_ne_zero x hx i)).mpr
    change -(∏ j,(x i-lam j)) = r i*secularDenominator x i
    change -r i*secularDenominator x i = (∏ j,(x i-lam j)) at he
    nlinarith only [he]

@[expose] def secularRootRegion {n : ℕ} (x : Fin n → ℝ) (j : Fin (n+1)) (t : ℝ) : Prop :=
  (∀ i : Fin n, i.castSucc < j → x i<t) ∧ (∀ i : Fin n, j ≤ i.castSucc → t<x i)

theorem exists_secularPolynomial_root_region {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x)
    (a : ℝ) (r : Fin n → ℝ) (hr : ∀ i, 0<r i) (j : Fin (n+1)) :
    ∃ t, secularRootRegion x j t ∧ (secularPolynomial x a r).eval t=0 := by
  cases n with
  | zero =>
    refine ⟨a,?_,?_⟩
    · constructor <;> intro i <;> exact Fin.elim0 i
    · simp [secularPolynomial]
  | succ m =>
    by_cases hj0 : j=0
    · subst j
      obtain ⟨t,ht,hqt⟩ := exists_secularPolynomial_root_left x hx a r hr
      refine ⟨t,⟨?_,?_⟩,hqt⟩
      · intro i hi
        exact (not_lt_of_ge (Fin.zero_le _)) hi |>.elim
      · intro i hi
        exact lt_of_lt_of_le ht (hx.monotone (Fin.zero_le i))
    by_cases hjlast : j=Fin.last (m+1)
    · subst j
      obtain ⟨t,ht,hqt⟩ := exists_secularPolynomial_root_right x hx a r hr
      refine ⟨t,⟨?_,?_⟩,hqt⟩
      · intro i hi
        exact lt_of_le_of_lt (hx.monotone (Fin.le_last i)) ht
      · intro i hi
        have hval : m+1 ≤ i.val := hi
        have := i.isLt
        omega
    have hjpos : 0<j.val := by
      by_contra h
      apply hj0
      apply Fin.ext
      simp only [Fin.val_zero]
      omega
    have hjlt : j.val<m+1 := by
      by_contra h
      apply hjlast
      apply Fin.ext
      simp only [Fin.val_last]
      have := j.isLt
      omega
    let i : Fin m := ⟨j.val-1,by omega⟩
    obtain ⟨t,ht,hqt⟩ := exists_secularPolynomial_root_between x hx a r hr i
    refine ⟨t,⟨?_,?_⟩,hqt⟩
    · intro k hk
      apply lt_of_le_of_lt _ ht.1
      apply hx.monotone
      change k.val ≤ i.val
      dsimp only [i]
      have hval : k.val < j.val := hk
      omega
    · intro k hk
      apply lt_of_lt_of_le ht.2
      apply hx.monotone
      change i.val + 1 ≤ k.val
      dsimp only [i]
      have hval : j.val ≤ k.val := hk
      omega

theorem exists_interlacing_secular_preimage {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x)
    (a : ℝ) (r : Fin n → ℝ) (hr : ∀ i, 0<r i) :
    ∃ lam : Fin (n+1) → ℝ, strictSecularInterlacing x lam ∧ secularForward x hx.injective lam=(a,r) := by
  choose lam hregion hroot using exists_secularPolynomial_root_region x hx a r hr
  have hinter : strictSecularInterlacing x lam := by
    intro i
    constructor
    · exact (hregion i.castSucc).2 i le_rfl
    · exact (hregion i.succ).1 i (by change i.val < i.val + 1; omega)
  refine ⟨lam,hinter,?_⟩
  apply secularForward_of_polynomial_factorization
  exact secularPolynomial_eq_nodes_product_of_roots x a r lam
    (strictMono_of_strictSecularInterlacing x lam hinter).injective hroot

theorem secularForward_surjOn_positive {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x) :
    Set.SurjOn (secularForward x hx.injective) {lam | strictSecularInterlacing x lam}
      {y : ℝ×(Fin n → ℝ) | ∀ i, 0<y.2 i} := by
  intro y hy
  exact exists_interlacing_secular_preimage x hx y.1 y.2 hy

theorem secularForward_image_interlacing {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x) :
    secularForward x hx.injective '' {lam | strictSecularInterlacing x lam} =
      {y : ℝ×(Fin n → ℝ) | ∀ i, 0<y.2 i} := by
  apply Set.Subset.antisymm
  · rintro y ⟨lam,hlam,rfl⟩
    exact secularForward_mapsTo_positive x hx hlam
  · intro y hy
    exact secularForward_surjOn_positive x hx hy

theorem secularForward_bijOn_interlacing {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x) :
    Set.BijOn (secularForward x hx.injective) {lam | strictSecularInterlacing x lam}
      {y : ℝ×(Fin n → ℝ) | ∀ i, 0<y.2 i} :=
  ⟨secularForward_mapsTo_positive x hx, secularForward_injOn_interlacing x hx,
    secularForward_surjOn_positive x hx⟩

end CauchyMoments
end
