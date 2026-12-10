import ISDE.Approximation.FiniteSplineDensities
import ISDE.Intertwiners.AdjacentDensity
import Mathlib.Order.Preorder.Finite

/-! The adjacent base of the consecutive-window density (56), by Olshanski,
arXiv:1302.7116v1, Theorem 3.3, Step 1. -/

open Filter Finset MeasureTheory
open scoped BigOperators ENNReal Matrix

namespace ISDE.Approximation

open OrbitalBeta OrbitalBeta.Draft OrbitalBeta.Foundations

private theorem finiteKnots_lt {m : ℕ} {b : Fin m → ℝ} (hb : StrictAnti b)
    {i j : ℕ} (hij : i < j) (hj : j < m) :
    finiteKnots b j < finiteKnots b i := by
  have hi := hij.trans hj
  unfold finiteKnots
  rw [dite_eq_left hj, dite_eq_left hi]
  exact hb (show (⟨i, hi⟩ : Fin m) < ⟨j, hj⟩ from hij)

private theorem prod_Iio_fin_eq_prod_range {m : ℕ} (j : Fin m) (f : ℕ → ℝ) :
    (∏ i ∈ Finset.Iio j, f i.val) = ∏ i ∈ Finset.range j.val, f i := by
  have h : (Finset.Iio j).map (Fin.valEmbedding : Fin m ↪ ℕ) = range j.val := by
    ext i
    simp only [Finset.mem_map, mem_Iio, mem_range, Fin.valEmbedding_apply]
    constructor
    · rintro ⟨l, hl, rfl⟩
      exact hl
    · intro hi
      exact ⟨⟨i, hi.trans j.isLt⟩, hi, rfl⟩
  rw [← h, Finset.prod_map]
  rfl

/-- Group the descending Vandermonde by the right endpoint of each pair,
using the ambient natural-number knot indices. -/
theorem descendingVandermonde_eq_prod_ranges {m : ℕ} (b : Fin m → ℝ) :
    descendingVandermonde b =
      ∏ j ∈ range m, ∏ i ∈ range j, (finiteKnots b i - finiteKnots b j) := by
  have hgt (i : Fin m) : Ioi i = univ.filter (fun j => i < j) := by ext j; simp
  have hlt (j : Fin m) : Iio j = univ.filter (fun i => i < j) := by ext i; simp
  rw [descendingVandermonde_eq_product]
  simp_rw [hgt, Finset.prod_filter]
  rw [Finset.prod_comm, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← Finset.prod_filter, ← hlt]
  have hb (i : Fin m) : finiteKnots b i.val = b i := by simp [finiteKnots, i.isLt]
  simp_rw [← hb]
  exact prod_Iio_fin_eq_prod_range j (fun i => finiteKnots b i - finiteKnots b j)

private theorem splineWindow_two (x : ℕ → ℝ) (i : ℕ) (t : ℝ)
    (hi : x (i+1) < x i) :
    splineWindow x 1 i 0 t =
      if x (i+1) ≤ t ∧ t < x i then (x i - x (i+1))⁻¹ else 0 := by
  have hIco : Finset.Ico i (i+1+0+1) = {i, i+1} := by
    ext a
    simp only [Finset.mem_Ico, Nat.add_zero, mem_insert, mem_singleton]
    omega
  have hne : i ≠ i+1 := by omega
  have he₁ : ({i, i+1} : Finset ℕ).erase i = {i+1} :=
    Finset.erase_insert (notMem_singleton.mpr hne)
  have he₂ : ({i, i+1} : Finset ℕ).erase (i+1) = {i} := by
    ext j
    simp only [mem_erase, mem_insert, mem_singleton]
    omega
  unfold splineWindow explicitSpline
  rw [hIco]
  simp only [card_insert_of_notMem (notMem_singleton.mpr hne), card_singleton, Nat.reduceAdd,
    Nat.reduceSub, Nat.cast_one, one_mul, Finset.sum_insert (notMem_singleton.mpr hne),
    Finset.sum_singleton, splineDenominator, he₁, he₂, Finset.prod_singleton]
  by_cases hlow : t < x (i+1)
  · have hhigh := hlow.trans hi
    have hnot : ¬ x (i+1) ≤ t := not_le.mpr hlow
    simp only [truncatedPower, ite_eq_left hlow, ite_eq_left hhigh, pow_zero, hnot, false_and, ite_false]
    rw [show x (i+1) - x i = -(x i - x (i+1)) by ring, div_neg, add_neg_cancel]
  · by_cases hhigh : t < x i
    · simp [truncatedPower, hlow, hhigh, le_of_not_gt hlow, one_div]
    · simp [truncatedPower, hlow, hhigh]

private theorem det_adjacentSpline {K : ℕ} (b : Fin (1+K) → ℝ) (hb : StrictAnti b)
    (y : Fin K → ℝ) (hy : Antitone y) :
    (Matrix.of (fun (i j : Fin K) => splineWindow (finiteKnots b) 1 i.val 0 (y j))).det =
      if ∀ i : Fin K, finiteKnots b (i.val+1) ≤ y i ∧ y i < finiteKnots b i.val then
        (∏ i : Fin K, (finiteKnots b i.val - finiteKnots b (i.val+1))⁻¹)
      else 0 := by
  let x := finiteKnots b
  let A : Matrix (Fin K) (Fin K) ℝ := Matrix.of (fun i j => splineWindow x 1 i.val 0 (y j))
  have hentry (i j : Fin K) :
      A i j = if x (i.val+1) ≤ y j ∧ y j < x i.val then
        (x i.val - x (i.val+1))⁻¹ else 0 :=
    splineWindow_two x i.val (y j) (finiteKnots_lt hb (Nat.lt_succ_self _) (by have := i.isLt; omega))
  have hstrictPerm (σ : Equiv.Perm (Fin K))
      (h : ∀ i : Fin K, x ((σ i).val+1) ≤ y i ∧ y i < x (σ i).val) :
      StrictMono σ := by
    intro i j hij
    by_contra! hji
    have hs : σ j < σ i := lt_of_le_of_ne hji (fun eq => hij.ne (σ.injective eq.symm))
    have hindex : (σ j).val+1 ≤ (σ i).val := Nat.succ_le_of_lt hs
    have hx : x (σ i).val ≤ x ((σ j).val+1) := by
      rcases hindex.eq_or_lt with he | hlt
      · exact le_of_eq (congrArg x he.symm)
      · exact (finiteKnots_lt hb hlt (by have := (σ i).isLt; omega)).le
    exact (not_lt_of_ge (hy hij.le)) (((h i).2.trans_le hx).trans_le (h j).1)
  change A.det = _
  rw [Matrix.det_apply', Finset.sum_eq_single (1 : Equiv.Perm (Fin K))]
  · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, Equiv.Perm.one_apply,
      one_mul]
    by_cases hall : ∀ i : Fin K, x (i.val+1) ≤ y i ∧ y i < x i.val
    · rw [ite_eq_left hall]
      exact Finset.prod_congr rfl fun i _ => by rw [hentry, ite_eq_left (hall i)]
    · rw [ite_eq_right hall]
      obtain ⟨i, hi⟩ := not_forall.mp hall
      exact Finset.prod_eq_zero (mem_univ i) (by rw [hentry, ite_eq_right hi])
  · intro σ _ hσ
    have hnot : ¬ ∀ i : Fin K, x ((σ i).val+1) ≤ y i ∧ y i < x (σ i).val := by
      intro hk
      apply hσ
      exact Equiv.Perm.ext fun i => congrFun (hstrictPerm σ hk).eq_id i
    obtain ⟨i, hi⟩ := not_forall.mp hnot
    rw [Finset.prod_eq_zero (mem_univ i) (by rw [hentry, ite_eq_right hi]), mul_zero]
  · simp

private theorem descendingVandermonde_adjacent_factors {K : ℕ} (b : Fin (1+K) → ℝ) :
    descendingVandermonde b =
      (∏ i : Fin K, ∏ l ∈ range i.val,
        (finiteKnots b l - finiteKnots b (i.val+1))) *
      (∏ i : Fin K, (finiteKnots b i.val - finiteKnots b (i.val+1))) := by
  rw [descendingVandermonde_eq_prod_ranges, congrArg range (Nat.add_comm 1 K),
    Finset.prod_range_succ']
  simp only [range_zero, Finset.prod_empty, mul_one]
  simp_rw [Finset.prod_range_succ]
  rw [Finset.prod_mul_distrib, ← Fin.prod_univ_eq_prod_range, ← Fin.prod_univ_eq_prod_range]

private theorem orderedWindowSplineWeight_adjacent {K : ℕ} (b : Fin (1+K) → ℝ)
    (hb : StrictAnti b) (y : Fin K → ℝ) (hy : Antitone y) :
    orderedWindowSplineWeight (n := 1) b y =
      if ∀ i : Fin K, finiteKnots b (i.val+1) ≤ y i ∧ y i < finiteKnots b i.val then
        (K.factorial : ℝ) * descendingVandermonde y / descendingVandermonde b
      else 0 := by
  rw [orderedWindowSplineWeight, det_adjacentSpline b hb y hy]
  split_ifs
  · have hchoose (i : Fin K) : (1+i.val).choose i.val = i.val+1 := by
      rw [Nat.add_comm 1, Nat.choose_succ_self_right]
    simp_rw [hchoose, Nat.add_comm 1]
    rw [Finset.prod_div_distrib, Finset.prod_inv_distrib, descendingVandermonde_adjacent_factors]
    have hfac : (∏ i : Fin K, ((i.val+1 : ℕ) : ℝ)) = (K.factorial : ℝ) := by
      rw [Fin.prod_univ_eq_prod_range (fun i => ((i+1 : ℕ) : ℝ)),
        Nat.factorial_eq_prod_range_add_one, Nat.cast_prod]
    rw [hfac]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · simp

private theorem finiteDACorner_rank_congr {k N M : ℕ} (h : N = M) (hk : k ≤ N)
    (b : Row (N+1)) :
    finiteDACorner k N hk b =
      finiteDACorner k M (h ▸ hk) (cast (congrArg (fun a => Row (a+1)) h) b) := by
  subst M
  rfl

private theorem row_val_cast {N M : ℕ} (h : N = M) (b : Row N) (i : Fin M) :
    (cast (congrArg Row h) b).val i = finiteKnots b.val i.val := by
  subst M
  simp [finiteKnots, i.isLt]

private theorem row_vandermonde_cast {N M : ℕ} (h : N = M) (b : Row N) :
    descendingVandermonde (cast (congrArg Row h) b).val = descendingVandermonde b.val := by
  subst M
  rfl

private theorem row_strictAnti_cast {N M : ℕ} (h : N = M) (b : Row N)
    (hb : StrictAnti b.val) :
    StrictAnti (cast (congrArg Row h) b).val := by
  subst M
  exact hb

private theorem descendingVandermonde_nonneg_of_antitone {K : ℕ} {y : Fin K → ℝ}
    (hy : Antitone y) : 0 ≤ descendingVandermonde y := by
  rw [descendingVandermonde_eq_product]
  exact Finset.prod_nonneg fun i _ =>
    Finset.prod_nonneg fun j hj => sub_nonneg.mpr (hy (mem_Ioi.mp hj).le)

private theorem descendingVandermonde_pos_of_strictAnti {K : ℕ} {b : Fin K → ℝ}
    (hb : StrictAnti b) : 0 < descendingVandermonde b := by
  rw [descendingVandermonde_eq_product]
  exact Finset.prod_pos fun i _ =>
    Finset.prod_pos fun j hj => sub_pos.mpr (hb (mem_Ioi.mp hj))

private theorem ae_avoids_upperKnots {N K : ℕ} (b : Fin N → ℝ) :
    ∀ᵐ y : Fin K → ℝ ∂volume, ∀ (j : Fin K) (i : Fin N), y j ≠ b i := by
  apply Filter.eventually_all.mpr
  intro j
  apply Filter.eventually_all.mpr
  intro i
  rw [ae_iff, volume_pi]
  simpa only [Set.preimage, Set.mem_singleton_iff, Function.eval, not_not] using
    Measure.pi_eval_preimage_null (fun _ : Fin K => (volume : Measure ℝ))
      (i := j) (measure_singleton (b i))

/-- Equation (56) when the two ranks are adjacent, with the nonnegativity
of the real density on the descending chamber. -/
theorem finiteOrderedWindowSplineIdentity_adjacent
    (k : ℕ) (b : Row (1+(k+1))) (hb : StrictAnti b.val) :
    ((ISDE.finiteDACorner k (1+k) (Nat.le_add_left k 1) b).map (fun y => y.val) =
      (volume.restrict (descendingChamber (k+1))).withDensity
        (fun y => ENNReal.ofReal (orderedWindowSplineWeight (n := 1) b.val y))) ∧
    (∀ᵐ y ∂volume.restrict (descendingChamber (k+1)),
      0 ≤ orderedWindowSplineWeight (n := 1) b.val y) := by
  have hNM : 1+k = k+1 := Nat.add_comm 1 k
  have hdim : 1+(k+1) = k+2 := congrArg (·+1) hNM
  let a : Row (k+2) := cast (congrArg Row hdim) b
  have ha : StrictAnti a.val := row_strictAnti_cast hdim b hb
  let C := descendingChamber (k+1)
  let S := decreasingInterlacingRegion a
  have hC : MeasurableSet C := by
    change MeasurableSet {y : Fin (k+1) → ℝ | Antitone y}
    unfold Antitone
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i)
  have hS : MeasurableSet S := measurableSet_decreasingInterlacingRegion a
  have hSC : S ⊆ C := by
    intro y hy
    change Antitone y
    intro i j hij
    rcases hij.eq_or_lt with rfl | hij
    · exact le_rfl
    · change ∀ i, a.val i.succ ≤ y i ∧ y i ≤ a.val i.castSucc at hy
      exact ((hy j).2.trans (ha.antitone (Nat.succ_le_of_lt hij))).trans (hy i).1
  let q (y : Fin (k+1) → ℝ) :=
    ((k+1).factorial : ℝ) * descendingVandermonde y / descendingVandermonde a.val
  have q_nonneg (y : Fin (k+1) → ℝ) (hy : y ∈ C) : 0 ≤ q y :=
    div_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (descendingVandermonde_nonneg_of_antitone hy))
      (descendingVandermonde_pos_of_strictAnti ha).le
  have ha_coord (i : Fin (k+2)) : a.val i = finiteKnots b.val i.val :=
    row_val_cast hdim b i
  have hweight :
      (fun y => orderedWindowSplineWeight (n := 1) b.val y) =ᵐ[volume.restrict C]
        S.indicator q := by
    filter_upwards [ae_restrict_mem hC,
      ae_restrict_of_ae (ae_avoids_upperKnots (K := k+1) a.val)] with y hy hknots
    have hmem :
        (∀ i : Fin (k+1), finiteKnots b.val (i.val+1) ≤ y i ∧
          y i < finiteKnots b.val i.val) ↔ y ∈ S := by
      change _ ↔ ∀ i : Fin (k+1), a.val i.succ ≤ y i ∧ y i ≤ a.val i.castSucc
      simp_rw [ha_coord]
      constructor
      · intro h i
        exact ⟨(h i).1, (h i).2.le⟩
      · intro h i
        have hn : y i ≠ finiteKnots b.val i.val := by
          simpa only [ha_coord, Fin.val_castSucc] using hknots i i.castSucc
        exact ⟨(h i).1, lt_of_le_of_ne (h i).2 hn⟩
    rw [orderedWindowSplineWeight_adjacent b.val hb y hy]
    by_cases hs : y ∈ S
    · rw [ite_eq_left (hmem.mpr hs), Set.indicator_of_mem hs]
      simp only [q, row_vandermonde_cast hdim b, a]
    · rw [ite_eq_right (fun h => hs (hmem.mp h)), Set.indicator_of_notMem hs]
  constructor
  · have hkernel : finiteDACorner k (k+1) (Nat.le_succ k) = dixonAnderson (.finite thetaOne) k := by
      rw [finiteDACorner, finiteOrbitalRowKernel_succ_top _ k k le_rfl,
        finiteOrbitalRowKernel_refl, ProbabilityTheory.Kernel.id_comp]
    have htransport : finiteDACorner k (1+k) (Nat.le_add_left k 1) b =
        dixonAnderson (.finite thetaOne) k a := by
      rw [finiteDACorner_rank_congr hNM, hkernel]
    rw [htransport]
    change (dixonAnderson (.finite thetaOne) k a).map (Subtype.val : Row (k+1) → _) = _
    rw [ISDE.dixonAnderson_thetaOne_adjacent_density k a ha]
    have hclosed : (volume.restrict C).restrict S = (volume : Measure (Fin (k+1) → ℝ)).restrict S := by
      rw [Measure.restrict_restrict hS, Set.inter_eq_left.mpr hSC]
    rw [← hclosed, ← withDensity_indicator hS]
    apply withDensity_congr_ae
    filter_upwards [hweight] with y hy
    rw [hy]
    by_cases hs : y ∈ S <;> simp [hs, q]
  · filter_upwards [hweight, ae_restrict_mem hC] with y he hy
    rw [he]
    by_cases hs : y ∈ S
    · simpa [hs] using q_nonneg y hy
    · simp [hs]

end ISDE.Approximation
