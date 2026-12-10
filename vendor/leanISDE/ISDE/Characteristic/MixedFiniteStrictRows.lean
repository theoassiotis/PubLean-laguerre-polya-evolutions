import ISDE.Characteristic.MixedFiniteScaling
import ISDE.Characteristic.FiniteEmbeddedPaths
import OrbitalBeta.Foundations.DeletionEvaluation

/-! Strict positive coherent finite initial rows. Weighted deletion preserves a
positive simple leading prefix, even when the upper row has ties in its tail. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal ProbabilityTheory Topology

namespace ISDE

open OrbitalBeta OrbitalBeta.Draft OrbitalBeta.Foundations Approximation

private theorem weightedGap_sum_erase_le_one {N : ℕ} (w : Fin N → ℝ)
    (hw : ∀ j, 0 < w j) (hW : ∑ j, w j = 1) (i : Fin N) :
    ∑ j ∈ Finset.univ.erase i, w j ≤ 1 := by
  rw [← hW]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun j _ _ => (hw j).le)

/-- The weighted deletion root in every nonempty upper gap lies in its
interior. This also holds when either endpoint belongs to a repeated block. -/
theorem weightedRoot_strict_gap {N : ℕ} (hex : WeightedRootExistence N)
    (b : Row (N+1)) (w : positiveWeightSimplex (N+1)) (i : Fin N)
    (hi : b.val i.succ < b.val i.castSucc) :
    b.val i.succ < (weightedRoot N hex (b,w)).val i ∧
      (weightedRoot N hex (b,w)).val i < b.val i.castSucc := by
  classical
  let l := b.val i.succ
  let u := b.val i.castSucc
  let d := u - l
  have hd : 0 < d := sub_pos.mpr hi
  have hw (j : Fin (N+1)) : 0 < w.val j := w.property.1 j
  have hW : ∑ j, w.val j = 1 := w.property.2
  have hw₁ (j : Fin (N+1)) : w.val j ≤ 1 := by
    rw [← hW]
    exact Finset.single_le_sum (fun k _ => (hw k).le) (Finset.mem_univ j)
  let y := l + d * w.val i.succ / 4
  let z := u - d * w.val i.castSucc / 4
  have hy₀ : l < y := lt_add_of_pos_right _ (div_pos (mul_pos hd (hw i.succ)) (by norm_num))
  have hz₁ : z < u := sub_lt_self _ (div_pos (mul_pos hd (hw i.castSucc)) (by norm_num))
  have hyD : y ≤ l + d / 4 := by
    have he := div_le_div_of_nonneg_right
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hw₁ i.succ) hd.le : d*w.val i.succ ≤ d)
      (show (0:ℝ) ≤ 4 by norm_num)
    exact add_le_add le_rfl he
  have hzD : u - d / 4 ≤ z := by
    exact sub_le_sub_left (div_le_div_of_nonneg_right
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hw₁ i.castSucc) hd.le) (by norm_num)) _
  have hyz : y ≤ z := by dsimp [d] at hyD hzD; linarith only [hyD,hzD,hi]
  have hdiv (j : Fin (N+1)) : j ≤ i.castSucc ∨ i.succ ≤ j := by
    simp only [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ]
    omega
  let F (x : ℝ) := ∑ j, w.val j / (x - b.val j)
  have hdistY : d / 2 ≤ u - y := by dsimp [d] at hyD ⊢; linarith only [hyD,hi]
  have hdistZ : d / 2 ≤ z - l := by dsimp [d] at hzD ⊢; linarith only [hzD,hi]
  have hmul (j : Fin (N+1)) : w.val j / (d/2) = (2/d)*w.val j := by
    field_simp [hd.ne']
  have hYterm (j : Fin (N+1)) : -(2 / d) * w.val j ≤ w.val j / (y - b.val j) := by
    rcases hdiv j with hj | hj
    · have hD : d/2 ≤ b.val j - y := hdistY.trans (sub_le_sub_right (b.property hj) _)
      have hpos : 0 < d/2 := by positivity
      have he := div_le_div_of_nonneg_left (hw j).le hpos hD
      rw [show y - b.val j = -(b.val j-y) by ring, div_neg, neg_mul, neg_le_neg_iff]
      exact he.trans_eq (hmul j)
    · have hD : 0 < y - b.val j := sub_pos.mpr ((b.property hj).trans_lt hy₀)
      exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (hw j).le).trans
        (div_nonneg (hw j).le hD.le)
  have hZterm (j : Fin (N+1)) : w.val j / (z - b.val j) ≤ (2 / d) * w.val j := by
    rcases hdiv j with hj | hj
    · have hD : z - b.val j ≤ 0 := sub_nonpos.mpr (hz₁.le.trans (b.property hj))
      exact (div_nonpos_of_nonneg_of_nonpos (hw j).le hD).trans
        (mul_nonneg (div_nonneg (by norm_num) hd.le) (hw j).le)
    · have hD : d/2 ≤ z - b.val j := hdistZ.trans (sub_le_sub_left (b.property hj) _)
      have he := div_le_div_of_nonneg_left (hw j).le (show 0 < d/2 by positivity) hD
      exact he.trans_eq (hmul j)
  have hYpart : w.val i.succ / (y - b.val i.succ) = 4 / d := by
    change w.val i.succ / (l + d * w.val i.succ / 4 - l) = 4 / d
    rw [add_sub_cancel_left]
    field_simp [(hw i.succ).ne', hd.ne']
  have hZpart : w.val i.castSucc / (z - b.val i.castSucc) = -(4 / d) := by
    change w.val i.castSucc / (u - d * w.val i.castSucc / 4 - u) = -(4 / d)
    rw [show u - d * w.val i.castSucc / 4 - u = -(d * w.val i.castSucc / 4) by ring, div_neg]
    field_simp [(hw i.castSucc).ne', hd.ne']
  have hFy : 0 < F y := by
    have hS := Finset.sum_le_sum (s := Finset.univ.erase i.succ) fun j _ => hYterm j
    rw [← Finset.mul_sum] at hS
    have hneg : -(2 / d) ≤ -(2 / d) * (∑ j ∈ Finset.univ.erase i.succ, w.val j) := by
      simpa only [mul_one] using
        mul_le_mul_of_nonpos_left (weightedGap_sum_erase_le_one _ hw hW i.succ)
          (neg_nonpos.mpr (by positivity : 0 ≤ 2 / d))
    have hp : 0 < 2 / d := by positivity
    have h4 : 4 / d = 2 * (2 / d) := by ring
    unfold F
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i.succ), hYpart, h4]
    linarith only [hS,hneg,hp]
  have hFz : F z < 0 := by
    have hS := Finset.sum_le_sum (s := Finset.univ.erase i.castSucc) fun j _ => hZterm j
    rw [← Finset.mul_sum] at hS
    have hpos : (2 / d) * (∑ j ∈ Finset.univ.erase i.castSucc, w.val j) ≤ 2 / d := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (weightedGap_sum_erase_le_one _ hw hW i.castSucc) (by positivity : 0 ≤ 2 / d)
    have hp : 0 < 2 / d := by positivity
    have h4 : 4 / d = 2 * (2 / d) := by ring
    unfold F
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i.castSucc), hZpart, h4]
    linarith only [hS,hpos,hp]
  have hden {x : ℝ} (hx : x ∈ Icc y z) (j : Fin (N+1)) : x - b.val j ≠ 0 := by
    rcases hdiv j with hj | hj
    · exact ne_of_lt (sub_neg.mpr ((hx.2.trans_lt hz₁).trans_le (b.property hj)))
    · exact ne_of_gt (sub_pos.mpr ((b.property hj).trans_lt (hy₀.trans_le hx.1)))
  have hF : ContinuousOn F (Icc y z) :=
    continuousOn_finsetSum _ fun j _ => continuousOn_const.div (continuousOn_id.sub continuousOn_const)
      (fun _ hh => hden hh j)
  obtain ⟨r, hr, hr₀⟩ := intermediate_value_Icc' hyz hF (show 0 ∈ Icc (F z) (F y) from ⟨hFz.le,hFy.le⟩)
  let a := weightedRoot N hex (b,w)
  have hpoly : rowPolynomial a = deletionPolynomial b w.val := by
    apply Polynomial.ext
    intro m
    exact congrFun (weightedRoot_coefficients N hex (b,w)) m
  have heval : (rowPolynomial a).eval r = 0 := by
    rw [hpoly, deletionPolynomial_eval_eq_prod_mul_weighted_inv b w.val r
      (fun j => sub_ne_zero.mp (hden hr j))]
    change (∏ j, (r - b.val j)) * F r = 0
    rw [hr₀, mul_zero]
  have hprod : (∏ j, (r - a.val j)) = 0 := by
    simpa [rowPolynomial, Lagrange.nodal, Polynomial.eval_prod] using heval
  obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hprod
  have hja : a.val j = r := (sub_eq_zero.mp hj).symm
  have hL : l < r := hy₀.trans_le hr.1
  have hU : r < u := hr.2.trans_lt hz₁
  have hinter := weightedRoot_interlaces N hex (b,w)
  have hji : j = i := by
    rcases lt_trichotomy j i with hjlt | heq | hjgt
    · have hidx : j.succ ≤ i.castSucc := Fin.castSucc_lt_iff_succ_le.mp hjlt
      have hrU : u ≤ r := (b.property hidx).trans ((hinter j).1.trans_eq hja)
      exact (not_lt_of_ge hrU hU).elim
    · exact heq
    · have hidx : i.succ ≤ j.castSucc := Fin.castSucc_lt_iff_succ_le.mp hjgt
      have hrL : r ≤ l := hja.ge.trans ((hinter j).2.trans (b.property hidx))
      exact (not_lt_of_ge hrL hL).elim
  subst j
  change l < a.val i ∧ a.val i < u
  rw [hja]
  exact ⟨hL,hU⟩

/-- The first `r` entries of a finite row are positive and pairwise distinct. -/
def LeadingStrictPositive {N : ℕ} (r : ℕ) (b : Row N) : Prop :=
  (∀ i : Fin N, i.val < r → 0 < b.val i) ∧
    ∀ i j : Fin N, i < j → j.val < r → b.val j < b.val i

theorem measurableSet_leadingStrictPositive (N r : ℕ) :
    MeasurableSet {b : Row N | LeadingStrictPositive r b} := by
  have hm (i : Fin N) : Measurable (fun b : Row N => b.val i) :=
    (measurable_pi_apply i).comp measurable_subtype_coe
  simp only [LeadingStrictPositive, ofPred_and, ofPred_forall]
  refine (MeasurableSet.iInter (fun i => ?_)).inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_)
  · by_cases hi : i.val < r
    · simpa [hi] using (measurableSet_lt (measurable_const : Measurable (fun _ : Row N => (0 : ℝ))) (hm i))
    · simp [hi]
  · by_cases hij : i < j <;> by_cases hj : j.val < r
    · simpa [hij, hj] using measurableSet_lt (hm j) (hm i)
    · simp [hij,hj]
    · simp [hij]
    · simp [hij]

theorem leadingStrictPositive_weightedRoot {N : ℕ} (hex : WeightedRootExistence N)
    (b : Row (N+1)) (w : positiveWeightSimplex (N+1)) (r : ℕ)
    (hpos : ∀ i, 0 ≤ b.val i) (h : LeadingStrictPositive r b) :
    LeadingStrictPositive r (weightedRoot N hex (b,w)) := by
  have hI := weightedRoot_interlaces N hex (b,w)
  constructor
  · intro i hi
    by_cases hgap : b.val i.succ < b.val i.castSucc
    · exact (hpos i.succ).trans_lt (weightedRoot_strict_gap hex b w i hgap).1
    · have hEq : b.val i.succ = b.val i.castSucc :=
        le_antisymm (b.property (Fin.castSucc_le_succ _)) (le_of_not_gt hgap)
      exact (h.1 i.castSucc hi).trans_le (hEq ▸ (hI i).1)
  · intro i j hij hj
    have hij' : i.succ ≤ j.castSucc := Fin.castSucc_lt_iff_succ_le.mp hij
    have hi' : i.succ.val < r := (show i.succ.val ≤ j.val from hij').trans_lt hj
    have hgap := h.2 i.castSucc i.succ Fin.castSucc_lt_succ hi'
    exact ((hI j).2.trans (b.property hij')).trans_lt (weightedRoot_strict_gap hex b w i hgap).1

/-- A single actual positive Dixon–Anderson link preserves the specified
positive simple prefix. -/
theorem positiveDALink_ae_leadingStrictPositive (n r : ℕ) (x : WFin (n+2))
    (h : LeadingStrictPositive r (orbitalRow x)) :
    ∀ᵐ y ∂positiveDALink n x, LeadingStrictPositive r (orbitalRow y) := by
  let b := orbitalRow x
  have hMeas := measurableSet_leadingStrictPositive (n+1) r
  have hb : ∀ᵐ a ∂dixonAnderson (.finite thetaOne) n b, LeadingStrictPositive r a := by
    change ∀ᵐ a ∂weightedRootKernel (n+1) (weightedRootExistence (n+1)) (.finite thetaOne) b,
      LeadingStrictPositive r a
    rw [weightedRootKernel, samplingKernel_apply]
    have hm := (measurable_weightedRoot (n+1) (weightedRootExistence (n+1))).comp
      (measurable_const.prodMk measurable_id : Measurable (fun w : positiveWeightSimplex (n+2) => (b,w)))
    exact (ae_map_iff hm.aemeasurable hMeas).mpr (Eventually.of_forall fun w =>
      leadingStrictPositive_weightedRoot _ b w r x.property.2 h)
  rw [← map_positiveDALink n x] at hb
  exact (ae_map_iff continuous_orbitalRow.measurable.aemeasurable hMeas).mp hb

/-- Every finite positive corner link preserves the positive simple prefix. -/
theorem positiveFiniteDACorner_ae_leadingStrictPositive (r k N : ℕ) (hk : k ≤ N) (x : WFin (N+1))
    (h : LeadingStrictPositive r (orbitalRow x)) :
    ∀ᵐ y ∂positiveFiniteDACorner k N hk x, LeadingStrictPositive r (orbitalRow y) := by
  have hm : MeasurableSet {y : WFin (k+1) | LeadingStrictPositive r (orbitalRow y)} :=
    (measurableSet_leadingStrictPositive (k+1) r).preimage continuous_orbitalRow.measurable
  induction N with
  | zero =>
    have he : k = 0 := by omega
    subst k
    rw [positiveFiniteDACorner_refl, Kernel.id_apply]
    exact (ae_dirac_iff hm).mpr h
  | succ N ih =>
    by_cases he : k = N+1
    · subst k
      rw [positiveFiniteDACorner_refl, Kernel.id_apply]
      exact (ae_dirac_iff hm).mpr h
    have hk' : k ≤ N := by omega
    rw [positiveFiniteDACorner_succ_top _ _ hk', Kernel.comp_apply]
    apply Measure.ae_comp_of_ae_ae hm
    filter_upwards [positiveDALink_ae_leadingStrictPositive N r x h] with y hy
    exact ih hk' y hy

private theorem eventually_leadingStrictPositive_of_ovLimit {a : Array} {b : OmegaPlus}
    (h : OVLimit a (orbitalPositive b)) (hb : IsStrict (particles b)) (r : ℕ) :
    ∀ᶠ n in atTop, LeadingStrictPositive r (orbitalRow (nonnegativeRow (a n))) := by
  have hp (i : Fin r) : ∀ᶠ n in atTop, 0 < alphaPlusAt a n i.val :=
    (h.1 i.val).eventually (lt_mem_nhds (hb.2 i.val))
  have hs (i j : Fin r) : ∀ᶠ n in atTop, i < j → alphaPlusAt a n j.val < alphaPlusAt a n i.val := by
    by_cases hij : i < j
    · exact ((h.1 j.val).eventually_lt (h.1 i.val) (hb.1 (show i.val < j.val from hij))).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hij h).elim
  filter_upwards [eventually_all.mpr hp, eventually_all.mpr (fun i => eventually_all.mpr (hs i))]
    with n hn hpairs
  have he (i : Fin (n+1)) : alphaPlusAt a n i.val =
      (orbitalRow (nonnegativeRow (a n))).val i / ((n+1 : ℕ) : ℝ) := by
    simp only [alphaPlusAt, dite_eq_left i.isLt, orbitalRow, nonnegativeRow]
  have hN : (0 : ℝ) < ((n+1 : ℕ) : ℝ) := by positivity
  constructor
  · intro i hi
    have h := hn ⟨i.val,hi⟩
    change 0 < alphaPlusAt a n i.val at h
    rw [he i] at h
    exact (div_pos_iff_of_pos_right hN).mp h
  · intro i j hij hj
    have hi : i.val < r := (show i.val < j.val from hij).trans hj
    have h := hpairs ⟨i.val,hi⟩ ⟨j.val,hj⟩ (show (⟨i.val,hi⟩ : Fin r) < ⟨j.val,hj⟩ from hij)
    change alphaPlusAt a n j.val < alphaPlusAt a n i.val at h
    rw [he i, he j] at h
    exact (div_lt_div_iff_of_pos_right hN).mp h

private theorem positiveBoundaryLink_eq_map_nonnegativeRow_pure (n : ℕ) (b : OmegaPlus) :
    (unitaryOrbitalBoundary.pure (orbitalPositive b) : Measure Array).map
      (fun a => nonnegativeRow (a n)) = positiveBoundaryLink n b := by
  calc
    _ = ((unitaryOrbitalBoundary.pure (orbitalPositive b) : Measure Array).map (fun a => a n)).map nonnegativeRow :=
      (Measure.map_map (continuous_nonnegativeRow (N := n+1)).measurable (measurable_pi_apply n)).symm
    _ = _ := by
      rw [← boundaryDACorner_apply, ← map_positiveBoundaryLink,
        Measure.map_map continuous_nonnegativeRow.measurable continuous_orbitalRow.measurable,
        show nonnegativeRow ∘ orbitalRow = id from funext nonnegativeRow_orbitalRow, Measure.map_id]

/-- The boundary-to-row law has strictly positive, simple rows when the
enhanced initial particle configuration is strict. -/
theorem positiveBoundaryLink_ae_strict (k : ℕ) (b : OmegaPlus) (hb : IsStrict (particles b)) :
    ∀ᵐ x ∂positiveBoundaryLink k b, x.val ∈ Finite.strictPositiveFiniteChamber (k+1) := by
  let r := k+1
  let L (n : ℕ) : Set (WFin (n+1)) := {x | LeadingStrictPositive r (orbitalRow x)}
  have hL (n : ℕ) : MeasurableSet (L n) :=
    (measurableSet_leadingStrictPositive (n+1) r).preimage continuous_orbitalRow.measurable
  let μ := (unitaryOrbitalBoundary.pure (orbitalPositive b) : Measure Array)
  have hOV : ∀ᵐ a ∂μ, OVLimit a (orbitalPositive b) :=
    finite_classification_pure_ae_ovLimit thetaOne _ unitaryOrbitalBoundary.classification _
  let Y (n : ℕ) (a : Array) := nonnegativeRow (a (n+k))
  have hY (n : ℕ) : Measurable (Y n) := continuous_nonnegativeRow.measurable.comp (measurable_pi_apply (n+k))
  have hYlaw (n : ℕ) : μ.map (Y n) = positiveBoundaryLink (n+k) b := positiveBoundaryLink_eq_map_nonnegativeRow_pure _ _
  let E (n : ℕ) := (Y n) ⁻¹' (L (n+k))ᶜ
  have hE (n : ℕ) : MeasurableSet (E n) := (hL (n+k)).compl.preimage (hY n)
  let D (n : ℕ) := ⋃ j : ℕ, ⋃ (_ : n ≤ j), E j
  have hD (n : ℕ) : MeasurableSet (D n) := MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hE j
  have hAnti : Antitone D := by
    intro n m hnm a ha
    obtain ⟨j,hj⟩ := mem_iUnion.mp ha
    obtain ⟨hmj,haj⟩ := mem_iUnion.mp hj
    exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hnm.trans hmj,haj⟩⟩
  have hNull : μ (⋂ n, D n) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hOV] with a ha
    have hEvt := (tendsto_add_atTop_nat k).eventually (eventually_leadingStrictPositive_of_ovLimit ha hb r)
    obtain ⟨N,hN⟩ := eventually_atTop.mp hEvt
    intro hI
    obtain ⟨j,hj⟩ := mem_iUnion.mp (mem_iInter.mp hI N)
    obtain ⟨hNj,hEj⟩ := mem_iUnion.mp hj
    exact hEj (hN j hNj)
  have hLim := tendsto_measure_iInter_atTop (μ := μ) (fun n => (hD n).nullMeasurableSet)
      hAnti ⟨0,measure_ne_top μ _⟩
  rw [hNull] at hLim
  have hle (n : ℕ) : positiveBoundaryLink k b (L k)ᶜ ≤ μ (D n) := by
    let N := n+k
    let v := positiveFiniteDACorner k N (Nat.le_add_left _ _)
    let ν := positiveBoundaryLink N b
    have he : v ∘ₘ ν = positiveBoundaryLink k b := by
      change positiveFiniteDACorner k N (Nat.le_add_left _ _) ∘ₘ positiveBoundaryLink N b = _
      rw [← Kernel.comp_apply, positiveFiniteDACorner_comp_boundary]
    have hν : ν (L N)ᶜ = μ (E n) := by
      change positiveBoundaryLink (n+k) b (L (n+k))ᶜ = _
      rw [← hYlaw n, Measure.map_apply (hY n) (hL _).compl]
    calc
      _ = ∫⁻ x, v x (L k)ᶜ ∂ν := by rw [← he, Measure.bind_apply (hL k).compl (Kernel.aemeasurable _)]
      _ ≤ ∫⁻ x, (L N)ᶜ.indicator (fun _ => (1 : ℝ≥0∞)) x ∂ν := by
        apply lintegral_mono
        intro x
        by_cases hx : x ∈ L N
        · rw [indicator_of_notMem (show x ∉ (L N)ᶜ from not_not_intro hx)]
          exact le_of_eq (ae_iff.mp (positiveFiniteDACorner_ae_leadingStrictPositive r k N
            (Nat.le_add_left _ _) x hx))
        · rw [indicator_of_mem (show x ∈ (L N)ᶜ from hx)]
          exact (measure_mono (subset_univ _)).trans_eq (measure_univ (μ := v x))
      _ = ν (L N)ᶜ := by rw [lintegral_indicator (hL N).compl]; simp
      _ = μ (E n) := hν
      _ ≤ _ := measure_mono fun a ha => mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨le_rfl,ha⟩⟩
  have hZero : positiveBoundaryLink k b (L k)ᶜ = 0 :=
    nonpos_iff_eq_zero.mp (ge_of_tendsto' hLim hle)
  have hFull : ∀ᵐ x ∂positiveBoundaryLink k b, x ∈ L k := ae_iff.mpr hZero
  exact hFull.mono fun x hx =>
    ⟨fun _ _ hij => hx.2 _ _ hij (Fin.isLt _), fun i => hx.1 i i.isLt⟩

/-- Every coherent positive row of a strict-supported mixed law starts in
the finite open chamber. -/
theorem ae_coherentFiniteInitialLaw_strict (m : ProbabilityMeasure OmegaPlus)
    (hm : ∀ᵐ b ∂m.toMeasure, IsStrict (particles b)) (n : ℕ) :
    ∀ᵐ x ∂(coherentFiniteInitialLaw m n).toMeasure, x.val ∈ Finite.strictPositiveFiniteChamber (n+1) := by
  rw [coe_coherentFiniteInitialLaw]
  apply Measure.ae_comp_of_ae_ae
    ((Finite.isOpen_strictPositiveFiniteChamber (n+1)).measurableSet.preimage continuous_subtype_val.measurable)
  exact hm.mono fun b hb => positiveBoundaryLink_ae_strict n b hb

private theorem scaleFiniteRow_mem_strict {N : ℕ} (hN : 0 < N) (x : WFin N)
    (hx : x.val ∈ Finite.strictPositiveFiniteChamber N) :
    (scaleFiniteRow x).val ∈ Finite.strictPositiveFiniteChamber N := by
  have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  exact ⟨fun i j hij => div_lt_div_of_pos_right (hx.1 hij) hNp,
    fun i => div_pos (hx.2 i) hNp⟩

/-- The finite paths from a coherent strict-supported start retain the
exact finite embedding and simple positive coordinates at every time. -/
theorem ae_coherentFiniteEmbeddedPathLaw_exactImage_strict {η : ℝ} (F : FiniteSystem η)
    (m : ProbabilityMeasure OmegaPlus) (hm : ∀ᵐ b ∂m.toMeasure, IsStrict (particles b)) (n : ℕ) :
    ∀ᵐ p ∂(coherentFiniteEmbeddedPathLaw η m n).toMeasure,
      embedPath (takeFinitePath (n+1) p) = p ∧
        ∀ t, (takeFinitePath (n+1) p t).val ∈ Finite.strictPositiveFiniteChamber (n+1) := by
  let S := {p : Path OmegaPlus | embedPath (takeFinitePath (n+1) p) = p ∧
        ∀ t, (takeFinitePath (n+1) p t).val ∈ Finite.strictPositiveFiniteChamber (n+1)}
  have hM : MeasurableSet S :=
    (isClosed_eq (continuous_embedPath.comp (continuous_takeFinitePath _)) continuous_id).measurableSet.inter
      ((continuous_takeFinitePath _).measurable (measurableSet_strictFinitePath _))
  apply ae_iff.mpr
  change (coherentFiniteEmbeddedPathLaw η m n).toMeasure Sᶜ = 0
  rw [coherentFiniteEmbeddedPathLaw_apply η F m n Sᶜ hM.compl]
  have hZ : ∀ᵐ x ∂(coherentFiniteInitialLaw m n).toMeasure,
      (scaledPathLaw F n (scaleFiniteRow x)).toMeasure Sᶜ = 0 := by
    filter_upwards [ae_coherentFiniteInitialLaw_strict m hm n] with x hx
    exact ae_iff.mp (ae_scaledPathLaw_exactImage_strict F n _ (scaleFiniteRow_mem_strict (Nat.succ_pos n) x hx))
  rw [lintegral_congr_ae hZ, lintegral_zero]

end ISDE
