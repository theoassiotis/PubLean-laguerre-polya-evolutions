import GLNSpde.Entire.HuaPickrellSquareMassRemoval
import GLNSpde.Draft.Equilibrium
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! The signed interaction in §3.3, from the squared-particle identity
(73) to the upper bound (74) of arXiv:2605.06429v1. -/

noncomputable section

open Filter Finset MeasureTheory Set
open scoped BigOperators NNReal Topology

namespace GLNSpde
open Draft

/-- The square equation's pair interaction from (72). The self term is
zero by real division by zero. -/
def hpSquaredInteraction {ι : Type*} (y : ι → ℝ) (i j : ι) : ℝ :=
  y i * y j ^ 2 / (y i - y j)

private theorem hpSquaredInteraction_self {ι : Type*} (y : ι → ℝ) (i : ι) :
    hpSquaredInteraction y i i = 0 := by simp [hpSquaredInteraction]

/-- Pairing the two orders of each internal pair gives the signed
double sum from the proof of (74). -/
theorem hpSquaredInteraction_internal_sum {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (y : ι → ℝ) (hy : InjOn y S) :
    (∑ i ∈ S, ∑ j ∈ S, hpSquaredInteraction y i j) =
      ((∑ i ∈ S, y i ^ 2) - (∑ i ∈ S, y i) ^ 2) / 2 := by
  let A := ∑ i ∈ S, ∑ j ∈ S, hpSquaredInteraction y i j
  have hpair (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∈ S) :
      hpSquaredInteraction y i j + hpSquaredInteraction y j i =
        (if j = i then y j ^ 2 else 0) - y i * y j := by
    by_cases h : j = i
    · subst j
      simp [hpSquaredInteraction_self, pow_two]
    · have hne : y i ≠ y j := fun he => h ((hy hi hj he).symm)
      have hden : y i - y j ≠ 0 := sub_ne_zero.mpr hne
      simp only [hpSquaredInteraction, ite_eq_right h, zero_sub]
      rw [show y j - y i = -(y i - y j) by ring, div_neg_eq_neg_div, ← sub_eq_add_neg,
        ← sub_div]
      apply (div_eq_iff hden).2
      ring
  have hdiag :
      (∑ i ∈ S, ∑ j ∈ S, if j = i then y j ^ 2 else 0) = ∑ i ∈ S, y i ^ 2 := by
    apply sum_congr rfl
    intro i hi
    rw [sum_ite_eq', ite_eq_left hi]
  have hprod : (∑ i ∈ S, ∑ j ∈ S, y i * y j) = (∑ i ∈ S, y i) ^ 2 := by
    simp_rw [← mul_sum]
    rw [← sum_mul, pow_two]
  have hswap : (∑ i ∈ S, ∑ j ∈ S, hpSquaredInteraction y j i) = A := sum_comm
  have htwo : A + A = (∑ i ∈ S, y i ^ 2) - (∑ i ∈ S, y i) ^ 2 := calc
    _ = ∑ i ∈ S, ∑ j ∈ S, (hpSquaredInteraction y i j + hpSquaredInteraction y j i) := by
      simp only [sum_add_distrib, hswap, A]
    _ = ∑ i ∈ S, ∑ j ∈ S, ((if j = i then y j ^ 2 else 0) - y i * y j) := by
      apply sum_congr rfl
      intro i hi
      exact sum_congr rfl (hpair i hi)
    _ = _ := by simp only [sum_sub_distrib, hdiag, hprod]
  change A = _
  linarith

private def hpPositivePrefixIndex (K : ℕ) : Finset (ℕ ⊕ ℕ) :=
  (range K).map ⟨Sum.inr, Sum.inr_injective⟩

private theorem inr_mem_hpPositivePrefixIndex {K i : ℕ} :
    Sum.inr i ∈ hpPositivePrefixIndex K ↔ i < K := by
  simp [hpPositivePrefixIndex]

/-- Every interaction from a retained positive particle to the exterior
of its prefix is nonnegative, including the entire negative half-line. -/
theorem hpSquaredInteraction_exterior_nonneg (K : ℕ) (v : Upsilon)
    (hv : strictPositive v.val.1) {i : ℕ} (hi : i < K)
    (j : ℕ ⊕ ℕ) (hj : j ∉ hpPositivePrefixIndex K) :
    0 ≤ hpSquaredInteraction (signedParticle v) (.inr i) j := by
  have hgt : signedParticle v j < v.val.1 i := by
    cases j with
    | inl j =>
      change -v.val.2.1 j < v.val.1 i
      exact (neg_nonpos.mpr (v.property.2.1.2 j)).trans_lt (hv.2 i)
    | inr j =>
      change v.val.1 j < v.val.1 i
      exact hv.1 (hi.trans_le (Nat.le_of_not_gt (fun h => hj (inr_mem_hpPositivePrefixIndex.mpr h))))
  exact div_nonneg (mul_nonneg (hv.2 i).le (sq_nonneg _)) (sub_nonneg.mpr hgt.le)

private theorem summable_signedParticle_sq (v : Upsilon) :
    Summable fun j => (signedParticle v j) ^ 2 := by
  have hn : Summable ((fun j => (signedParticle v j) ^ 2) ∘ Sum.inl) := by
    simpa [Function.comp_def, signedParticle] using signedState_neg_sq_summable v
  have hp : Summable ((fun j => (signedParticle v j) ^ 2) ∘ Sum.inr) :=
    signedState_pos_sq_summable v
  exact Summable.sum (fun j => (signedParticle v j) ^ 2) hn hp

theorem tsum_signedParticle_sq (v : Upsilon) :
    (∑' j, (signedParticle v j) ^ 2) = sumSquares v.val := by
  have hn : Summable ((fun j => (signedParticle v j) ^ 2) ∘ Sum.inl) := by
    simpa [Function.comp_def, signedParticle] using signedState_neg_sq_summable v
  have hp : Summable ((fun j => (signedParticle v j) ^ 2) ∘ Sum.inr) :=
    signedState_pos_sq_summable v
  rw [Summable.tsum_sum hn hp, signed_sumSquares_eq]
  simp [signedParticle, add_comm]

private theorem measurable_signedParticle (j : ℕ ⊕ ℕ) :
    Measurable (fun v => signedParticle v j) := by
  cases j with
  | inl j => exact ((continuous_apply j).comp continuous_subtype_val.snd.fst).measurable.neg
  | inr j => exact ((continuous_apply j).comp continuous_subtype_val.fst).measurable

/-- The complete square interaction of the positive ranks in the prefix,
with its self terms set to zero. -/
def hpPositivePrefixSquareInteraction (K : ℕ) (v : Upsilon) : ℝ :=
  ∑ i ∈ range K, ∑' j, hpSquaredInteraction (signedParticle v) (.inr i) j

private theorem measurable_hpSquaredInteractionRow (i : ℕ) :
    Measurable (fun v : Upsilon => ∑' j, hpSquaredInteraction (signedParticle v) (.inr i) j) := by
  apply Measurable.tsum
  intro j
  have hi := measurable_signedParticle (Sum.inr i)
  have hj := measurable_signedParticle j
  exact (hi.mul (hj.pow_const 2)).div (hi.sub hj)

private theorem norm_hpSquaredInteraction_le (v : Upsilon) (i : ℕ) {c : ℝ}
    (hc : 0 < c)
    (hsep : ∀ j, j ≠ Sum.inr i →
      c ≤ |v.val.1 i - signedParticle v j|) (j : ℕ ⊕ ℕ) :
    ‖hpSquaredInteraction (signedParticle v) (.inr i) j‖ ≤
      (|v.val.1 i| / c) * signedParticle v j ^ 2 := by
  by_cases hj : j = Sum.inr i
  · subst j
    rw [hpSquaredInteraction_self, norm_zero]
    exact mul_nonneg (div_nonneg (abs_nonneg _) hc.le) (sq_nonneg _)
  change ‖v.val.1 i * signedParticle v j ^ 2 /
    (v.val.1 i - signedParticle v j)‖ ≤
    (|v.val.1 i| / c) * signedParticle v j ^ 2
  simp only [norm_div, norm_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (sq_nonneg _)) hc (hsep j hj)

private theorem summable_norm_hpSquaredInteraction (v : Upsilon) (i : ℕ) {c : ℝ}
    (hc : 0 < c)
    (hsep : ∀ j, j ≠ Sum.inr i →
      c ≤ |v.val.1 i - signedParticle v j|) :
    Summable fun j => ‖hpSquaredInteraction (signedParticle v) (.inr i) j‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_hpSquaredInteraction_le v i hc hsep)
    ((summable_signedParticle_sq v).mul_left (|v.val.1 i| / c))

private theorem norm_tsum_hpSquaredInteraction_le (v : Upsilon) (i : ℕ) {c : ℝ}
    (hc : 0 < c)
    (hsep : ∀ j, j ≠ Sum.inr i →
      c ≤ |v.val.1 i - signedParticle v j|) :
    ‖∑' j, hpSquaredInteraction (signedParticle v) (.inr i) j‖ ≤
      (|v.val.1 i| / c) * v.val.2.2.2 := by
  have hSaux := (summable_signedParticle_sq v).mul_left (|v.val.1 i| / c)
  have hS := summable_norm_hpSquaredInteraction v i hc hsep
  calc
    _ ≤ ∑' j, ‖hpSquaredInteraction (signedParticle v) (.inr i) j‖ :=
      norm_tsum_le_tsum_norm hS
    _ ≤ ∑' j, (|v.val.1 i| / c) * signedParticle v j ^ 2 :=
      hS.tsum_mono hSaux (norm_hpSquaredInteraction_le v i hc hsep)
    _ = (|v.val.1 i| / c) * sumSquares v.val := by rw [tsum_mul_left, tsum_signedParticle_sq]
    _ ≤ _ := mul_le_mul_of_nonneg_left v.property.2.2.2 (div_nonneg (abs_nonneg _) hc.le)

private def hpSquareInteractionGap (v : Upsilon) (i : ℕ) : ℝ :=
  min (v.val.1 i) (min (v.val.1 i - v.val.1 (i+1))
    (if i = 0 then v.val.1 i else v.val.1 (i-1) - v.val.1 i))

private theorem continuous_hpSquareInteractionGap (i : ℕ) :
    Continuous (fun v => hpSquareInteractionGap v i) := by
  have h (k : ℕ) : Continuous (fun v : Upsilon => v.val.1 k) :=
    (continuous_apply k).comp continuous_subtype_val.fst
  unfold hpSquareInteractionGap
  by_cases hi : i = 0
  · simp only [ite_eq_left hi]
    exact (h i).min (((h i).sub (h (i+1))).min (h i))
  · simp only [ite_eq_right hi]
    exact (h i).min (((h i).sub (h (i+1))).min ((h (i-1)).sub (h i)))

private theorem hpSquareInteractionGap_pos (v : Upsilon) (i : ℕ)
    (hv : strictPositive v.val.1) : 0 < hpSquareInteractionGap v i := by
  apply lt_min (hv.2 i)
  apply lt_min (sub_pos.mpr (hv.1 (Nat.lt_succ_self i)))
  by_cases hi : i = 0
  · simp only [ite_eq_left hi]
    exact hv.2 i
  · simp only [ite_eq_right hi]
    exact sub_pos.mpr (hv.1 (by omega : i-1 < i))

private theorem hpSquareInteractionGap_le_abs_diff (v : Upsilon) (i : ℕ)
    (hv : strictPositive v.val.1) (j : ℕ ⊕ ℕ) (hj : j ≠ Sum.inr i) :
    hpSquareInteractionGap v i ≤ |v.val.1 i - signedParticle v j| := by
  cases j with
  | inl j =>
    change hpSquareInteractionGap v i ≤ |v.val.1 i - -v.val.2.1 j|
    rw [abs_of_nonneg (sub_nonneg.mpr ((neg_nonpos.mpr (v.property.2.1.2 j)).trans (hv.2 i).le))]
    exact (min_le_left _ _ : hpSquareInteractionGap v i ≤ v.val.1 i).trans
      (by linarith only [v.property.2.1.2 j])
  | inr j =>
    have hne : j ≠ i := fun h => hj (congrArg Sum.inr h)
    change hpSquareInteractionGap v i ≤ |v.val.1 i - v.val.1 j|
    rcases lt_or_gt_of_ne hne with hj | hj
    · have hi : i ≠ 0 := by omega
      rw [abs_of_neg (sub_neg.mpr (hv.1 hj))]
      have hd : hpSquareInteractionGap v i ≤ v.val.1 (i-1) - v.val.1 i := by
        unfold hpSquareInteractionGap
        exact (min_le_right _ _).trans ((min_le_right _ _).trans_eq (ite_eq_right hi))
      exact hd.trans (by linarith only [hv.1.antitone (by omega : j ≤ i-1)])
    · rw [abs_of_nonneg (sub_nonneg.mpr (hv.1 hj).le)]
      have hd : hpSquareInteractionGap v i ≤ v.val.1 i - v.val.1 (i+1) :=
        (min_le_right _ _).trans (min_le_left _ _)
      exact hd.trans (sub_le_sub_left (hv.1.antitone (Nat.succ_le_iff.mpr hj)) _)

/-- The signed interaction is bounded below by the paired internal
interaction, after discarding the nonnegative exterior interaction. -/
theorem hpPositivePrefixSquareInteraction_lower (K : ℕ) (v : Upsilon)
    (hv : strictPositive v.val.1) :
    -(hpPositivePrefixSum K v ^ 2) / 2 ≤ hpPositivePrefixSquareInteraction K v := by
  let S := hpPositivePrefixIndex K
  let y := signedParticle v
  have hInj : InjOn y S := by
    intro i hi j hj he
    obtain ⟨i', _, rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨j', _, rfl⟩ := Finset.mem_map.mp hj
    exact congrArg Sum.inr (hv.1.injective he)
  have hInt := hpSquaredInteraction_internal_sum S y hInj
  have hLift : ∑ i ∈ S, ∑ j ∈ S, hpSquaredInteraction y i j ≤
      hpPositivePrefixSquareInteraction K v := by
    unfold hpPositivePrefixSquareInteraction
    rw [show (∑ i ∈ S, ∑ j ∈ S, hpSquaredInteraction y i j) =
      ∑ i ∈ range K, ∑ j ∈ S, hpSquaredInteraction y (.inr i) j from Finset.sum_map _ _ _]
    apply Finset.sum_le_sum
    intro i hi
    have hS := (summable_norm_hpSquaredInteraction v i (hpSquareInteractionGap_pos v i hv)
      (hpSquareInteractionGap_le_abs_diff v i hv)).of_norm
    rw [← hS.sum_add_tsum_subtype_compl S]
    apply le_add_of_nonneg_right
    exact tsum_nonneg fun j => hpSquaredInteraction_exterior_nonneg K v hv (mem_range.mp hi) j.val j.property
  have h1 : (∑ i ∈ S, y i ^ 2) = hpPositivePrefixSquareSum K v := Finset.sum_map _ _ _
  have h2 : (∑ i ∈ S, y i) = hpPositivePrefixSum K v := Finset.sum_map _ _ _
  rw [h1, h2] at hInt
  have hN : 0 ≤ hpPositivePrefixSquareSum K v := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [hInt, hLift, hN]

/-- A fixed positive row has an integrable square interaction throughout
a compact time interval on which the positive particles stay strict.
The proof bounds the denominator by the adjacent gaps and by the
particle's positive distance from the negative half-line. -/
theorem intervalIntegrable_hpPositivePrefixSquareInteraction
    (p : Path Upsilon) (T : Time) (K : ℕ)
    (hp : ∀ t ≤ T, strictPositive (p t).val.1) :
    IntervalIntegrable (fun r : ℝ => hpPositivePrefixSquareInteraction K (p r.toNNReal))
      volume 0 (T : ℝ) := by
  let R (i : ℕ) (r : ℝ) := ∑' j, hpSquaredInteraction
    (signedParticle (p r.toNNReal)) (.inr i) j
  have hR (i : ℕ) : IntervalIntegrable (R i) volume 0 (T : ℝ) := by
    obtain ⟨c, hc, hgap⟩ := isCompact_Icc.exists_forall_le'
      ((continuous_hpSquareInteractionGap i).comp p.continuous).continuousOn
      (fun t ht => hpSquareInteractionGap_pos (p t) i (hp t ht.2))
    have hp' : Continuous (fun r : ℝ => (p r.toNNReal).val) :=
      continuous_subtype_val.comp (p.continuous.comp continuous_real_toNNReal)
    have hy : Continuous (fun r : ℝ => (p r.toNNReal).val.1 i) :=
      (continuous_apply i).comp hp'.fst
    have hm : Measurable (fun r : ℝ => ∑' j, hpSquaredInteraction
        (signedParticle (p r.toNNReal)) (.inr i) j) :=
      (measurable_hpSquaredInteractionRow i).comp (p.continuous.comp continuous_real_toNNReal).measurable
    apply (((hy.abs.div_const c).mul hp'.snd.snd.snd).intervalIntegrable 0 (T : ℝ)).mono_fun'
      hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_uIoc (μ := volume) (s := uIoc (0 : ℝ) (T : ℝ))]
      with r hr
    have hr' : r ∈ Ioc (0 : ℝ) (T : ℝ) := uIoc_of_le T.coe_nonneg ▸ hr
    have hT : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hr'.2
    exact norm_tsum_hpSquaredInteraction_le (p r.toNNReal) i hc
      (fun j hj => (hgap r.toNNReal ⟨zero_le, hT⟩).trans
        (hpSquareInteractionGap_le_abs_diff (p r.toNNReal) i (hp _ hT) j hj))
  have h := IntervalIntegrable.sum (range K) (fun i _ => hR i)
  convert h using 1
  funext r
  simp only [hpPositivePrefixSquareInteraction, Finset.sum_apply, R]

/-- The literal squared-particle prefix identity (73) implies the
upper bound (74), including its sign and constants. -/
theorem hpSquareMass_bound_of_prefix_identity (sRe : ℝ) (p : Path Upsilon)
    (MG : ℝ) (K : ℕ) (T : Time) (hp : ∀ t ≤ T, strictPositive (p t).val.1)
    (hPrefix :
      hpPositivePrefixSquareSum K (p T) / 4 =
        hpPositivePrefixSquareSum K (p 0) / 4 + MG -
        (sRe + 1 / 2) * timeIntegral (fun t => hpPositivePrefixSquareSum K (p t)) T +
        timeIntegral (fun t => hpPositivePrefixSquareInteraction K (p t)) T +
        timeIntegral (fun t => (p t).val.2.2.1 * hpPositivePrefixSum K (p t)) T +
        (K : ℝ) * timeIntegral (fun t => hpSquareMassExcess (p t)) T) :
    (K : ℝ) * timeIntegral (fun t => hpSquareMassExcess (p t)) T ≤
      hpSquareMassUpperBound sRe p MG K T := by
  have hP : Continuous (fun r : ℝ => (p r.toNNReal).val) :=
    continuous_subtype_val.comp (p.continuous.comp continuous_real_toNNReal)
  have hS : Continuous (fun r : ℝ => hpPositivePrefixSum K (p r.toNNReal)) :=
    continuous_finsetSum _ (fun i _ => (continuous_apply i).comp hP.fst)
  have hsc : Continuous (fun r : ℝ => -(hpPositivePrefixSum K (p r.toNNReal) ^ 2) / 2) :=
    ((hS.pow 2).neg).div_const _
  have hInt : -timeIntegral (fun t => hpPositivePrefixSum K (p t) ^ 2) T / 2 ≤
      timeIntegral (fun t => hpPositivePrefixSquareInteraction K (p t)) T := by
    have h := intervalIntegral.integral_mono_on T.coe_nonneg (hsc.intervalIntegrable _ _)
      (intervalIntegrable_hpPositivePrefixSquareInteraction p T K hp)
      (fun r hr => hpPositivePrefixSquareInteraction_lower K (p r.toNNReal)
        (hp _ (Real.toNNReal_le_iff_le_coe.mpr hr.2)))
    rw [intervalIntegral.integral_div, intervalIntegral.integral_neg] at h
    exact h
  have hInitial : 0 ≤ hpPositivePrefixSquareSum K (p 0) := sum_nonneg fun _ _ => sq_nonneg _
  unfold hpSquareMassUpperBound
  linarith only [hInt, hPrefix, hInitial]

/-- The deterministic removal step directly from the source's prefix
identities and the vanishing normalized martingale error. -/
theorem hpSquareMass_timeIntegral_eq_zero_of_prefix_identity (sRe : ℝ)
    (p : Path Upsilon) (MG : ℕ → ℝ) (T : Time)
    (hp : ∀ t ≤ T, strictPositive (p t).val.1)
    (hPrefix : ∀ᶠ K : ℕ in atTop,
      hpPositivePrefixSquareSum K (p T) / 4 =
        hpPositivePrefixSquareSum K (p 0) / 4 + MG K -
        (sRe + 1 / 2) * timeIntegral (fun t => hpPositivePrefixSquareSum K (p t)) T +
        timeIntegral (fun t => hpPositivePrefixSquareInteraction K (p t)) T +
        timeIntegral (fun t => (p t).val.2.2.1 * hpPositivePrefixSum K (p t)) T +
        (K : ℝ) * timeIntegral (fun t => hpSquareMassExcess (p t)) T)
    (hMG : Tendsto (fun K : ℕ => MG K / (K : ℝ)) atTop (𝓝 0)) :
    timeIntegral (fun t => hpSquareMassExcess (p t)) T = 0 :=
  hpSquareMass_timeIntegral_eq_zero_of_bound sRe p MG T
    (hPrefix.mono fun K h => hpSquareMass_bound_of_prefix_identity sRe p (MG K) K T hp h) hMG

end GLNSpde
