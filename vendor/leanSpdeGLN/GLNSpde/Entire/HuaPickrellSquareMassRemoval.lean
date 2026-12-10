import GLNSpde.Draft.Processes
import GLNSpde.Entire.SignedCanonical
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Removal of the excess square mass in §3.3 of arXiv:2605.06429v1.
The two prefix terms in (74) are handled by time dominated convergence
with a bound given by the continuous enhanced square mass. -/

noncomputable section

open Filter Finset MeasureTheory Set
open scoped BigOperators NNReal Topology

namespace GLNSpde
open Draft

private theorem sum_sq_le_card_mul_sq_sum {ι : Type*} (S : Finset ι) (y : ι → ℝ) :
    (∑ i ∈ S, y i) ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, y i ^ 2 := by
  simpa only [mul_one, one_pow, sum_const, nsmul_eq_mul, mul_comm] using
    (Finset.sum_mul_sq_le_sq_mul_sq S y (fun _ => (1 : ℝ)))

private theorem prefixSq_div_nat_le (y : ℕ → ℝ) (K : ℕ) :
    (∑ i ∈ range K, y i) ^ 2 / (K : ℝ) ≤ ∑ i ∈ range K, y i ^ 2 := by
  by_cases hK : K = 0
  · simp [hK]
  have hk : 0 < (K : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)
  apply (div_le_iff₀ hk).2
  simpa only [card_range, mul_comm] using sum_sq_le_card_mul_sq_sum (range K) y

private theorem tendsto_const_div_nat (c : ℝ) :
    Tendsto (fun n : ℕ => c / (n : ℝ)) atTop (𝓝 0) := by
  simpa only [mul_one_div, mul_zero] using
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul c

/-- For a fixed square-summable row, the squared normalized prefix
sum vanishes. No uniform assumption on a family of rows is required. -/
theorem tendsto_sq_prefixSum_div_nat_of_summable_sq (y : ℕ → ℝ)
    (hy : Summable fun i => y i ^ 2) :
    Tendsto (fun K : ℕ => (∑ i ∈ range K, y i) ^ 2 / (K : ℝ)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun _ =>
    ha.trans_le (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)), ?_⟩
  intro ε hε
  let q := ∑' i, y i ^ 2
  have htail : Tendsto (fun N : ℕ => q - ∑ i ∈ range N, y i ^ 2) atTop (𝓝 0) := by
    simpa only [q, sub_self] using hy.hasSum.tendsto_sum_nat.const_sub q
  obtain ⟨N, hN⟩ := (htail.eventually_lt_const (show 0 < ε / 4 by positivity)).exists
  have hheads := (tendsto_const_div_nat (2 * (∑ i ∈ range N, y i) ^ 2)).eventually_lt_const
    (show 0 < ε / 2 by positivity)
  filter_upwards [hheads, eventually_ge_atTop N, eventually_ge_atTop (1 : ℕ)] with K hh hNK hK
  have hk : 0 < (K : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hK)
  have hcard : ((Finset.Ico N K).card : ℝ) ≤ (K : ℝ) := by
    exact Nat.cast_le.mpr ((Nat.card_Ico N K).le.trans (Nat.sub_le _ _))
  have htailBound :
      (∑ i ∈ Finset.Ico N K, y i) ^ 2 / K ≤ ∑ i ∈ Finset.Ico N K, y i ^ 2 := by
    apply (div_le_iff₀ hk).2
    calc
      _ ≤ ((Finset.Ico N K).card : ℝ) * ∑ i ∈ Finset.Ico N K, y i ^ 2 :=
        sum_sq_le_card_mul_sq_sum _ y
      _ ≤ _ := by
        rw [mul_comm (∑ i ∈ Finset.Ico N K, y i ^ 2)]
        exact mul_le_mul_of_nonneg_right hcard (sum_nonneg fun _ _ => sq_nonneg _)
  have htailSum : (∑ i ∈ Finset.Ico N K, y i ^ 2) < ε / 4 := by
    have hKsum : (∑ i ∈ range K, y i ^ 2) ≤ q :=
      hy.sum_le_tsum _ (fun _ _ => sq_nonneg _)
    linarith only [hKsum, hN, sum_range_add_sum_Ico (fun i => y i ^ 2) hNK]
  have hsplit :
      (∑ i ∈ range K, y i) ^ 2 ≤ 2 * (∑ i ∈ range N, y i) ^ 2 +
        2 * (∑ i ∈ Finset.Ico N K, y i) ^ 2 := by
    rw [← sum_range_add_sum_Ico y hNK]
    nlinarith only [sq_nonneg ((∑ i ∈ range N, y i) - ∑ i ∈ Finset.Ico N K, y i)]
  have hdiv := div_le_div_of_nonneg_right hsplit hk.le
  simp only [add_div, mul_div_assoc] at hdiv
  simp only [mul_div_assoc] at hh
  linarith only [hdiv, hh, htailBound, htailSum]

/-- The pointwise limit behind the two last terms of (74). -/
theorem tendsto_prefixSum_div_sqrt_of_summable_sq (y : ℕ → ℝ)
    (hy : Summable fun i => y i ^ 2) :
    Tendsto (fun K : ℕ => (∑ i ∈ range K, y i) / Real.sqrt (K : ℝ)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h : Tendsto (fun K : ℕ => Real.sqrt ((∑ i ∈ range K, y i) ^ 2 / (K : ℝ)))
      atTop (𝓝 (Real.sqrt 0)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_sq_prefixSum_div_nat_of_summable_sq y hy)
  simpa only [Real.sqrt_zero, Function.comp_apply, Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq_eq_abs, Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)] using h

/-- The square mass not accounted for by the signed particle arrays. -/
def hpSquareMassExcess (v : Upsilon) : ℝ := v.val.2.2.2 - sumSquares v.val

theorem hpSquareMassExcess_nonneg (v : Upsilon) : 0 ≤ hpSquareMassExcess v :=
  sub_nonneg.mpr v.property.2.2.2

private theorem signedSquareSum_nonneg (v : Upsilon) : 0 ≤ sumSquares v.val := by
  unfold sumSquares
  exact tsum_nonneg fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem hpSquareMassExcess_le (v : Upsilon) : hpSquareMassExcess v ≤ v.val.2.2.2 :=
  sub_le_self _ (signedSquareSum_nonneg v)

/-- The sum of the first K positive coordinates, with rank zero corresponding
to the paper's positive label 1. -/
def hpPositivePrefixSum (K : ℕ) (v : Upsilon) : ℝ := ∑ i ∈ range K, v.val.1 i

def hpPositivePrefixSquareSum (K : ℕ) (v : Upsilon) : ℝ := ∑ i ∈ range K, (v.val.1 i) ^ 2

theorem hpPositivePrefixSquareSum_le (K : ℕ) (v : Upsilon) :
    hpPositivePrefixSquareSum K v ≤ v.val.2.2.2 := by
  calc
    _ ≤ ∑' i, (v.val.1 i) ^ 2 := (signedState_pos_sq_summable v).sum_le_tsum _ (fun _ _ => sq_nonneg _)
    _ ≤ sumSquares v.val := by
      rw [signed_sumSquares_eq]
      exact le_add_of_nonneg_right (tsum_nonneg fun _ => sq_nonneg _)
    _ ≤ _ := v.property.2.2.2

private theorem continuous_hpPositivePrefixSum (K : ℕ) : Continuous (hpPositivePrefixSum K) := by
  unfold hpPositivePrefixSum
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp
    (continuous_fst.comp continuous_subtype_val)

private theorem continuous_hpPositivePrefixSquareSum (K : ℕ) :
    Continuous (hpPositivePrefixSquareSum K) := by
  unfold hpPositivePrefixSquareSum
  exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp
    (continuous_fst.comp continuous_subtype_val)).pow 2

private theorem continuous_hpDelta : Continuous (fun v : Upsilon => v.val.2.2.2) :=
  continuous_subtype_val.snd.snd.snd

private theorem continuous_hpTrace : Continuous (fun v : Upsilon => v.val.2.2.1) :=
  continuous_subtype_val.snd.snd.fst

theorem measurable_hpSquareMassExcess : Measurable hpSquareMassExcess := by
  apply continuous_hpDelta.measurable.sub
  apply Measurable.tsum
  intro i
  exact (((continuous_apply i).comp continuous_subtype_val.fst).pow 2).measurable.add
    (((continuous_apply i).comp continuous_subtype_val.snd.fst).pow 2).measurable

private theorem timeIntegral_div_const (f : Time → ℝ) (T : Time) (c : ℝ) :
    timeIntegral f T / c = timeIntegral (fun t => f t / c) T := by
  unfold timeIntegral
  rw [intervalIntegral.integral_div]

private theorem tendsto_timeIntegral_of_dominated {F : ℕ → Time → ℝ}
    (hF : ∀ n, Continuous (F n)) {D : Time → ℝ} (hD : Continuous D)
    (hb : ∀ n t, ‖F n t‖ ≤ D t) (hlim : ∀ t, Tendsto (fun n => F n t) atTop (𝓝 0))
    (T : Time) :
    Tendsto (fun n => timeIntegral (F n) T) atTop (𝓝 0) := by
  have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (a := (0 : ℝ)) (b := (T : ℝ)) (f := fun _ => (0 : ℝ)) (μ := volume)
    (fun r : ℝ => D r.toNNReal)
    (Eventually.of_forall fun n => ((hF n).comp continuous_real_toNNReal).aestronglyMeasurable)
    (Eventually.of_forall fun n => Eventually.of_forall fun (r : ℝ) _ => hb n r.toNNReal)
    ((hD.comp continuous_real_toNNReal).intervalIntegrable _ _)
    (Eventually.of_forall fun (r : ℝ) _ => hlim r.toNNReal)
  simpa only [timeIntegral, Function.comp_apply, intervalIntegral.integral_zero] using h

private theorem tendsto_hpPositivePrefixSquareSum_div (v : Upsilon) :
    Tendsto (fun K : ℕ => hpPositivePrefixSquareSum K v / (K : ℝ)) atTop (𝓝 0) :=
  squeeze_zero (fun _ => div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
    (fun K => div_le_div_of_nonneg_right (hpPositivePrefixSquareSum_le K v) (Nat.cast_nonneg _))
    (tendsto_const_div_nat v.val.2.2.2)

private theorem tendsto_timeIntegral_hpPositivePrefixSquareSum_div (p : Path Upsilon) (T : Time) :
    Tendsto (fun K : ℕ => timeIntegral (fun t => hpPositivePrefixSquareSum K (p t)) T /
      (K : ℝ)) atTop (𝓝 0) := by
  simp_rw [timeIntegral_div_const]
  apply tendsto_timeIntegral_of_dominated
    (fun K => ((continuous_hpPositivePrefixSquareSum K).comp p.continuous).div_const _)
    (continuous_hpDelta.comp p.continuous)
  · intro K t
    change ‖hpPositivePrefixSquareSum K (p t) / (K : ℝ)‖ ≤ (p t).val.2.2.2
    rw [Real.norm_of_nonneg (div_nonneg (show 0 ≤ hpPositivePrefixSquareSum K (p t) from
      sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))]
    by_cases hK : K = 0
    · simp only [hK, Nat.cast_zero, div_zero]
      exact (signedSquareSum_nonneg (p t)).trans (p t).property.2.2.2
    · exact (div_le_self (sum_nonneg fun _ _ => sq_nonneg _) (Nat.one_le_cast.mpr
        (Nat.pos_of_ne_zero hK))).trans (hpPositivePrefixSquareSum_le K (p t))
  · exact fun t => tendsto_hpPositivePrefixSquareSum_div (p t)

/-- The square of the positive prefix sum, divided by K after time
integration, vanishes by the pointwise ℓ² argument and the enhanced bound. -/
theorem tendsto_timeIntegral_hpPositivePrefixSum_sq_div (p : Path Upsilon) (T : Time) :
    Tendsto (fun K : ℕ => timeIntegral (fun t => hpPositivePrefixSum K (p t) ^ 2) T /
      (K : ℝ)) atTop (𝓝 0) := by
  simp_rw [timeIntegral_div_const]
  apply tendsto_timeIntegral_of_dominated
    (fun K => (((continuous_hpPositivePrefixSum K).comp p.continuous).pow 2).div_const _)
    (continuous_hpDelta.comp p.continuous)
  · intro K t
    change ‖hpPositivePrefixSum K (p t) ^ 2 / (K : ℝ)‖ ≤ (p t).val.2.2.2
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _ : 0 ≤ (K : ℝ)))]
    exact (prefixSq_div_nat_le (p t).val.1 K).trans (hpPositivePrefixSquareSum_le K (p t))
  · exact fun t => tendsto_sq_prefixSum_div_nat_of_summable_sq _ (signedState_pos_sq_summable (p t))

private theorem hpPositivePrefixSum_div_sq_le (K : ℕ) (v : Upsilon) :
    (hpPositivePrefixSum K v / (K : ℝ)) ^ 2 ≤ v.val.2.2.2 / (K : ℝ) := by
  rw [div_pow]
  calc
    _ = (hpPositivePrefixSum K v ^ 2 / (K : ℝ)) / (K : ℝ) := by simp only [pow_two, div_div]
    _ ≤ _ := div_le_div_of_nonneg_right
      ((prefixSq_div_nat_le v.val.1 K).trans (hpPositivePrefixSquareSum_le K v))
      (Nat.cast_nonneg _)

private theorem norm_hpPositivePrefixSum_div_le (K : ℕ) (v : Upsilon) :
    ‖hpPositivePrefixSum K v / (K : ℝ)‖ ≤ Real.sqrt v.val.2.2.2 := by
  by_cases hK : K = 0
  · simp [hK, Real.sqrt_nonneg]
  have hδ : 0 ≤ v.val.2.2.2 := (signedSquareSum_nonneg v).trans v.property.2.2.2
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt ((hpPositivePrefixSum_div_sq_le K v).trans
    (div_le_self hδ (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hK))))

private theorem tendsto_hpPositivePrefixSum_div (v : Upsilon) :
    Tendsto (fun K : ℕ => hpPositivePrefixSum K v / (K : ℝ)) atTop (𝓝 0) := by
  have h := squeeze_zero (fun K => sq_nonneg (hpPositivePrefixSum K v / (K : ℝ)))
    (fun K => hpPositivePrefixSum_div_sq_le K v) (tendsto_const_div_nat v.val.2.2.2)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h' : Tendsto (fun K : ℕ => Real.sqrt ((hpPositivePrefixSum K v / (K : ℝ)) ^ 2))
      atTop (𝓝 (Real.sqrt 0)) := Real.continuous_sqrt.continuousAt.tendsto.comp h
  simpa only [Real.sqrt_zero, Function.comp_apply, Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using h'

/-- The trace times the prefix sum is negligible after time integration
and division by K. The dominating function is |γ|√δ. -/
theorem tendsto_timeIntegral_hpTrace_mul_prefix_div (p : Path Upsilon) (T : Time) :
    Tendsto (fun K : ℕ =>
      timeIntegral (fun t => (p t).val.2.2.1 * hpPositivePrefixSum K (p t)) T /
        (K : ℝ)) atTop (𝓝 0) := by
  simp_rw [timeIntegral_div_const, mul_div_assoc]
  apply tendsto_timeIntegral_of_dominated
    (fun K => (continuous_hpTrace.comp p.continuous).mul
      (((continuous_hpPositivePrefixSum K).comp p.continuous).div_const _))
    ((continuous_hpTrace.comp p.continuous).abs.mul
      (Real.continuous_sqrt.comp (continuous_hpDelta.comp p.continuous)))
  · intro K t
    change ‖(p t).val.2.2.1 * (hpPositivePrefixSum K (p t) / (K : ℝ))‖ ≤
      |(p t).val.2.2.1| * Real.sqrt (p t).val.2.2.2
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_hpPositivePrefixSum_div_le K (p t)) (abs_nonneg _)
  · intro t
    change Tendsto (fun K : ℕ => (p t).val.2.2.1 * (hpPositivePrefixSum K (p t) / (K : ℝ)))
      atTop (𝓝 0)
    simpa only [mul_zero] using (tendsto_hpPositivePrefixSum_div (p t)).const_mul (p t).val.2.2.1

/-- The right hand side of (74), before division by the prefix length. -/
def hpSquareMassUpperBound (sRe : ℝ) (p : Path Upsilon) (MG : ℝ) (K : ℕ) (T : Time) : ℝ :=
  hpPositivePrefixSquareSum K (p T) / 4 - MG +
    (sRe + 1 / 2) * timeIntegral (fun t => hpPositivePrefixSquareSum K (p t)) T +
    timeIntegral (fun t => hpPositivePrefixSum K (p t) ^ 2) T / 2 -
    timeIntegral (fun t => (p t).val.2.2.1 * hpPositivePrefixSum K (p t)) T

private theorem tendsto_hpSquareMassUpperBound_div (sRe : ℝ) (p : Path Upsilon)
    (MG : ℕ → ℝ) (T : Time) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hMG : Tendsto (fun n => MG (N n) / (N n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => hpSquareMassUpperBound sRe p (MG (N n)) (N n) T / (N n : ℝ))
      atTop (𝓝 0) := by
  have h :=
    ((((((tendsto_hpPositivePrefixSquareSum_div (p T)).comp hN).div_const 4).sub hMG).add
      (((tendsto_timeIntegral_hpPositivePrefixSquareSum_div p T).comp hN).const_mul (sRe + 1 / 2))).add
      (((tendsto_timeIntegral_hpPositivePrefixSum_sq_div p T).comp hN).div_const 2)).sub
      ((tendsto_timeIntegral_hpTrace_mul_prefix_div p T).comp hN)
  simp only [zero_div, sub_zero, mul_zero, add_zero] at h
  apply h.congr
  intro n
  unfold hpSquareMassUpperBound
  simp only [Function.comp_apply]
  ring

theorem hpSquareMass_timeIntegral_nonneg (p : Path Upsilon) (T : Time) :
    0 ≤ timeIntegral (fun t => hpSquareMassExcess (p t)) T :=
  intervalIntegral.integral_nonneg T.coe_nonneg (fun t _ => hpSquareMassExcess_nonneg (p t.toNNReal))

/-- A subsequence of growing prefix sizes suffices for (74). This
allows the martingale term to be given by convergence in probability. -/
theorem hpSquareMass_timeIntegral_eq_zero_of_bound_along (sRe : ℝ)
    (p : Path Upsilon) (MG : ℕ → ℝ) (T : Time)
    (hBound : ∀ᶠ K : ℕ in atTop,
      (K : ℝ) * timeIntegral (fun t => hpSquareMassExcess (p t)) T ≤
        hpSquareMassUpperBound sRe p (MG K) K T)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hMG : Tendsto (fun n => MG (N n) / (N n : ℝ)) atTop (𝓝 0)) :
    timeIntegral (fun t => hpSquareMassExcess (p t)) T = 0 := by
  apply le_antisymm _ (hpSquareMass_timeIntegral_nonneg p T)
  refine ge_of_tendsto (tendsto_hpSquareMassUpperBound_div sRe p MG T hN hMG) ?_
  filter_upwards [hN.eventually hBound, hN.eventually (eventually_ge_atTop (1 : ℕ))] with n hn hnpos
  exact (le_div_iff₀ (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hnpos))).mpr
    (by simpa only [mul_comm] using hn)

/-- Once (74) holds and its normalized martingale term tends to zero,
the integrated excess square mass is zero on this interval. -/
theorem hpSquareMass_timeIntegral_eq_zero_of_bound (sRe : ℝ)
    (p : Path Upsilon) (MG : ℕ → ℝ) (T : Time)
    (hBound : ∀ᶠ K : ℕ in atTop,
      (K : ℝ) * timeIntegral (fun t => hpSquareMassExcess (p t)) T ≤
        hpSquareMassUpperBound sRe p (MG K) K T)
    (hMG : Tendsto (fun K : ℕ => MG K / (K : ℝ)) atTop (𝓝 0)) :
    timeIntegral (fun t => hpSquareMassExcess (p t)) T = 0 :=
  hpSquareMass_timeIntegral_eq_zero_of_bound_along sRe p MG T hBound tendsto_id hMG

theorem intervalIntegrable_hpSquareMassExcess (p : Path Upsilon) (T : Time) :
    IntervalIntegrable (fun r : ℝ => hpSquareMassExcess (p r.toNNReal)) volume 0 (T : ℝ) := by
  have hm : Measurable (fun r : ℝ => hpSquareMassExcess (p r.toNNReal)) :=
    measurable_hpSquareMassExcess.comp (p.continuous.comp continuous_real_toNNReal).measurable
  apply ((continuous_hpDelta.comp (p.continuous.comp continuous_real_toNNReal)).intervalIntegrable
    0 (T : ℝ)).mono_fun' hm.aestronglyMeasurable
  exact Eventually.of_forall fun r => by
    change ‖hpSquareMassExcess (p r.toNNReal)‖ ≤ (p r.toNNReal).val.2.2.2
    rw [Real.norm_of_nonneg (hpSquareMassExcess_nonneg _)]
    exact hpSquareMassExcess_le _

theorem monotone_timeIntegral_hpSquareMassExcess (p : Path Upsilon) :
    Monotone (timeIntegral fun t => hpSquareMassExcess (p t)) := by
  intro S T hST
  exact intervalIntegral.integral_mono_interval le_rfl S.coe_nonneg (NNReal.coe_le_coe.mpr hST)
    (Eventually.of_forall fun r => hpSquareMassExcess_nonneg (p r.toNNReal))
    (intervalIntegrable_hpSquareMassExcess p T)

/-- Zero integral removes the excess Lebesgue-almost everywhere in (70).
This uses the nonnegative integrable excess. -/
theorem hpSquareMass_ae_exact_of_timeIntegral_eq_zero (p : Path Upsilon) (T : Time)
    (h : timeIntegral (fun t => hpSquareMassExcess (p t)) T = 0) :
    ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)),
      (p r.toNNReal).val.2.2.2 = sumSquares (p r.toNNReal).val :=
  ((intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae T.coe_nonneg
    (Eventually.of_forall fun _ => hpSquareMassExcess_nonneg _)
    (intervalIntegrable_hpSquareMassExcess p T)).mp h).mono (fun _ hr => sub_eq_zero.mp hr)

end GLNSpde
