import ISDE.HuaPickrellEquilibriumDefinition
import ISDE.Intertwiners.HuaPickrellBoundary
import OrbitalBeta.Foundations.OVPointConfiguration
import OrbitalBeta.Foundations.WeightedTraceExponential
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! The principal-value argument in Qiu, arXiv:1410.1167v1, Theorem 2.3.
The probabilistic step uses the uniform finite small-window square estimate
and almost-sure Olshanski–Vershik convergence on the coherent corner law. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology ProbabilityTheory BigOperators

namespace ISDE

/-- Fatou transfers a square estimate through an almost-sure limit.
The measure can be the restriction to the localization in Qiu's equation (34). -/
private theorem lintegral_sq_le_of_ae_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {F : ℕ → Ω → ℝ} {f : Ω → ℝ} {C : ℕ → ℝ≥0∞} {c : ℝ≥0∞}
    (hF : ∀ n, AEMeasurable (F n) μ)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => F n ω) atTop (𝓝 (f ω)))
    (hbound : ∀ n, (∫⁻ ω, ENNReal.ofReal (F n ω ^ 2) ∂μ) ≤ C n)
    (hC : Tendsto C atTop (𝓝 c)) :
    (∫⁻ ω, ENNReal.ofReal (f ω ^ 2) ∂μ) ≤ c := by
  have hEq : (fun ω => ENNReal.ofReal (f ω ^ 2)) =ᵐ[μ]
      fun ω => liminf (fun n => ENNReal.ofReal (F n ω ^ 2)) atTop := by
    filter_upwards [hlim] with ω h
    exact ((ENNReal.continuous_ofReal.tendsto _).comp (h.pow 2)).liminf_eq.symm
  rw [lintegral_congr_ae hEq]
  exact (lintegral_liminf_le' (fun n => (hF n).pow_const 2 |>.ennreal_ofReal)).trans
    ((liminf_le_liminf (Eventually.of_forall hbound)).trans_eq hC.liminf_eq)

/-- The square estimate after equation (34), at the exact inverse-square
schedule, yields the almost-sure principal-value limit. -/
theorem ae_tendsto_of_principalValue_l2_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (F : ℕ → Ω → ℝ) (γ : Ω → ℝ) (C : ℝ)
    (hF : ∀ n, AEMeasurable (fun ω => F n ω - γ ω) μ)
    (hbound : ∀ n, (∫⁻ ω, ENNReal.ofReal ((F n ω - γ ω) ^ 2) ∂μ) ≤
      ENNReal.ofReal (C * (1 / ((n : ℝ) + 1) ^ 2))) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => F n ω) atTop (𝓝 (γ ω)) := by
  let ε (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hε (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
  let E (k n : ℕ) : Set Ω := {ω | ε k ≤ |F n ω - γ ω|}
  have hmeasure k n :
      μ (E k n) ≤ ENNReal.ofReal ((C / (ε k) ^ 2) * (1 / ((n : ℝ) + 1) ^ 2)) := by
    have he : 0 < (ε k) ^ 2 := by positivity
    calc
      μ (E k n) ≤ μ {ω | ENNReal.ofReal ((ε k) ^ 2) ≤
          ENNReal.ofReal ((F n ω - γ ω) ^ 2)} := by
        apply measure_mono
        intro ω hω
        have h : ε k ≤ |F n ω - γ ω| := hω
        exact ENNReal.ofReal_le_ofReal (by
          rw [← sq_abs (F n ω - γ ω)]
          exact pow_le_pow_left₀ (hε k).le h 2)
      _ ≤ (∫⁻ ω, ENNReal.ofReal ((F n ω - γ ω) ^ 2) ∂μ) /
          ENNReal.ofReal ((ε k) ^ 2) :=
        meas_ge_le_lintegral_div ((hF n).pow_const 2 |>.ennreal_ofReal)
          (ENNReal.ofReal_ne_zero_iff.mpr he) ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (C * (1 / ((n : ℝ) + 1) ^ 2)) /
          ENNReal.ofReal ((ε k) ^ 2) :=
        ENNReal.div_le_div (hbound n) le_rfl
      _ = _ := by rw [← ENNReal.ofReal_div_of_pos he]; congr 1; ring
  have hs : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
    simpa using ((summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))))
  have hSum (k : ℕ) : (∑' n, μ (E k n)) ≠ ∞ :=
    ne_top_of_le_ne_top (hs.mul_left (C / (ε k) ^ 2)).tsum_ofReal_ne_top
      (ENNReal.tsum_le_tsum (hmeasure k))
  have hAE : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ᶠ n in atTop, ω ∉ E k n :=
    ae_all_iff.mpr fun k => ae_eventually_notMem (hSum k)
  filter_upwards [hAE] with ω hω
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  have ht : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds hδ)).exists
  filter_upwards [hω k] with n hn
  rw [Real.dist_eq]
  exact (lt_of_not_ge (show ¬ ε k ≤ |F n ω - γ ω| from hn)).trans hk

open OrbitalBeta.Draft OrbitalBeta.Foundations

private noncomputable def traceWindowTest (r R : ℝ) (x : ℝ) : ℝ :=
  if r < |x| ∧ |x| < R then x else 0

/-- The signed trace of normalized finite row points with absolute value in
the open window `(r, R)`. The rank is `n+1`. -/
noncomputable def huaPickrellFiniteClippedTrace (r R : ℝ) {n : ℕ} (b : Row (n + 1)) : ℝ :=
  ∑ i : Fin (n + 1), traceWindowTest r R (b.val i / (n + 1 : ℕ))

/-- The same open window on a boundary configuration. Both sums are finite
for positive lower cutoff and keep the signs of the points. -/
noncomputable def huaPickrellClippedTrace (r R : ℝ) (w : Omega) : ℝ :=
  (∑' k, traceWindowTest r R (w.alphaPlus k)) +
    ∑' k, traceWindowTest r R (-w.alphaMinus k)

/-- The finite normalized trace contributed by points of magnitude at most
`r`. This is the difference of traces in Qiu's Lemma 2.7 for `0 < r < R`. -/
noncomputable def huaPickrellFiniteSmallWindow (r : ℝ) {n : ℕ} (b : Row (n + 1)) : ℝ :=
  ∑ i : Fin (n + 1), if |b.val i / (n + 1 : ℕ)| ≤ r then b.val i / (n + 1 : ℕ) else 0

theorem measurable_huaPickrellFiniteSmallWindow (r : ℝ) (n : ℕ) :
    Measurable (huaPickrellFiniteSmallWindow r : Row (n + 1) → ℝ) := by
  unfold huaPickrellFiniteSmallWindow
  refine Finset.measurable_sum _ fun i _ => ?_
  have hm : Measurable (fun b : Row (n + 1) => b.val i / (n + 1 : ℕ)) :=
    ((measurable_pi_apply i).comp measurable_subtype_coe).div_const _
  exact Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hm) measurable_const) hm measurable_const

/-- The exact finite difference in Qiu's Lemma 2.7. The zero terms have
no effect on the trace below the outer radius. -/
theorem huaPickrellFiniteSmallWindow_eq_clippedDiff {r R : ℝ} {n : ℕ}
    (hrR : r < R) (b : Row (n + 1)) :
    huaPickrellFiniteSmallWindow r b =
      huaPickrellFiniteClippedTrace 0 R b - huaPickrellFiniteClippedTrace r R b := by
  unfold huaPickrellFiniteSmallWindow huaPickrellFiniteClippedTrace
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let x : ℝ := b.val i / (n + 1 : ℕ)
  change (if |x| ≤ r then x else 0) = traceWindowTest 0 R x - traceWindowTest r R x
  by_cases hx : x = 0
  · simp [traceWindowTest, hx]
  have h₀ : 0 < |x| := abs_pos.mpr hx
  by_cases hlower : |x| ≤ r
  · simp [traceWindowTest, hlower, h₀, hlower.trans_lt hrR, not_lt_of_ge hlower]
  · by_cases hupper : |x| < R <;>
      simp [traceWindowTest, hlower, h₀, hupper, lt_of_not_ge hlower]

private theorem traceWindowTest_zero {r R x : ℝ} (h : |x| < r) :
    traceWindowTest r R x = 0 := by
  simp [traceWindowTest, not_lt_of_gt h]

private theorem tendsto_traceWindowTest {u : ℕ → ℝ} {x r R : ℝ}
    (hu : Tendsto u atTop (𝓝 x)) (hr : |x| ≠ r) (hR : |x| ≠ R) :
    Tendsto (fun n => traceWindowTest r R (u n)) atTop (𝓝 (traceWindowTest r R x)) := by
  have hlower : ∀ᶠ n in atTop, (r < |u n|) = (r < |x|) := by
    rcases lt_or_gt_of_ne hr with h | h
    · filter_upwards [hu.abs.eventually (gt_mem_nhds h)] with n hn
      exact propext (iff_of_false (not_lt_of_gt hn) (not_lt_of_gt h))
    · filter_upwards [hu.abs.eventually (lt_mem_nhds h)] with n hn
      exact propext (iff_of_true hn h)
  have hupper : ∀ᶠ n in atTop, (|u n| < R) = (|x| < R) := by
    rcases lt_or_gt_of_ne hR with h | h
    · filter_upwards [hu.abs.eventually (gt_mem_nhds h)] with n hn
      exact propext (iff_of_true hn h)
    · filter_upwards [hu.abs.eventually (lt_mem_nhds h)] with n hn
      exact propext (iff_of_false (not_lt_of_gt hn) (not_lt_of_gt h))
  by_cases hx : r < |x| ∧ |x| < R
  · rw [traceWindowTest, ite_eq_left hx]
    apply hu.congr'
    filter_upwards [hlower, hupper] with n hl hh
    simp [traceWindowTest, hl, hh, hx]
  · rw [traceWindowTest, ite_eq_right hx]
    apply tendsto_const_nhds.congr'
    filter_upwards [hlower, hupper] with n hl hh
    simp [traceWindowTest, hl, hh, hx]

/-- A sharp window has the same finite-head proof as the continuous O-V
point tests, with convergence needed only at the actual limiting labels. -/
private theorem tendsto_sum_range_of_label_limits
    {u : ℕ → ℕ → ℝ} {v : ℕ → ℝ}
    (hu : ∀ n k, 0 ≤ u n k) (hanti : ∀ n, Antitone (u n))
    (hv : ∀ k, 0 ≤ v k) (hvanti : Antitone v)
    (hvzero : Tendsto v atTop (𝓝 0))
    (hpoint : ∀ k, Tendsto (fun n => u n k) atTop (𝓝 (v k)))
    (f : ℝ → ℝ)
    (hTest : ∀ k, Tendsto (fun n => f (u n k)) atTop (𝓝 (f (v k))))
    {r : ℝ} (hr : 0 < r) (hzero : ∀ x, |x| < r → f x = 0) :
    Tendsto (fun n => ∑ k ∈ Finset.range (n + 1), f (u n k)) atTop
      (𝓝 (∑' k, f (v k))) := by
  obtain ⟨K, hK, htail⟩ := exists_uniform_small_ordered_tail hu hanti hv hvanti hvzero hpoint r hr
  rw [tsum_eq_sum (s := Finset.range K) (fun k hk =>
    hzero _ (hK k (Nat.le_of_not_lt (by simpa only [Finset.mem_range] using hk))))]
  have hhead : Tendsto (fun n => ∑ k ∈ Finset.range K, f (u n k)) atTop
      (𝓝 (∑ k ∈ Finset.range K, f (v k))) :=
    tendsto_finsetSum _ (fun k _ => hTest k)
  apply hhead.congr'
  filter_upwards [htail, eventually_ge_atTop K] with n hn hKn
  apply Finset.sum_subset (Finset.range_mono (show K ≤ n + 1 by omega))
  intro k _ hk
  exact hzero _ (hn k (Nat.le_of_not_lt (by simpa only [Finset.mem_range] using hk)))

/-- The pointwise part of Qiu's Lemma 2.6. The sharp finite clipped trace
converges whenever the O-V limit has no label exactly at either endpoint. -/
theorem tendsto_huaPickrellFiniteClippedTrace_of_ovLimit {a : Array} {w : Omega}
    (h : OVLimit a w) {r R : ℝ} (hr : 0 < r)
    (hp : ∀ k, w.alphaPlus k ≠ r ∧ w.alphaPlus k ≠ R)
    (hm : ∀ k, w.alphaMinus k ≠ r ∧ w.alphaMinus k ≠ R) :
    Tendsto (fun n => huaPickrellFiniteClippedTrace r R (a n)) atTop
      (𝓝 (huaPickrellClippedTrace r R w)) := by
  have hplus := tendsto_sum_range_of_label_limits (alphaPlusAt_nonneg a) (alphaPlusAt_antitone a)
    w.plus_nonneg w.plus_antitone
    (tendsto_zero_of_nonneg_square_summable w.plus_nonneg w.plus_sq_summable)
    h.1 (traceWindowTest r R) (fun k => tendsto_traceWindowTest (h.1 k)
      (by simpa only [abs_of_nonneg (w.plus_nonneg k)] using (hp k).1)
      (by simpa only [abs_of_nonneg (w.plus_nonneg k)] using (hp k).2))
    hr (fun _ hx => traceWindowTest_zero hx)
  have hminus := tendsto_sum_range_of_label_limits (alphaMinusAt_nonneg a) (alphaMinusAt_antitone a)
    w.minus_nonneg w.minus_antitone
    (tendsto_zero_of_nonneg_square_summable w.minus_nonneg w.minus_sq_summable)
    h.2.1 (fun x => traceWindowTest r R (-x))
    (fun k => tendsto_traceWindowTest (h.2.1 k).neg
      (by simpa only [abs_neg, abs_of_nonneg (w.minus_nonneg k)] using (hm k).1)
      (by simpa only [abs_neg, abs_of_nonneg (w.minus_nonneg k)] using (hm k).2))
    hr (fun _ hx => traceWindowTest_zero (by simpa only [abs_neg] using hx))
  have hzero : traceWindowTest r R 0 = 0 := traceWindowTest_zero (by simpa using hr)
  simpa only [huaPickrellFiniteClippedTrace, huaPickrellClippedTrace,
    sum_normalized_test_eq_alphaAt a _ (traceWindowTest r R) hzero] using hplus.add hminus

private theorem eventually_abs_normalized_rowEntry_lt {a : Array} {w : Omega}
    (h : OVLimit a w) {R : ℝ} (hp : w.alphaPlus 0 < R) (hm : w.alphaMinus 0 < R) :
    ∀ᶠ (n : ℕ) in atTop, ∀ i : Fin (n + 1), |(a n).val i / (n + 1 : ℕ)| < R := by
  filter_upwards [(h.1 0).eventually (gt_mem_nhds hp), (h.2.1 0).eventually (gt_mem_nhds hm)]
    with n hpn hmn i
  exact (abs_normalized_rowEntry_le_endpoints a n i).trans_lt (max_lt hpn hmn)

private theorem huaPickrellFiniteSmallWindow_eq_trace_sub {a : Array} {n : ℕ} {r R : ℝ}
    (hR : ∀ i : Fin (n + 1), |(a n).val i / (n + 1 : ℕ)| < R) :
    huaPickrellFiniteSmallWindow r (a n) =
      gamma1At a n - huaPickrellFiniteClippedTrace r R (a n) := by
  unfold huaPickrellFiniteSmallWindow gamma1At rowSum huaPickrellFiniteClippedTrace
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let x : ℝ := (a n).val i / (n + 1 : ℕ)
  have hx : |x| < R := hR i
  change (if |x| ≤ r then x else 0) = x - traceWindowTest r R x
  by_cases hi : |x| ≤ r
  · simp [hi, traceWindowTest, not_lt_of_ge hi]
  · simp [hi, traceWindowTest, lt_of_not_ge hi, hx]

theorem measurable_huaPickrellPrincipalValueCutoff (r : ℝ) :
    Measurable (huaPickrellPrincipalValueCutoff r) := by
  unfold huaPickrellPrincipalValueCutoff
  apply Measurable.sub
  · apply Measurable.tsum
    intro i
    exact Measurable.ite (measurableSet_lt measurable_const (measurable_alphaPlus_eval i))
      (measurable_alphaPlus_eval i) measurable_const
  · apply Measurable.tsum
    intro i
    exact Measurable.ite (measurableSet_lt measurable_const (measurable_alphaMinus_eval i))
      (measurable_alphaMinus_eval i) measurable_const

theorem measurableSet_huaPickrellPrincipalValueExact :
    MeasurableSet {w | HuaPickrellPrincipalValueExact w} :=
  measurableSet_tendsto_fun
    (fun m => measurable_huaPickrellPrincipalValueCutoff (huaPickrellPrincipalValueRadius m))
    measurable_gamma1

/-- On a localization with both extreme sizes below `R`, outer clipping
does not change the strict principal-value cutoff. -/
theorem huaPickrellClippedTrace_eq_cutoff (r : ℝ) {R : ℝ} {w : Omega}
    (hp : w.alphaPlus 0 < R) (hm : w.alphaMinus 0 < R) :
    huaPickrellClippedTrace r R w = huaPickrellPrincipalValueCutoff r w := by
  have hp' (k : ℕ) : w.alphaPlus k < R := (w.plus_antitone (Nat.zero_le k)).trans_lt hp
  have hm' (k : ℕ) : w.alphaMinus k < R := (w.minus_antitone (Nat.zero_le k)).trans_lt hm
  have hPlus (k : ℕ) :
      traceWindowTest r R (w.alphaPlus k) =
        if r < w.alphaPlus k then w.alphaPlus k else 0 := by
    simp [traceWindowTest, abs_of_nonneg (w.plus_nonneg k), hp' k]
  have hMinus (k : ℕ) :
      traceWindowTest r R (-w.alphaMinus k) =
        -(if r < w.alphaMinus k then w.alphaMinus k else 0) := by
    by_cases h : r < w.alphaMinus k <;>
      simp [traceWindowTest, abs_of_nonneg (w.minus_nonneg k), hm' k, h]
  simp only [huaPickrellClippedTrace, huaPickrellPrincipalValueCutoff, hPlus, hMinus,
    tsum_neg, sub_eq_add_neg]

/-- The strict cutoff along a sequence approaching its positive threshold
from the right is eventually exact. Labels equal to the threshold stay excluded. -/
private theorem eventuallyEq_cutoffSum_of_tendsto_right {u q : ℕ → ℝ} {r : ℝ}
    (hu : Tendsto u atTop (𝓝 0)) (hr : 0 < r)
    (hq : Tendsto q atTop (𝓝 r)) (hqr : ∀ m, r ≤ q m) :
    (fun m => ∑' k, if q m < u k then u k else 0) =ᶠ[atTop]
      fun _ => ∑' k, if r < u k then u k else 0 := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hu.eventually (gt_mem_nhds hr))
  have hhead : ∀ᶠ m in atTop, ∀ k ∈ Finset.range K,
      (if q m < u k then u k else 0) = (if r < u k then u k else 0) := by
    apply (eventually_all_finset _).mpr
    intro k _
    by_cases hk : r < u k
    · filter_upwards [hq.eventually (gt_mem_nhds hk)] with m hm
      simp [hk, hm]
    · exact Eventually.of_forall fun m => by
        have hmk : ¬ q m < u k := not_lt_of_ge ((le_of_not_gt hk).trans (hqr m))
        simp [hmk, hk]
  filter_upwards [hhead] with m hm
  apply tsum_congr
  intro k
  by_cases hk : k ∈ Finset.range K
  · exact hm k hk
  · have hk' : u k < r := hK k (Nat.le_of_not_lt (by simpa using hk))
    simp [not_lt_of_ge hk'.le, not_lt_of_ge (hk'.le.trans (hqr m))]

private theorem tendsto_cutoff_of_right {q : ℕ → ℝ} {r : ℝ}
    (hr : 0 < r) (hq : Tendsto q atTop (𝓝 r)) (hqr : ∀ m, r ≤ q m) (w : Omega) :
    Tendsto (fun m => huaPickrellPrincipalValueCutoff (q m) w) atTop
      (𝓝 (huaPickrellPrincipalValueCutoff r w)) := by
  have hp := eventuallyEq_cutoffSum_of_tendsto_right
    (tendsto_zero_of_nonneg_square_summable w.plus_nonneg w.plus_sq_summable) hr hq hqr
  have hm := eventuallyEq_cutoffSum_of_tendsto_right
    (tendsto_zero_of_nonneg_square_summable w.minus_nonneg w.minus_sq_summable) hr hq hqr
  exact tendsto_const_nhds.congr' (hp.sub hm).symm

private theorem exists_atomFree_cutoffs (μ : Measure Omega) [IsFiniteMeasure μ]
    {r : ℝ} (hr : r < 1) :
    ∃ q : ℕ → ℝ, Tendsto q atTop (𝓝 r) ∧
      ∀ m, r < q m ∧ q m < 1 ∧
        ∀ᵐ w ∂μ, ∀ k, w.alphaPlus k ≠ q m ∧ w.alphaMinus k ≠ q m := by
  let plusAtoms (k : ℕ) : Set ℝ := {z | 0 < μ {w | w.alphaPlus k = z}}
  let minusAtoms (k : ℕ) : Set ℝ := {z | 0 < μ {w | w.alphaMinus k = z}}
  let bad : Set ℝ := (⋃ k, plusAtoms k) ∪ ⋃ k, minusAtoms k
  have hc : bad.Countable := (Set.countable_iUnion fun k =>
    Measure.countable_meas_level_set_pos (μ := μ) (measurable_alphaPlus_eval k)).union
      (Set.countable_iUnion fun k =>
        Measure.countable_meas_level_set_pos (μ := μ) (measurable_alphaMinus_eval k))
  have hex (m : ℕ) : ∃ z, z ∉ bad ∧ r < z ∧ z < min 1 (r + 1 / ((m : ℝ) + 1)) := by
    let b := min 1 (r + 1 / ((m : ℝ) + 1))
    have hb : r < b := lt_min hr (lt_add_of_pos_right _ (by positivity))
    have hvol : 0 < volume (Ioo r b \ bad) := by
      rw [measure_sdiff_null (hc.measure_zero volume), Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hb)
    obtain ⟨z, hz, hzb⟩ := nonempty_of_measure_ne_zero hvol.ne'
    exact ⟨z, hzb, hz.1, hz.2⟩
  choose q hq using hex
  refine ⟨q, ?_, fun m => ⟨(hq m).2.1, (hq m).2.2.trans_le (min_le_left _ _), ?_⟩⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)]
      with m hm
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (hq m).2.1)]
    have hz := (hq m).2.2.trans_le (min_le_right _ _)
    linarith
  · apply ae_all_iff.mpr
    intro k
    have hp : ¬ 0 < μ {w | w.alphaPlus k = q m} := fun h =>
      (hq m).1 (Or.inl (mem_iUnion.mpr ⟨k, h⟩))
    have hm : ¬ 0 < μ {w | w.alphaMinus k = q m} := fun h =>
      (hq m).1 (Or.inr (mem_iUnion.mpr ⟨k, h⟩))
    have hp₀ : μ {w | w.alphaPlus k = q m} = 0 := le_antisymm (le_of_not_gt hp) bot_le
    have hm₀ : μ {w | w.alphaMinus k = q m} = 0 := le_antisymm (le_of_not_gt hm) bot_le
    exact (ae_iff.mpr (by simpa only [not_not] using hp₀)).and
      (ae_iff.mpr (by simpa only [not_not] using hm₀))

private theorem measurableSet_principalValueRegion (R : ℝ) :
    MeasurableSet {w : Omega | w.alphaPlus 0 < R ∧ w.alphaMinus 0 < R} :=
  (measurableSet_lt (measurable_alphaPlus_eval 0) measurable_const).inter
    (measurableSet_lt (measurable_alphaMinus_eval 0) measurable_const)

private theorem map_row_unitaryOrbitalBoundary_mix (ν : ProbabilityMeasure Omega) (n : ℕ) :
    (unitaryOrbitalBoundary.mix ν : Measure Array).map (fun a => a n) =
      boundaryDACorner n ∘ₘ (ν : Measure Omega) := by
  ext U hU
  rw [Measure.map_apply (measurable_pi_apply n) hU, Measure.bind_apply hU (Kernel.aemeasurable _),
    (unitaryOrbitalBoundary.mixture.2.1 ν).2 _ ((measurable_pi_apply n) hU)]
  apply lintegral_congr
  intro w
  rw [boundaryDACorner_apply, Measure.map_apply (measurable_pi_apply n) hU]

/-- The projected square estimate after Qiu's equation (34), on the
localization where both extreme boundary points are below `R`.
The input is the uniform square estimate for the actual finite small window.
Approaching from above removes the need for an atomlessness premise
at the prescribed lower cutoff. -/
theorem lintegral_huaPickrellPrincipalValueError_le_of_corner_smallWindowL2
    (ν : ProbabilityMeasure Omega) (C : ℝ)
    (hbound : ∀ r : ℝ, 0 < r → r < 1 → ∀ n : ℕ,
      (∫⁻ b, ENNReal.ofReal ((huaPickrellFiniteSmallWindow r b) ^ 2)
        ∂(boundaryDACorner n ∘ₘ (ν : Measure Omega))) ≤ ENNReal.ofReal (C * r))
    (R : ℝ) {r : ℝ} (hr : 0 < r) (hr₂ : r < 1) :
    (∫⁻ w in {w : Omega | w.alphaPlus 0 < R ∧ w.alphaMinus 0 < R},
      ENNReal.ofReal ((w.gamma1 - huaPickrellPrincipalValueCutoff r w) ^ 2)
      ∂(ν : Measure Omega)) ≤ ENNReal.ofReal (C * r) := by
  let P : Measure Array := unitaryOrbitalBoundary.mix ν
  let W := unitaryOrbitalBoundary.recovery.choose
  let A : Set Omega := {w | w.alphaPlus 0 < R ∧ w.alphaMinus 0 < R}
  have hA : MeasurableSet A := measurableSet_principalValueRegion R
  let Q := P.restrict (W ⁻¹' A)
  have hW : Measurable W := unitaryOrbitalBoundary.recovery.choose_spec.1
  have hRec : (∀ᵐ a ∂P, OVLimit a (W a)) ∧ P.map W = (ν : Measure Omega) :=
    unitaryOrbitalBoundary.recovery.choose_spec.2.2 ν
  have hMapQ : Q.map W = (ν : Measure Omega).restrict A := by
    change (P.restrict (W ⁻¹' A)).map W = _
    rw [← Measure.restrict_map hW hA, hRec.2]
  have hSmall (q : ℝ) (hq₀ : 0 < q) (hq₂ : q < 1) (n : ℕ) :
      (∫⁻ a, ENNReal.ofReal ((huaPickrellFiniteSmallWindow q (a n)) ^ 2) ∂Q) ≤
        ENNReal.ofReal (C * q) := by
    apply (lintegral_mono' (show Q ≤ P from Measure.restrict_le_self) le_rfl).trans
    rw [← lintegral_map ((measurable_huaPickrellFiniteSmallWindow q n).pow_const 2).ennreal_ofReal
      (measurable_pi_apply n), map_row_unitaryOrbitalBoundary_mix ν n]
    exact hbound q hq₀ hq₂ n
  have hGood (q : ℝ) (hq₀ : 0 < q) (hq₂ : q < 1)
      (hq : ∀ᵐ w ∂(ν : Measure Omega), ∀ k, w.alphaPlus k ≠ q ∧ w.alphaMinus k ≠ q) :
      (∫⁻ a, ENNReal.ofReal (((W a).gamma1 - huaPickrellPrincipalValueCutoff q (W a)) ^ 2) ∂Q)
        ≤ ENNReal.ofReal (C * q) := by
    have hAvoid : ∀ᵐ a ∂P, ∀ k, (W a).alphaPlus k ≠ q ∧ (W a).alphaMinus k ≠ q := by
      apply ae_of_ae_map (μ := P) (p := fun w =>
        ∀ k, w.alphaPlus k ≠ q ∧ w.alphaMinus k ≠ q) hW.aemeasurable
      rw [hRec.2]
      exact hq
    refine lintegral_sq_le_of_ae_tendsto (μ := Q)
      (F := fun n a => huaPickrellFiniteSmallWindow q (a n))
      (f := fun a => (W a).gamma1 - huaPickrellPrincipalValueCutoff q (W a))
      (C := fun _ => ENNReal.ofReal (C * q))
      (fun n => ((measurable_huaPickrellFiniteSmallWindow q n).comp
        (measurable_pi_apply n)).aemeasurable) ?_ (hSmall q hq₀ hq₂) tendsto_const_nhds
    filter_upwards [ae_restrict_of_ae hRec.1, ae_restrict_of_ae hAvoid,
      ae_restrict_mem (hW hA)] with a ha haAvoid haA
    change (W a).alphaPlus 0 < R ∧ (W a).alphaMinus 0 < R at haA
    have hp (k : ℕ) : (W a).alphaPlus k < R :=
      ((W a).plus_antitone (Nat.zero_le k)).trans_lt haA.1
    have hm (k : ℕ) : (W a).alphaMinus k < R :=
      ((W a).minus_antitone (Nat.zero_le k)).trans_lt haA.2
    have hClip := tendsto_huaPickrellFiniteClippedTrace_of_ovLimit ha hq₀
      (fun k => ⟨(haAvoid k).1, (hp k).ne⟩) (fun k => ⟨(haAvoid k).2, (hm k).ne⟩)
    rw [huaPickrellClippedTrace_eq_cutoff q haA.1 haA.2] at hClip
    exact (ha.2.2.1.sub hClip).congr'
      ((eventually_abs_normalized_rowEntry_lt ha haA.1 haA.2).mono fun _ hn =>
        (huaPickrellFiniteSmallWindow_eq_trace_sub hn).symm)
  obtain ⟨q, hq, hqgood⟩ := exists_atomFree_cutoffs (ν : Measure Omega) hr₂
  have hDiff (x : ℝ) : Measurable (fun w : Omega =>
      w.gamma1 - huaPickrellPrincipalValueCutoff x w) :=
    measurable_gamma1.sub (measurable_huaPickrellPrincipalValueCutoff x)
  change (∫⁻ w, ENNReal.ofReal ((w.gamma1 - huaPickrellPrincipalValueCutoff r w) ^ 2)
    ∂(ν : Measure Omega).restrict A) ≤ _
  rw [← hMapQ, lintegral_map ((hDiff r).pow_const 2).ennreal_ofReal hW]
  refine lintegral_sq_le_of_ae_tendsto (μ := Q)
    (F := fun m a => (W a).gamma1 - huaPickrellPrincipalValueCutoff (q m) (W a))
    (f := fun a => (W a).gamma1 - huaPickrellPrincipalValueCutoff r (W a))
    (C := fun m => ENNReal.ofReal (C * q m))
    (fun m => ((hDiff (q m)).comp hW).aemeasurable) ?_
    (fun m => hGood (q m) (hr.trans (hqgood m).1) (hqgood m).2.1 (hqgood m).2.2)
    ((ENNReal.continuous_ofReal.tendsto _).comp (hq.const_mul C))
  exact Eventually.of_forall fun a => tendsto_const_nhds.sub
    (tendsto_cutoff_of_right hr hq (fun m => (hqgood m).1.le) (W a))

/-- The uniform finite small-window estimate implies the strict
principal-value identity for the entire boundary law. The countable
outer-radius localizations exhaust the boundary. -/
theorem ae_huaPickrellPrincipalValueExact_of_corner_smallWindowL2
    (ν : ProbabilityMeasure Omega) (C : ℝ)
    (hbound : ∀ r : ℝ, 0 < r → r < 1 → ∀ n : ℕ,
      (∫⁻ b, ENNReal.ofReal ((huaPickrellFiniteSmallWindow r b) ^ 2)
        ∂(boundaryDACorner n ∘ₘ (ν : Measure Omega))) ≤ ENNReal.ofReal (C * r)) :
    ∀ᵐ w ∂(ν : Measure Omega), HuaPickrellPrincipalValueExact w := by
  have hmeas (m : ℕ) :
      Measurable (fun w => huaPickrellPrincipalValueCutoff (huaPickrellPrincipalValueRadius m) w -
        w.gamma1) :=
    (measurable_huaPickrellPrincipalValueCutoff _).sub measurable_gamma1
  have hρpos (m : ℕ) : 0 < huaPickrellPrincipalValueRadius m := by
    unfold huaPickrellPrincipalValueRadius
    positivity
  have hρlt (m : ℕ) : huaPickrellPrincipalValueRadius (m + 1) < 1 := by
    unfold huaPickrellPrincipalValueRadius
    have hb : 1 < ((m + 1 : ℕ) : ℝ) + 1 := by
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hp : 1 < (((m + 1 : ℕ) : ℝ) + 1) ^ 2 := one_lt_pow₀ hb (by decide)
    exact inv_lt_one_of_one_lt₀ hp
  have hρle (m : ℕ) : huaPickrellPrincipalValueRadius (m + 1) ≤
      1 / ((m : ℝ) + 1) ^ 2 := by
    unfold huaPickrellPrincipalValueRadius
    rw [← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    gcongr
    linarith
  have hA (k : ℕ) : ∀ᵐ w ∂(ν : Measure Omega),
      w.alphaPlus 0 < (k : ℝ) ∧ w.alphaMinus 0 < (k : ℝ) →
        HuaPickrellPrincipalValueExact w := by
    apply (ae_restrict_iff' (measurableSet_principalValueRegion (k : ℝ))).mp
    have hTail := ae_tendsto_of_principalValue_l2_bound
      (μ := (ν : Measure Omega).restrict {w | w.alphaPlus 0 < (k : ℝ) ∧ w.alphaMinus 0 < (k : ℝ)})
      (fun m => huaPickrellPrincipalValueCutoff (huaPickrellPrincipalValueRadius (m + 1)))
      Omega.gamma1 (max C 0) (fun m => (hmeas (m + 1)).aemeasurable)
      (fun m => by
        have hbound' :=
          lintegral_huaPickrellPrincipalValueError_le_of_corner_smallWindowL2 ν C hbound
            (k : ℝ) (hρpos (m + 1)) (hρlt m)
        have hle : C * huaPickrellPrincipalValueRadius (m + 1) ≤
            max C 0 * (1 / ((m : ℝ) + 1) ^ 2) :=
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (hρpos (m + 1)).le).trans
            (mul_le_mul_of_nonneg_left (hρle m) (le_max_right _ _))
        simpa only [sub_sq_comm] using hbound'.trans (ENNReal.ofReal_le_ofReal hle))
    exact hTail.mono fun w hw => (tendsto_add_atTop_iff_nat 1).mp hw
  filter_upwards [ae_all_iff.mpr hA] with w hw
  obtain ⟨k, hk⟩ := exists_nat_gt (max (w.alphaPlus 0) (w.alphaMinus 0))
  exact hw k ⟨(le_max_left _ _).trans_lt hk, (le_max_right _ _).trans_lt hk⟩

/-- Qiu's principal-value identity for the signed Hua–Pickrell equilibrium,
with the exact finite small-window square estimate as the analytic input. -/
theorem ae_huaPickrellBoundaryPrincipalValueExact_of_smallWindowL2
    (s : ℝ) (hs : (-1 / 2 : ℝ) < (s : ℂ).re) (C : ℝ)
    (hbound : ∀ r : ℝ, 0 < r → r < 1 → ∀ n : ℕ,
      (∫⁻ b, ENNReal.ofReal ((huaPickrellFiniteSmallWindow r b) ^ 2)
        ∂(huaPickrellSignedRow s hs n : Measure (Row (n + 1)))) ≤ ENNReal.ofReal (C * r)) :
    ∀ᵐ w ∂(huaPickrellBoundaryEquilibrium s hs : Measure Omega), HuaPickrellPrincipalValueExact w := by
  apply ae_huaPickrellPrincipalValueExact_of_corner_smallWindowL2 _ C
  intro r hr hr₂ n
  rw [huaPickrellBoundaryEquilibrium_marginal]
  exact hbound r hr hr₂ n

end ISDE
