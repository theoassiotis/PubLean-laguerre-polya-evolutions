module

public import LaguerreEvolution.Internal.HorizonMartingaleMaximal
public import LaguerreEvolution.Internal.GeometricProbabilityControl
public import LaguerreEvolution.Internal.ContinuousProcessLimits
public import Mathlib.Tactic

/-! A common-event maximal bound allowing a different actual filtration for
each martingale, followed by continuous-time sublinearity at linear variance. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

open LaguerreGeneral.Internal

namespace MatrixBougerol.MartingaleSublinear

set_option backward.isDefEq.respectTransparency false in
lemma ae_eventually_martingale_small_on_horizon_varying_filtration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : ℕ → Filtration ℝ≥0 mΩ)
    (M : ℕ → ℝ≥0 → Ω → ℝ) (hM : ∀ n, Martingale (M n) (ℱ n) P)
    (hc : ∀ n, ∀ᵐ ω ∂P, Continuous (fun t => M n t ω))
    (h2 : ∀ n t, MemLp (M n t) 2 P) (T : ℝ≥0) (C : ℝ) (hC : 0 ≤ C)
    (he : ∀ n t, t ≤ T → (∫ ω, M n t ω ^ 2 ∂P) ≤ C * (1 / 4 : ℝ) ^ n) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ t ≤ T, ‖M n t ω‖ ≤ (3 / 4 : ℝ) ^ n := by
  let : Nonempty (Icc (0 : ℝ≥0) T) := ⟨⟨0, le_rfl, bot_le⟩⟩
  let u₀ := TopologicalSpace.denseSeq (Icc (0 : ℝ≥0) T)
  let u := fun n => (u₀ n).val
  have hu (n) : u n ≤ T := (u₀ n).property.2
  let A := fun n => {ω | ∃ k, (3 / 4 : ℝ) ^ n ≤ ‖M n (u k) ω‖}
  have hb (n) : (3 / 4 : ℝ) ^ n * P.real (A n) ≤ Real.sqrt C * (1 / 2 : ℝ) ^ n := by
    have hm := countable_martingale_maximal_on_horizon (ℱ n) (M n) (hM n) T
      (Real.sqrt C * (1 / 2 : ℝ) ^ n)
      (fun t ht => integral_norm_le_sqrt_geometric_energy (M n t) (h2 n t) C hC n (he n t ht))
      u hu ((3 / 4 : ℝ≥0) ^ n)
    have hr := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) hm
    simpa only [A, measureReal_def, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_pow,
      NNReal.coe_div, NNReal.coe_ofNat, ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.sqrt C * (1 / 2 : ℝ) ^ n)] using hr
  have hbc := ae_eventually_notMem_of_geometric_probability A (Real.toNNReal (Real.sqrt C))
    (fun n => by simpa only [Real.coe_toNNReal _ (Real.sqrt_nonneg _)] using hb n)
  filter_upwards [hbc, ae_all_iff.mpr hc] with ω hω hcω
  filter_upwards [hω] with n hn t ht
  have hd := TopologicalSpace.denseRange_denseSeq (Icc (0 : ℝ≥0) T)
  exact hd.induction_on (p := fun s : Icc (0 : ℝ≥0) T => ‖M n s.val ω‖ ≤ (3 / 4 : ℝ) ^ n)
    (⟨t, bot_le, ht⟩ : Icc (0 : ℝ≥0) T)
    (isClosed_le ((hcω n).comp continuous_subtype_val).norm continuous_const)
    (fun k => (lt_of_not_ge (fun h => hn ⟨k, h⟩)).le)


/-- Deterministic interpolation of actual geometric horizon bounds. -/
theorem sublinear_of_geometric_horizon_bounds (f : ℝ≥0 → ℝ)
    (h : ∀ᶠ n : ℕ in atTop, ∀ t ≤ (4 : ℝ≥0)^n,
      ‖f t‖ ≤ (4 : ℝ)^n * (3/4 : ℝ)^n) :
    Tendsto (fun t : ℝ≥0 => f t / (t : ℝ)) atTop (nhds 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp h
  have hp : Tendsto (fun n : ℕ => (4 : ℝ) * (3/4 : ℝ)^n) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 3/4) (by norm_num : (3/4 : ℝ) < 1)).const_mul 4
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hp.eventually (gt_mem_nhds hε))
  let N := max N₀ N₁
  refine ⟨(4 : ℝ≥0)^N, ?_⟩
  intro t ht
  have ht1 : (1 : ℝ≥0) ≤ t := (one_le_pow₀ (by norm_num)).trans ht
  obtain ⟨n, hn, hnt⟩ := exists_nat_pow_near ht1 (by norm_num : (1 : ℝ≥0) < 4)
  have hNn : N ≤ n + 1 := by
    by_contra hbad
    have hh : n + 1 ≤ N := (Nat.lt_of_not_ge hbad).le
    have hpow : (4 : ℝ≥0)^(n+1) ≤ (4 : ℝ≥0)^N :=
      pow_le_pow_right₀ (by norm_num) hh
    exact (not_lt_of_ge (ht.trans' hpow)) hnt
  have hbound := hN₀ (n+1) ((le_max_left N₀ N₁).trans hNn) t hnt.le
  have hsmall := hN₁ (n+1) ((le_max_right N₀ N₁).trans hNn)
  have hnreal : (4 : ℝ)^n ≤ (t : ℝ) := by exact_mod_cast hn
  have htpos : (0 : ℝ) < t := by
    have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
    linarith
  have hratio : ‖f t / (t : ℝ)‖ ≤ 4 * (3/4 : ℝ)^(n+1) := by
    rw [norm_div, Real.norm_of_nonneg htpos.le, div_le_iff₀ htpos]
    have hpnonneg : 0 ≤ (3/4 : ℝ)^(n+1) := by positivity
    have hh : (4 : ℝ)^n * (4 * (3/4 : ℝ)^(n+1)) ≤ (t : ℝ) * (4 * (3/4 : ℝ)^(n+1)) :=
      mul_le_mul_of_nonneg_right hnreal (by positivity)
    rw [pow_succ] at hbound
    nlinarith only [hbound, hh]
  simpa only [dist_zero_right] using hratio.trans_lt hsmall


set_option backward.isDefEq.respectTransparency false in
/-- A continuous real martingale with at most linear second moment is almost
surely sublinear at continuous times. Every time-changed filtration used in
the proof is genuine; no full-future enlargement is used. -/
theorem martingale_sublinear_of_linear_second_moment
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (U : ℝ≥0 → Ω → ℝ) (hU : Martingale U ℱ P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => U t ω))
    (h2 : ∀ t, MemLp (U t) 2 P) (C : ℝ) (hC : 0 ≤ C)
    (he : ∀ t, (∫ ω, U t ω ^ 2 ∂P) ≤ C * (t : ℝ)) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => U t ω / (t : ℝ)) atTop (nhds 0) := by
  let c := fun n : ℕ => (4 : ℝ≥0)^n
  let 𝒢 : ℕ → Filtration ℝ≥0 mΩ := fun n =>
    { seq := fun t => ℱ (c n * t)
      mono' := fun s t hst => ℱ.mono (mul_le_mul_of_nonneg_left hst (by positivity))
      le' := fun t => ℱ.le (c n * t) }
  let M := fun n t ω => ((c n : ℝ)⁻¹) * U (c n * t) ω
  have hM n : Martingale (M n) (𝒢 n) P := by
    have hr : Martingale (fun t => U (c n * t)) (𝒢 n) P :=
      ⟨fun t => hU.stronglyAdapted (c n * t),
        fun s t hst => hU.condExp_ae_eq (mul_le_mul_of_nonneg_left hst (by positivity))⟩
    exact hr.smul _
  have hMc n : ∀ᵐ ω ∂P, Continuous (fun t => M n t ω) :=
    hc.mono fun ω h => continuous_const.mul (h.comp (continuous_const.mul continuous_id))
  have hM2 n t : MemLp (M n t) 2 P := (h2 _).const_mul _
  have hMe n t (ht : t ≤ (1 : ℝ≥0)) :
      (∫ ω, M n t ω ^ 2 ∂P) ≤ C * (1/4 : ℝ)^n := by
    have ht' : (t : ℝ) ≤ 1 := by exact_mod_cast ht
    have hcp : (0 : ℝ) < (c n : ℝ) := by dsimp [c]; positivity
    calc
      (∫ ω, M n t ω ^ 2 ∂P) = ((c n : ℝ)⁻¹)^2 * ∫ ω, U (c n*t) ω ^ 2 ∂P := by
        simp only [M, mul_pow, integral_const_mul]
      _ ≤ ((c n : ℝ)⁻¹)^2 * (C * ((c n*t : ℝ≥0) : ℝ)) :=
        mul_le_mul_of_nonneg_left (he _) (sq_nonneg _)
      _ = C * (t : ℝ) * (1/4 : ℝ)^n := by
        have hpow : (1/4 : ℝ)^n = (c n : ℝ)⁻¹ := by
          simp only [c, NNReal.coe_pow, NNReal.coe_ofNat, one_div, inv_pow]
        rw [hpow, NNReal.coe_mul]
        field_simp
      _ ≤ C * (1/4 : ℝ)^n := by nlinarith [mul_nonneg hC (pow_nonneg (by norm_num : (0:ℝ)≤1/4) n)]
  have hm := ae_eventually_martingale_small_on_horizon_varying_filtration 𝒢 M hM hMc hM2 1 C hC hMe
  filter_upwards [hm] with ω hω
  apply sublinear_of_geometric_horizon_bounds
  filter_upwards [hω] with n hn t ht
  have hcn : c n ≠ 0 := by dsimp [c]; positivity
  have hcnpos : (0 : ℝ) < (c n : ℝ) := by exact_mod_cast (pos_of_ne_zero hcn)
  have hs : t / c n ≤ 1 := (div_le_one (pos_of_ne_zero hcn)).mpr ht
  have hb := hn (t / c n) hs
  have hcanc : c n * (t / c n) = t := by rw [mul_div_cancel₀ _ hcn]
  change ‖(c n : ℝ)⁻¹ * U (c n * (t / c n)) ω‖ ≤ _ at hb
  rw [hcanc, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hcnpos.le)] at hb
  have hh := mul_le_mul_of_nonneg_left hb hcnpos.le
  have hcanc' : (c n : ℝ) * ((c n : ℝ)⁻¹ * ‖U t ω‖) = ‖U t ω‖ := by field_simp
  rw [hcanc'] at hh
  simpa only [c, NNReal.coe_pow, NNReal.coe_ofNat] using hh

end MatrixBougerol.MartingaleSublinear
