module

public import LaguerreEvolution.Internal.BrownianContinuousLimits
public import LaguerreEvolution.Internal.BrownianDyadicProbability
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

@[expose] public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal BigOperators
namespace LaguerreGeneral.Internal

/-- Index of the left dyadic endpoint at level `n`. -/
noncomputable def brownianDyadicIndex (n : ℕ) (t : ℝ≥0) : ℕ :=
  ⌊(2 : ℝ)^n * (t : ℝ)⌋₊

noncomputable def brownianDyadicLeft (n : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  brownianDyadicGrid n (brownianDyadicIndex n t)

lemma brownianDyadicGrid_coe (n j : ℕ) :
    (brownianDyadicGrid n j : ℝ) = (j : ℝ)/(2 : ℝ)^n := by
  simp [brownianDyadicGrid]

lemma brownianDyadicIndex_le (n : ℕ) (t : ℝ≥0) :
    (brownianDyadicIndex n t : ℝ) ≤ (2 : ℝ)^n * (t : ℝ) :=
  Nat.floor_le (by positivity)

lemma brownianDyadicIndex_lt (n : ℕ) (t : ℝ≥0) :
    (2 : ℝ)^n * (t : ℝ) < (brownianDyadicIndex n t : ℝ) + 1 :=
  Nat.lt_floor_add_one _

lemma brownianDyadicIndex_lt_horizon (n N : ℕ) (t : ℝ≥0) (ht : t < (N : ℝ≥0)) :
    brownianDyadicIndex n t < N*2^n := by
  apply (Nat.floor_lt (by positivity)).mpr
  have ht' : (t : ℝ) < (N : ℝ) := ht
  push_cast
  nlinarith [pow_pos (by norm_num : (0:ℝ)<2) n]

lemma brownianDyadicIndex_succ (n : ℕ) (t : ℝ≥0) :
    brownianDyadicIndex (n+1) t = 2*brownianDyadicIndex n t ∨
    brownianDyadicIndex (n+1) t = 2*brownianDyadicIndex n t+1 := by
  have h0 := brownianDyadicIndex_le n t
  have h1 := brownianDyadicIndex_lt n t
  have h2 := brownianDyadicIndex_le (n+1) t
  have h3 := brownianDyadicIndex_lt (n+1) t
  rw [pow_succ] at h2 h3
  have hlo : 2*brownianDyadicIndex n t ≤ brownianDyadicIndex (n+1) t := by
    by_contra h
    have hh : brownianDyadicIndex (n+1) t+1 ≤ 2*brownianDyadicIndex n t := by omega
    have hh' : (brownianDyadicIndex (n+1) t : ℝ)+1 ≤ 2*(brownianDyadicIndex n t : ℝ) := by exact_mod_cast hh
    nlinarith
  have hhi : brownianDyadicIndex (n+1) t ≤ 2*brownianDyadicIndex n t+1 := by
    by_contra h
    have hh : 2*brownianDyadicIndex n t+2 ≤ brownianDyadicIndex (n+1) t := by omega
    have hh' : 2*(brownianDyadicIndex n t : ℝ)+2 ≤ (brownianDyadicIndex (n+1) t : ℝ) := by exact_mod_cast hh
    nlinarith
  omega

lemma brownianDyadicGrid_double (n j : ℕ) :
    brownianDyadicGrid (n+1) (2*j) = brownianDyadicGrid n j := by
  apply NNReal.coe_injective
  simp only [brownianDyadicGrid_coe, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
  field_simp

lemma brownianDyadicLeft_le (n : ℕ) (t : ℝ≥0) : brownianDyadicLeft n t ≤ t := by
  change (brownianDyadicGrid n (brownianDyadicIndex n t) : ℝ) ≤ (t : ℝ)
  rw [brownianDyadicGrid_coe, div_le_iff₀ (by positivity)]
  simpa only [mul_comm] using brownianDyadicIndex_le n t

lemma brownianDyadicLeft_error (n : ℕ) (t : ℝ≥0) :
    dist (brownianDyadicLeft n t) t < (1/2 : ℝ)^n := by
  rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr (show (brownianDyadicLeft n t : ℝ) ≤ (t : ℝ) from brownianDyadicLeft_le n t))]
  change -((brownianDyadicGrid n (brownianDyadicIndex n t) : ℝ) - (t : ℝ)) < _
  rw [brownianDyadicGrid_coe, one_div_pow]
  apply (lt_div_iff₀ (by positivity : (0:ℝ)<2^n)).mpr
  have hh := brownianDyadicIndex_lt n t
  field_simp
  nlinarith

lemma brownianDyadicLeft_tendsto (t : ℝ≥0) :
    Tendsto (fun n => brownianDyadicLeft n t) atTop (nhds t) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun n => dist_nonneg) (fun n => (brownianDyadicLeft_error n t).le)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

lemma brownianDyadicIndex_close (n : ℕ) (s t : ℝ≥0)
    (h : dist s t < (1/2 : ℝ)^n) :
    brownianDyadicIndex n s ≤ brownianDyadicIndex n t+1 ∧
    brownianDyadicIndex n t ≤ brownianDyadicIndex n s+1 := by
  rw [NNReal.dist_eq] at h
  have hh := abs_lt.mp h
  have hs0 := brownianDyadicIndex_le n s
  have hs1 := brownianDyadicIndex_lt n s
  have ht0 := brownianDyadicIndex_le n t
  have ht1 := brownianDyadicIndex_lt n t
  have hp : (0:ℝ)<2^n := by positivity
  have hr : (1/2 : ℝ)^n * 2^n = 1 := by rw [← mul_pow]; norm_num
  constructor
  · by_contra hh'
    have hb : brownianDyadicIndex n t+2 ≤ brownianDyadicIndex n s := by omega
    have hb' : (brownianDyadicIndex n t : ℝ)+2 ≤ (brownianDyadicIndex n s : ℝ) := by exact_mod_cast hb
    nlinarith [mul_lt_mul_of_pos_left hh.2 hp]
  · by_contra hh'
    have hb : brownianDyadicIndex n s+2 ≤ brownianDyadicIndex n t := by omega
    have hb' : (brownianDyadicIndex n s : ℝ)+2 ≤ (brownianDyadicIndex n t : ℝ) := by exact_mod_cast hb
    nlinarith [mul_lt_mul_of_pos_left hh.1 hp]


/-- Left-endpoint step approximation of an arbitrary scalar path. -/
noncomputable def brownianDyadicStep (x : ℝ≥0 → ℝ) (n : ℕ) (t : ℝ≥0) : ℝ :=
  x (brownianDyadicLeft n t)

noncomputable def brownianDyadicLimit (x : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  limsup (fun n => brownianDyadicStep x n t) atTop

lemma brownianDyadicStep_succ_bound (x : ℝ≥0 → ℝ) (n N : ℕ) (t : ℝ≥0)
    (ht : t < (N : ℝ≥0)) (r : ℝ) (hr : 0 ≤ r)
    (hb : ∀ j, j < N*2^(n+1) →
      ‖x (brownianDyadicGrid (n+1) (j+1))-x (brownianDyadicGrid (n+1) j)‖ ≤ r) :
    ‖brownianDyadicStep x (n+1) t - brownianDyadicStep x n t‖ ≤ r := by
  rcases brownianDyadicIndex_succ n t with he | ho
  · simp only [brownianDyadicStep, brownianDyadicLeft, he, brownianDyadicGrid_double,
      sub_self, norm_zero]
    exact hr
  · have hj : 2*brownianDyadicIndex n t < N*2^(n+1) := by
      have hh := brownianDyadicIndex_lt_horizon (n+1) N t ht
      omega
    simpa only [brownianDyadicStep, brownianDyadicLeft, ho, brownianDyadicGrid_double]
      using hb (2*brownianDyadicIndex n t) hj

lemma brownianDyadicStep_jump_bound (x : ℝ≥0 → ℝ) (n N : ℕ) (s t : ℝ≥0)
    (hs : s < (N : ℝ≥0)) (ht : t < (N : ℝ≥0)) (r : ℝ) (hr : 0 ≤ r)
    (hb : ∀ j, j < N*2^n →
      ‖x (brownianDyadicGrid n (j+1))-x (brownianDyadicGrid n j)‖ ≤ r)
    (hst : dist s t < (1/2 : ℝ)^n) :
    dist (brownianDyadicStep x n s) (brownianDyadicStep x n t) ≤ r := by
  obtain ⟨h1,h2⟩ := brownianDyadicIndex_close n s t hst
  have hcases : brownianDyadicIndex n s = brownianDyadicIndex n t ∨
      brownianDyadicIndex n s = brownianDyadicIndex n t+1 ∨
      brownianDyadicIndex n t = brownianDyadicIndex n s+1 := by omega
  rcases hcases with he | he | he
  · simp only [brownianDyadicStep, brownianDyadicLeft, he, dist_self]
    exact hr
  · simpa only [brownianDyadicStep, brownianDyadicLeft, he, dist_eq_norm]
      using hb (brownianDyadicIndex n t) (brownianDyadicIndex_lt_horizon n N t ht)
  · rw [dist_comm]
    simpa only [brownianDyadicStep, brownianDyadicLeft, he, dist_eq_norm]
      using hb (brownianDyadicIndex n s) (brownianDyadicIndex_lt_horizon n N s hs)

lemma brownianDyadicLimit_uniformOn (x : ℝ≥0 → ℝ) (N : ℕ)
    (hb : ∀ᶠ n in atTop, ∀ j, j < N*2^n →
      ‖x (brownianDyadicGrid n (j+1))-x (brownianDyadicGrid n j)‖ ≤ (7/8 : ℝ)^n) :
    TendstoUniformlyOn (brownianDyadicStep x) (brownianDyadicLimit x) atTop
      (Iio (N : ℝ≥0)) := by
  apply brownian_step_uniform_limsup (brownianDyadicStep x) (fun n => (7/8 : ℝ)^n)
    (summable_geometric_of_norm_lt_one (by norm_num))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hb
  apply eventually_atTop.mpr
  refine ⟨n₀, fun n hn t ht => ?_⟩
  have hh := brownianDyadicStep_succ_bound x n N t ht ((7/8 : ℝ)^(n+1))
    (by positivity) (hn₀ (n+1) (by omega))
  apply hh.trans
  rw [pow_succ]
  nlinarith [pow_nonneg (by norm_num : (0:ℝ)≤7/8) n]

lemma brownianDyadicLimit_continuousOn (x : ℝ≥0 → ℝ) (N : ℕ)
    (hb : ∀ᶠ n in atTop, ∀ j, j < N*2^n →
      ‖x (brownianDyadicGrid n (j+1))-x (brownianDyadicGrid n j)‖ ≤ (7/8 : ℝ)^n) :
    ContinuousOn (brownianDyadicLimit x) (Iio (N : ℝ≥0)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply brownian_continuous_of_uniform_limit_vanishing_jumps
    (fun n (t : Iio (N : ℝ≥0)) => brownianDyadicStep x n t)
    (fun t => brownianDyadicLimit x t) (fun n => (7/8 : ℝ)^n)
    ((tendstoUniformlyOn_iff_restrict).mp (brownianDyadicLimit_uniformOn x N hb))
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  filter_upwards [hb] with n hn
  refine ⟨(1/2 : ℝ)^n, by positivity, fun s t hst => ?_⟩
  exact brownianDyadicStep_jump_bound x n N s t s.property t.property _ (by positivity)
    hn hst

lemma brownianDyadicLimit_continuous (x : ℝ≥0 → ℝ)
    (hb : ∀ N : ℕ, ∀ᶠ n in atTop, ∀ j, j < N*2^n →
      ‖x (brownianDyadicGrid n (j+1))-x (brownianDyadicGrid n j)‖ ≤ (7/8 : ℝ)^n) :
    Continuous (brownianDyadicLimit x) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨N, hN⟩ := exists_nat_gt (t : ℝ)
  have ht : t ∈ Iio (N : ℝ≥0) := hN
  exact (brownianDyadicLimit_continuousOn x N (hb N) t ht).continuousAt
    (isOpen_Iio.mem_nhds ht)

lemma brownianDyadicStep_tendsto (x : ℝ≥0 → ℝ) (t : ℝ≥0)
    (hb : ∀ N : ℕ, ∀ᶠ n in atTop, ∀ j, j < N*2^n →
      ‖x (brownianDyadicGrid n (j+1))-x (brownianDyadicGrid n j)‖ ≤ (7/8 : ℝ)^n) :
    Tendsto (fun n => brownianDyadicStep x n t) atTop (nhds (brownianDyadicLimit x t)) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (t : ℝ)
  exact (brownianDyadicLimit_uniformOn x N (hb N)).tendsto_at (show t ∈ Iio (N : ℝ≥0) from hN)

end LaguerreGeneral.Internal
