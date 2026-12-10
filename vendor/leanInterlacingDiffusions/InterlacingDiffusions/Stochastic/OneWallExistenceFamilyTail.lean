module

public import InterlacingDiffusions.Stochastic.OneWallExistenceFamily
import Mathlib.Tactic

/-! Actual first-artificial-contact tails for the produced family. The growing
wall cap cancels against the geometric artificial radius. No tail estimate or
moment conclusion is assumed in the family carrier. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- The finite coefficient/horizon constant after cancellation of the wall cap. -/
def oneWallFamilyTailConstant (Cb Cσ : ℝ≥0) (T : ℝ≥0) : ℝ :=
  let k := 32 * (Cb : ℝ)^2 * T + 128 * (Cσ : ℝ)^2
  2 + k * ((T : ℝ) + T * ((2 + k * T) * Real.exp (k * T)))

lemma oneWallFamilyTailConstant_nonneg (Cb Cσ : ℝ≥0) (T : ℝ≥0) :
    0 ≤ oneWallFamilyTailConstant Cb Cσ T := by
  unfold oneWallFamilyTailConstant
  positivity

lemma oneWallFamilyTail_radius_cancel (Cb Cσ M : ℝ≥0) (T : ℝ≥0) (n : ℕ) :
    let k := 32 * (Cb : ℝ)^2 * T + 128 * (Cσ : ℝ)^2
    (2 * (oneWallNormCap M n : ℝ)^2 + k *
      ((T : ℝ) + T * ((2 * (oneWallNormCap M n : ℝ)^2 + k * T) * Real.exp (k * T)))) /
        (oneWallArtificialUpper M n : ℝ)^2 ≤ oneWallFamilyTailConstant Cb Cσ T / (4 : ℝ)^n := by
  dsimp only
  let a : ℝ := oneWallNormCap M n
  let k : ℝ := 32 * (Cb : ℝ)^2 * T + 128 * (Cσ : ℝ)^2
  have ha : 1 ≤ a := NNReal.coe_le_coe.mpr (oneWallNormCap_ge_one M n)
  have ha0 : 0 ≤ a := le_trans (by norm_num) ha
  have ha2 : 0 ≤ a^2 - 1 := by nlinarith
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hD : 0 ≤ oneWallFamilyTailConstant Cb Cσ T := oneWallFamilyTailConstant_nonneg _ _ _
  have hcap : 2 * a^2 + k * ((T : ℝ) + T * ((2 * a^2 + k * T) * Real.exp (k * T))) ≤
      a^2 * oneWallFamilyTailConstant Cb Cσ T := by
    have hh : 0 ≤ (a^2 - 1) * k * ((T : ℝ) + k * T^2 * Real.exp (k * T)) := by positivity
    change 2 * a^2 + k * ((T : ℝ) + T * ((2 * a^2 + k * T) * Real.exp (k * T))) ≤
      a^2 * (2 + k * ((T : ℝ) + T * ((2 + k * T) * Real.exp (k * T))))
    nlinarith only [hh]
  have hR : a * (2 : ℝ)^n ≤ (oneWallArtificialUpper M n : ℝ) := by
    change a * (2 : ℝ)^n ≤ ((oneWallNormCap M n + M + 2 : ℝ≥0) : ℝ) * ((2 : ℝ≥0)^n : ℝ)
    simp only [NNReal.coe_add, NNReal.coe_ofNat]
    apply mul_le_mul_of_nonneg_right (by change a ≤ a + (M : ℝ) + 2; linarith [M.coe_nonneg]) (by positivity)
  have hRpos : (0 : ℝ) < (oneWallArtificialUpper M n : ℝ) :=
    (mul_pos (lt_of_lt_of_le (by norm_num) ha) (by positivity)).trans_le hR
  have hpow : ((2 : ℝ)^n)^2 = (4 : ℝ)^n := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have hR2 := pow_le_pow_left₀ (mul_nonneg ha0 (by positivity : (0 : ℝ) ≤ 2^n)) hR 2
  rw [mul_pow, hpow] at hR2
  apply (div_le_div_iff₀ (sq_pos_of_pos hRpos) (by positivity : (0 : ℝ) < 4^n)).mpr
  calc
    _ ≤ (a^2 * oneWallFamilyTailConstant Cb Cσ T) * (4 : ℝ)^n :=
      mul_le_mul_of_nonneg_right hcap (by positivity)
    _ = oneWallFamilyTailConstant Cb Cσ T * (a^2 * (4 : ℝ)^n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hR2 hD

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {M : ℝ≥0} {ξ : Ω → ℝ} {l : Ω → C(ℝ≥0, ℝ)}

lemma OneWallExistenceFamily.path_bound (F : OneWallExistenceFamily P B hB ℱ hBa hind σ b M ξ l)
    (hl0 : ∀ ω, ‖l ω 0‖ ≤ (M : ℝ)) (n : ℕ) (ω : Ω) (t : ℝ≥0) :
    ‖additiveReflectedPath (F.data n) t ω‖ ≤ (oneWallArtificialUpper M n : ℝ) := by
  have hL := (Reflection.globalSolution (F.data n ω)).lower_bound t
  have hU := (Reflection.globalSolution (F.data n ω)).upper_bound t
  change (F.data n ω).lower t ≤ additiveReflectedPath (F.data n) t ω at hL
  change additiveReflectedPath (F.data n) t ω ≤ (F.data n ω).upper t at hU
  rw [(F.walls n ω).1] at hL
  rw [(F.walls n ω).2] at hU
  have hcap := oneWallWallClock_frozen_bound l M hl0 n ω t
  have hAR := NNReal.coe_lt_coe.mpr (oneWallArtificialUpper_gt_cap M n)
  rw [Real.norm_eq_abs] at hcap ⊢
  apply abs_le.mpr
  constructor
  · linarith [(abs_le.mp hcap).1]
  · exact hU

/-- Actual touching of the upper wall implies an actual threshold crossing
before T when T is strictly inside the construction horizon. -/
lemma OneWallExistenceFamily.upper_hit_event_subset
    (F : OneWallExistenceFamily P B hB ℱ hBa hind σ b M ξ l)
    (n : ℕ) (T : ℝ≥0) (hT : T < (n+1 : ℝ≥0)) :
    {ω | oneWallUpperHitClock F.data M n ω ≤ T} ⊆
      {ω | ∃ t ≤ T, (oneWallArtificialUpper M n : ℝ) ≤ ‖additiveReflectedPath (F.data n) t ω‖} := by
  intro ω hω
  refine ⟨oneWallUpperHitClock F.data M n ω, hω, ?_⟩
  have hh := boundedClosedExitTime_touch
    (fun t ω => (oneWallArtificialUpper M n : ℝ) - additiveReflectedPath (F.data n) t ω)
    (n+1) ω (continuous_const.sub (Reflection.globalMap (F.data n ω)).continuous) (hω.trans_lt hT)
  change (oneWallArtificialUpper M n : ℝ) -
    additiveReflectedPath (F.data n) (oneWallUpperHitClock F.data M n ω) ω ≤ 0 at hh
  rw [Real.norm_eq_abs]
  exact (by linarith : (oneWallArtificialUpper M n : ℝ) ≤
    additiveReflectedPath (F.data n) (oneWallUpperHitClock F.data M n ω) ω).trans (le_abs_self _)

/-- Genuine inverse-square first-contact tail, with the actual derived growth
constant at the finite wall cap. -/
theorem OneWallExistenceFamily.upper_hit_probability_le
    (F : OneWallExistenceFamily P B hB ℱ hBa hind σ b M ξ l)
    (Cb Cσ : ℝ≥0) (hb : Continuous b) (hσ : Continuous σ)
    (hbg : ∀ x, ‖b x‖ ≤ (Cb : ℝ) * (1 + |x|))
    (hσg : ∀ x, ‖σ x‖ ≤ (Cσ : ℝ) * (1 + |x|))
    (hl0 : ∀ ω, ‖l ω 0‖ ≤ (M : ℝ)) (hξ0 : ∀ ω, ‖ξ ω‖ ≤ (M : ℝ))
    (n : ℕ) (T : ℝ≥0) (hT : T < (n+1 : ℝ≥0)) :
    let k := 32 * (Cb : ℝ)^2 * T + 128 * (Cσ : ℝ)^2
    P {ω | oneWallUpperHitClock F.data M n ω ≤ T} ≤
      ENNReal.ofReal ((2 * (oneWallNormCap M n : ℝ)^2 + k *
        ((T : ℝ) + T * ((2 * (oneWallNormCap M n : ℝ)^2 + k * T) * Real.exp (k * T)))) /
          (oneWallArtificialUpper M n : ℝ)^2) := by
  have hZ := reflected_prefix_input_eq b ξ (additiveReflectedPath (F.data n)) (F.integral n)
    (F.data n) (n+1) (F.equation n)
  have hcap : ∀ᵐ ω ∂P, (F.data n ω).lower 0 ≤ ξ ω ∧ |ξ ω| ≤ (oneWallNormCap M n : ℝ) ∧
      ∀ t ≤ T, |(F.data n ω).lower t| ≤ (oneWallNormCap M n : ℝ) := by
    apply Eventually.of_forall
    intro ω
    have hinit := (Reflection.globalSolution (F.data n ω)).lower_bound 0
    change (F.data n ω).lower 0 ≤ additiveReflectedPath (F.data n) 0 ω at hinit
    rw [F.initial n ω] at hinit
    refine ⟨hinit, ?_, ?_⟩
    · have hxi : |ξ ω| ≤ (M : ℝ) := by simpa only [Real.norm_eq_abs] using hξ0 ω
      exact hxi.trans (NNReal.coe_le_coe.mpr (oneWallNormCap_ge_initial M n))
    · intro t _
      rw [(F.walls n ω).1]
      simpa only [Real.norm_eq_abs] using oneWallWallClock_frozen_bound l M hl0 n ω t
  have hRpos : (0 : ℝ) < (oneWallArtificialUpper M n : ℝ) :=
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
      (NNReal.coe_le_coe.mpr (oneWallNormCap_ge_one M n))).trans
      (NNReal.coe_lt_coe.mpr (oneWallArtificialUpper_gt_cap M n))
  have hp := one_wall_globalData_prefix_exit_probability hB.toIsPreBrownianReal ℱ hBa hind
    b σ Cb Cσ (oneWallArtificialUpper M n) (oneWallNormCap M n) hb hσ hbg hσg ξ (F.data n)
    (oneWallArtificialUpper M n) (fun ω => (F.walls n ω).2) (F.path_adapted n)
    (Eventually.of_forall fun ω t => F.path_bound hl0 n ω t) (F.integral n)
    (F.integral_martingale n) (F.integral_memLp n) (F.integral_continuous n) T
    (fun t ht => F.terminal n t (ht.trans hT.le))
    (hZ.mono fun ω hω t ht => hω t (ht.trans hT.le))
    (NNReal.coe_le_coe.mpr (oneWallArtificialUpper_gt_cap M n).le) hcap
    (oneWallArtificialUpper M n) hRpos
  exact (measure_mono (F.upper_hit_event_subset n T hT)).trans hp

/-- Derived geometric tail for actual artificial-wall contact times. -/
theorem OneWallExistenceFamily.upper_hit_probability_le_geometric
    (F : OneWallExistenceFamily P B hB ℱ hBa hind σ b M ξ l)
    (Cb Cσ : ℝ≥0) (hb : Continuous b) (hσ : Continuous σ)
    (hbg : ∀ x, ‖b x‖ ≤ (Cb : ℝ) * (1 + |x|))
    (hσg : ∀ x, ‖σ x‖ ≤ (Cσ : ℝ) * (1 + |x|))
    (hl0 : ∀ ω, ‖l ω 0‖ ≤ (M : ℝ)) (hξ0 : ∀ ω, ‖ξ ω‖ ≤ (M : ℝ))
    (n : ℕ) (T : ℝ≥0) (hT : T < (n+1 : ℝ≥0)) :
    P {ω | oneWallUpperHitClock F.data M n ω ≤ T} ≤
      ENNReal.ofReal (oneWallFamilyTailConstant Cb Cσ T / (4 : ℝ)^n) :=
  (F.upper_hit_probability_le Cb Cσ hb hσ hbg hσg hl0 hξ0 n T hT).trans
    (ENNReal.ofReal_le_ofReal (oneWallFamilyTail_radius_cancel Cb Cσ M T n))

/-- Exact eventual geometric-tail interface for the independent clock-exhaustion
producer. The constant is derived from the original growth coefficients. -/
theorem OneWallExistenceFamily.upper_hit_geometric_tail
    (F : OneWallExistenceFamily P B hB ℱ hBa hind σ b M ξ l)
    (Cb Cσ : ℝ≥0) (hb : Continuous b) (hσ : Continuous σ)
    (hbg : ∀ x, ‖b x‖ ≤ (Cb : ℝ) * (1 + |x|))
    (hσg : ∀ x, ‖σ x‖ ≤ (Cσ : ℝ) * (1 + |x|))
    (hl0 : ∀ ω, ‖l ω 0‖ ≤ (M : ℝ)) (hξ0 : ∀ ω, ‖ξ ω‖ ≤ (M : ℝ)) :
    ∀ k : ℕ, ∃ C : ℝ, ∀ᶠ n in atTop,
      P {ω | oneWallUpperHitClock F.data M n ω ≤ (k : ℝ≥0)} ≤ ENNReal.ofReal (C / (4 : ℝ)^n) := by
  intro k
  refine ⟨oneWallFamilyTailConstant Cb Cσ k, ?_⟩
  filter_upwards [eventually_gt_atTop k] with n hn
  exact F.upper_hit_probability_le_geometric Cb Cσ hb hσ hbg hσg hl0 hξ0 n k
    (by exact_mod_cast Nat.lt_succ_of_lt hn)

end InterlacingDiffusions.Stochastic
