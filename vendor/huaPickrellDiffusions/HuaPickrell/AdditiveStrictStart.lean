module

public import HuaPickrell.AdditiveExitClock
public import HuaPickrell.AmbientStoppedIto
public import HuaPickrell.StrictCutoffLimit
import Mathlib.Tactic

/-! Strict-start existence on the supplied Brownian basis, including uniformly separated random starts. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ENNReal Topology

namespace HuaPickrell

open LaguerreGeneral.Internal

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A joint radial and gap exit gives a probability bound with a constant generator rate
that is independent of both cutoffs. -/
theorem measure_cutoff_failure_le (s : ℂ) (D : BrownianBasis n Ω μ)
    (x : Ω → Chamber n) (ε R : ℝ) (hε : 0 < ε) (hR : 0 ≤ R)
    (X : Time → Ω → Fin n → ℝ)
    (hX : IsAmbientAdditiveSolutionFrom D (clippedParticleDrift s n ε) (fun ω => (x ω).val) X)
    (hStart : ∀ᵐ ω ∂μ, additiveRadiusSq (x ω).val ≤ R ∧
      ∀ i j : Fin n, i < j → ε ≤ (x ω).val j - (x ω).val i)
    (A : ℝ) (hA : ∀ᵐ ω ∂μ, additiveExitBarrier (x ω).val ≤ A)
    (C : ℝ) (hC : 0 ≤ C)
    (hDrift : ∀ (z : Chamber n), Strict z → ∀ (f : (Fin n → ℝ) → ℝ),
      ContDiff ℝ 2 f → f =ᶠ[𝓝 z.val] additiveExitBarrier →
      (∑ i, (vectorSecondPartial f i i z.val + additiveParticleDrift s i z *
        vectorPartial f i z.val)) ≤ C)
    (T : Time) (L : ℝ) (hL : 0 < L) (hLR : L ≤ Real.log (1 + R)) (hLε : L ≤ -Real.log ε) :
    μ {ω | ¬ ∀ t ≤ T, ∀ i j : Fin n, i < j → ε ≤ X t ω j - X t ω i} ≤
      ENNReal.ofReal ((A + (T : ℝ) * C) / L) := by
  classical
  obtain ⟨f, hf, hfs, hLoc⟩ := exists_compact_additiveExitBarrier (n := n) ε R hε hR
  let S := fun t ω => additiveExitSensor ε R (X t ω)
  let τ := boundedClosedExitTime S T
  let E := closedPrefixEvent S T
  have hSa : StronglyAdapted D.filtration S := fun t =>
    (continuous_additiveExitSensor ε R).comp_stronglyMeasurable (hX.adapted t)
  have hSc : ∀ᵐ ω ∂μ, Continuous (fun t => S t ω) :=
    hX.continuous.mono fun _ hc => (continuous_additiveExitSensor ε R).comp hc
  have hEm : MeasurableSet E := (D.filtration.le T) E (closedPrefixEvent_measurable D.filtration S hSa T)
  have hS0 : ∀ᵐ ω ∂μ, 0 ≤ S 0 ω := by
    filter_upwards [hStart, hX.initial] with ω hω hxω
    apply (additiveExitSensor_nonneg_iff ε R _).mpr
    simpa only [hxω] using hω
  have hGen : ∀ᵐ ω ∂μ, ∀ t ≤ τ ω,
      AmbientStoppedIto.generator (clippedParticleDrift s n ε) f (X t ω) ≤ C := by
    filter_upwards [hX.continuous, hS0] with ω hc h0
    intro t ht
    obtain ⟨hRad, hG⟩ := additiveExitSensor_safe_prefix ε R T ω hc h0 ht
    have hStrict : StrictMono (X t ω) := fun i j hij => sub_pos.mp (hε.trans_le (hG i j hij))
    let z : Chamber n := ⟨X t ω, hStrict.monotone⟩
    have hs : Strict z := hStrict
    change (∑ i, (vectorSecondPartial f i i z.val + clippedParticleDrift s n ε i z.val *
      vectorPartial f i z.val)) ≤ C
    simp_rw [clippedParticleDrift_agrees s _ z hG]
    exact hDrift z hs f hf (hLoc _ hRad hG)
  have hA' : ∀ᵐ ω ∂μ, f (x ω).val ≤ A := by
    filter_upwards [hStart, hA] with ω hω hAω
    exact ((hLoc _ hω.1 hω.2).self_of_nhds).trans_le hAω
  have hb (i : Fin n) : Continuous (clippedParticleDrift s n ε i) := by
    obtain ⟨_, h⟩ := clippedParticleDrift_lipschitz s hε i
    exact h.continuous
  obtain ⟨hFi, hFle⟩ := AmbientStoppedIto.ambient_stopped_expectation_le_of_initial_bound D
    (clippedParticleDrift s n ε) hb (fun ω => (x ω).val) X hX f hf hfs A hA' S hSa hSc T C hC hGen
  have hI : ∀ᵐ ω ∂μ, E.indicator (fun _ => L) ω ≤ f (X (τ ω) ω) := by
    filter_upwards [hX.continuous, hS0] with ω hc h0
    obtain ⟨hRad, hG⟩ := additiveExitSensor_safe_prefix ε R T ω hc h0 (t := τ ω) le_rfl
    have hp : StrictMono (X (τ ω) ω) := fun i j hij => sub_pos.mp (hε.trans_le (hG i j hij))
    rw [(hLoc _ hRad hG).self_of_nhds]
    by_cases hE : ω ∈ E
    · rw [indicator_of_mem hE]
      exact (le_min hLR hLε).trans (additiveExitBarrier_ge_at_contact ε R hε T ω hc h0 hE)
    · rw [indicator_of_notMem hE]
      exact additiveExitBarrier_nonneg _ hp
  have hIle := (integral_mono_ae ((integrable_const L).indicator hEm) hFi hI).trans hFle
  rw [integral_indicator_const _ hEm, smul_eq_mul] at hIle
  have hP : μ.real E ≤ (A + (T : ℝ) * C) / L := (le_div_iff₀ hL).mpr hIle
  have hsubset : ∀ᵐ ω ∂μ, ω ∈ {ω | ¬ ∀ t ≤ T, ∀ i j : Fin n,
      i < j → ε ≤ X t ω j - X t ω i} → ω ∈ E := by
    filter_upwards [hSc] with ω hc hfail
    change ¬ ∀ t ≤ T, ∀ i j : Fin n, i < j → ε ≤ X t ω j - X t ω i at hfail
    push Not at hfail
    obtain ⟨t, ht, i, j, hij, hgap⟩ := hfail
    have hneg : S t ω ≤ 0 := by
      by_contra! hpos
      exact (not_lt_of_ge (((additiveExitSensor_pos_iff ε R _).mp hpos).2 i j hij).le) hgap
    exact (closedPrefixEvent_iff S T ω hc).mpr ⟨t, ht, hneg⟩
  calc
    _ ≤ μ E := measure_mono_ae hsubset
    _ = ENNReal.ofReal (μ.real E) := (ENNReal.ofReal_toReal (measure_ne_top μ E)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hP

/-- A bounded, uniformly separated initial row gives a global strong additive solution
with strict order at every time on one full-measure event. -/
theorem exists_strictAdditiveFrom (s : ℂ) (D : BrownianBasis n Ω μ) (x : Ω → Chamber n)
    (hx : StronglyMeasurable[D.filtration 0] x) (η R₀ : ℝ) (hη : 0 < η) (hR₀ : 0 ≤ R₀)
    (hStart : ∀ᵐ ω ∂μ, additiveRadiusSq (x ω).val ≤ R₀ ∧
      ∀ i j : Fin n, i < j → η ≤ (x ω).val j - (x ω).val i) :
    ∃ Y : Time → Ω → Chamber n,
      IsAdditiveHPSolutionFrom s D x Y ∧ ∀ᵐ ω ∂μ, ∀ t : Time, Strict (Y t ω) := by
  classical
  let c := min η 1
  have hc : 0 < c := lt_min hη (by norm_num)
  have hcη : c ≤ η := min_le_left _ _
  have hc1 : c ≤ 1 := min_le_right _ _
  let ε (k : ℕ) := c * Real.exp (-((k : ℝ) + 1))
  let R (k : ℕ) := R₀ + Real.exp ((k : ℝ) + 1)
  have hε (k : ℕ) : 0 < ε k := mul_pos hc (Real.exp_pos _)
  have hεmono : Antitone ε := by
    intro j k hjk
    apply mul_le_mul_of_nonneg_left _ hc.le
    apply Real.exp_le_exp.mpr
    linarith only [show (j : ℝ) ≤ k by exact_mod_cast hjk]
  have hεη (k : ℕ) : ε k ≤ η := by
    apply le_trans _ hcη
    exact mul_le_of_le_one_right hc.le (Real.exp_le_one_iff.mpr (by linarith only [Nat.cast_nonneg (α := ℝ) k]))
  have hR (k : ℕ) : R₀ ≤ R k := le_add_of_nonneg_right (Real.exp_nonneg _)
  have hxv : StronglyMeasurable[D.filtration 0] (fun ω => (x ω).val) :=
    continuous_subtype_val.comp_stronglyMeasurable hx
  have hx2 (i : Fin n) : MemLp (fun ω => (x ω).val i) 2 μ := by
    refine (memLp_const (R₀ + 1)).mono' ?_ ?_
    · exact ((continuous_apply i).comp_stronglyMeasurable (hxv.mono (D.filtration.le 0))).aestronglyMeasurable
    · filter_upwards [hStart] with ω hw
      rw [Real.norm_eq_abs]
      linarith only [abs_coord_le_one_add_radius (x ω).val i, hw.1]
  choose X hX using fun k => exists_clippedParticleSolutionFrom s (hε k) D (fun ω => (x ω).val) hxv hx2
  obtain ⟨C, hC, hDrift⟩ := additiveExitBarrier_generator_le s n
  obtain ⟨g, hg, hgs, hgLoc⟩ := exists_compact_additiveExitBarrier (n := n) η R₀ hη hR₀
  obtain ⟨A, hA⟩ := compactSupport_continuous_bound g hg.continuous hgs
  have hA' : ∀ᵐ ω ∂μ, additiveExitBarrier (x ω).val ≤ (A : ℝ) := by
    filter_upwards [hStart] with ω hw
    rw [← (hgLoc _ hw.1 hw.2).self_of_nhds]
    exact (le_abs_self _).trans (hA _)
  apply exists_strictAdditiveFrom_of_cutoff_failure_tendsto_zero D x ε hε hεmono X hX
  intro m
  have hlimR : Tendsto (fun k : ℕ => ((A : ℝ) + (m : ℝ) * C) / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    convert (tendsto_const_div_atTop_nhds_zero_nat ((A : ℝ) + (m : ℝ) * C)).comp
      (tendsto_add_atTop_nat 1) using 1
    funext k
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
  have hlim := ENNReal.tendsto_ofReal hlimR
  rw [ENNReal.ofReal_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) ?_
  intro k
  have hStart' : ∀ᵐ ω ∂μ, additiveRadiusSq (x ω).val ≤ R k ∧
      ∀ i j : Fin n, i < j → ε k ≤ (x ω).val j - (x ω).val i :=
    hStart.mono fun _ hw => ⟨hw.1.trans (hR k), fun i j hij => (hεη k).trans (hw.2 i j hij)⟩
  have hL : 0 < (k : ℝ) + 1 := by positivity
  have hLR : (k : ℝ) + 1 ≤ Real.log (1 + R k) := by
    rw [← Real.log_exp ((k : ℝ) + 1)]
    exact Real.log_le_log (Real.exp_pos _) (by dsimp only [R]; linarith only [hR₀])
  have hLε : (k : ℝ) + 1 ≤ -Real.log (ε k) := by
    dsimp only [ε]
    rw [Real.log_mul hc.ne' (Real.exp_ne_zero _), Real.log_exp]
    linarith only [Real.log_nonpos hc.le hc1]
  exact measure_cutoff_failure_le s D x (ε k) (R k) (hε k) (hR₀.trans (hR k))
    (X k) (hX k) hStart' A hA' C hC hDrift (m : Time) _ hL hLR hLε

/-- In particular the strong additive solution exists globally at every deterministic strict start. -/
theorem exists_strictAdditive (s : ℂ) (D : BrownianBasis n Ω μ) (x : Chamber n) (hx : Strict x) :
    ∃ Y : Time → Ω → Chamber n,
      IsAdditiveHPSolution s D x Y ∧ ∀ᵐ ω ∂μ, ∀ t : Time, Strict (Y t ω) := by
  let R := additiveRadiusSq x.val + 1
  obtain ⟨η, hη, hg⟩ := exists_positive_uniform_gap x.val hx
  exact exists_strictAdditiveFrom s D (fun _ => x) stronglyMeasurable_const η R hη
    (by dsimp only [R]; linarith only [additiveRadiusSq_nonneg x.val])
    (Eventually.of_forall fun _ => ⟨(lt_add_one _).le, hg⟩)

end HuaPickrell
