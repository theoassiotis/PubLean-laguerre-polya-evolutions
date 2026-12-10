module

public import GLNSpde.Finite.LogDoobCutoff
import LaguerreEvolution.Internal.JacobiClosedGapExit

/-! Compact localization of the logarithmic correction for a smooth weight.
The stopped prefix stays in the positive-weight region and the cutoffs exhaust
every compact prefix whose weight is strictly positive. -/

@[expose] public section

noncomputable section

open Filter GLNSpde GLNSpde.Draft InterlacingDiffusions MeasureTheory Set
open LaguerreGeneral.Internal
open scoped NNReal Topology

namespace LaguerrePolyaEvolutions

variable {n : ℕ}

/-- The continuous cutoff of the logarithmic gradient of the weight. -/
def mixedLogCutoffCorrection (v : (Fin n → ℝ) → ℝ) (k : ℕ) (z : Fin n → ℝ) (j : Fin n) : ℝ :=
  vectorPartial v j z / max (v z) (glLogCutoffFloor k)

theorem continuous_mixedLogCutoffCorrection {v : (Fin n → ℝ) → ℝ}
    (hv : ContDiff ℝ 2 v) (k : ℕ) : Continuous (mixedLogCutoffCorrection v k) := by
  apply continuous_pi
  intro j
  exact (vectorPartial_continuous v hv j).div (hv.continuous.max continuous_const)
    (fun z => ((glLogCutoffFloor_pos k).trans_le (le_max_right (v z) _)).ne')

theorem mixedLogCutoffCorrection_eq (v : (Fin n → ℝ) → ℝ) (k : ℕ) (z : Fin n → ℝ) (j : Fin n)
    (hz : glLogCutoffFloor k ≤ v z) : mixedLogCutoffCorrection v k z j = vectorPartial v j z / v z := by
  rw [mixedLogCutoffCorrection, max_eq_left hz]

theorem mixedLogCutoffCorrection_mul (v : (Fin n → ℝ) → ℝ) (k : ℕ) (z : Fin n → ℝ) (j : Fin n)
    (hz : glLogCutoffFloor k ≤ v z) : v z * mixedLogCutoffCorrection v k z j = vectorPartial v j z := by
  rw [mixedLogCutoffCorrection_eq v k z j hz, mul_comm,
    div_mul_cancel₀ _ ((glLogCutoffFloor_pos k).trans_le hz).ne']

theorem exists_bound_mixedLogCutoffCorrection {v : (Fin n → ℝ) → ℝ}
    (hv : ContDiff ℝ 2 v) (k : ℕ) :
    ∃ C : ℝ, ∀ z, ‖z‖ ≤ (k : ℝ) + 1 → ‖mixedLogCutoffCorrection v k z‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin n → ℝ) ((k : ℝ) + 1)).exists_bound_of_continuousOn
    (continuous_mixedLogCutoffCorrection hv k).continuousOn
  exact ⟨C, fun z hz => hC z (mem_closedBall_zero_iff.mpr hz)⟩

/-- Positive exactly where both compact localization inequalities are strict. -/
def mixedLogCutoffSensor (v : (Fin n → ℝ) → ℝ) (k : ℕ) (z : Fin n → ℝ) : ℝ :=
  min ((k : ℝ) + 1 - ‖z‖) (v z - glLogCutoffFloor k)

private theorem continuous_mixedLogCutoffSensor {v : (Fin n → ℝ) → ℝ}
    (hv : Continuous v) (k : ℕ) : Continuous (mixedLogCutoffSensor v k) :=
  (continuous_const.sub continuous_norm).min (hv.sub continuous_const)

/-- The first contact with a cutoff boundary, capped at the fixed horizon. -/
def mixedLogStrictCutoff (θ : ℝ) (x : Fin n → ℝ) (v : (Fin n → ℝ) → ℝ) (T : Time) (k : ℕ)
    (ω : ConstructedLogBrownianSpace n) : Time :=
  boundedClosedExitTime (fun t ω => mixedLogCutoffSensor v k (constructedIndependentLogBrownian θ x t ω)) T ω

theorem mixedLogStrictCutoff_le (θ : ℝ) (x : Fin n → ℝ) (v : (Fin n → ℝ) → ℝ) (T : Time) (k : ℕ)
    (ω : ConstructedLogBrownianSpace n) : mixedLogStrictCutoff θ x v T k ω ≤ T :=
  boundedClosedExitTime_le _ _ _

theorem mixedLogStrictCutoff_isStoppingTime (θ : ℝ) (x : Fin n → ℝ) (v : (Fin n → ℝ) → ℝ)
    (hv : Continuous v) (T : Time) (k : ℕ) :
    IsStoppingTime (constructedLogBrownianFiltration n)
      (fun ω => (mixedLogStrictCutoff θ x v T k ω : WithTop Time)) :=
  Stochastic.boundedClosedExitTime_isStoppingTime_of_continuous (constructedLogBrownianFiltration n) _
    (fun t => (continuous_mixedLogCutoffSensor hv k).comp_stronglyMeasurable
      (constructedIndependentLogBrownian_adapted θ x t))
    (fun ω => (continuous_mixedLogCutoffSensor hv k).comp
      (constructedIndependentLogBrownian_continuous θ x ω)) T

/-- Amplitude and denominator bounds through a positive cutoff, including at contact. -/
theorem mixedLogStrictCutoff_bounds (θ : ℝ) (x : Fin n → ℝ) (v : (Fin n → ℝ) → ℝ)
    (hv : Continuous v) (T : Time) (k : ℕ) (ω : ConstructedLogBrownianSpace n)
    (hpos : 0 < mixedLogStrictCutoff θ x v T k ω) {s : Time}
    (hs : s ≤ mixedLogStrictCutoff θ x v T k ω) :
    ‖constructedIndependentLogBrownian θ x s ω‖ ≤ (k : ℝ) + 1 ∧
      glLogCutoffFloor k ≤ v (constructedIndependentLogBrownian θ x s ω) := by
  let f (t : Time) (ω : ConstructedLogBrownianSpace n) :=
    mixedLogCutoffSensor v k (constructedIndependentLogBrownian θ x t ω)
  have hc : Continuous (fun t => f t ω) := (continuous_mixedLogCutoffSensor hv k).comp
    (constructedIndependentLogBrownian_continuous θ x ω)
  have h0 : 0 < f 0 ω := boundedClosedExitTime_before f T ω 0 hpos
  have hf := boundedClosedExitTime_nonneg_through f T ω hc h0.le s hs
  exact ⟨sub_nonneg.mp ((le_min_iff.mp hf).1), sub_nonneg.mp ((le_min_iff.mp hf).2)⟩

/-- A positive initial weight guarantees survival through the stopped prefix,
including the zero-cutoff case. -/
theorem mixedLogStrictCutoff_survival (θ : ℝ) (x : Fin n → ℝ) (v : (Fin n → ℝ) → ℝ)
    (hv : Continuous v) (hx : 0 < v x) (T : Time) (k : ℕ) (ω : ConstructedLogBrownianSpace n)
    {s : Time} (hs : s ≤ mixedLogStrictCutoff θ x v T k ω) :
    ∀ r ≤ s, 0 < v (constructedIndependentLogBrownian θ x r ω) := by
  intro r hr
  by_cases hpos : 0 < mixedLogStrictCutoff θ x v T k ω
  · exact (glLogCutoffFloor_pos k).trans_le (mixedLogStrictCutoff_bounds θ x v hv T k ω
      hpos (hr.trans hs)).2
  · have h0 : r = 0 := le_antisymm (hr.trans (hs.trans (le_of_not_gt hpos))) bot_le
    rw [h0, constructedIndependentLogBrownian_zero]
    exact hx

/-- Strict positivity on a compact interval eventually gives both a full
cutoff horizon and strict amplitude and denominator bounds on that interval. -/
theorem mixedLogStrictCutoff_eventually_horizon_and_bounds (θ : ℝ) (x : Fin n → ℝ)
    (v : (Fin n → ℝ) → ℝ) (hv : Continuous v) (T : Time) (ω : ConstructedLogBrownianSpace n)
    (hstrict : ∀ t ≤ T, 0 < v (constructedIndependentLogBrownian θ x t ω)) :
    ∀ᶠ k in atTop, mixedLogStrictCutoff θ x v T k ω = T ∧
      ∀ t ≤ T, ‖constructedIndependentLogBrownian θ x t ω‖ < (k : ℝ) + 1 ∧
        glLogCutoffFloor k < v (constructedIndependentLogBrownian θ x t ω) := by
  let X (t : Time) := constructedIndependentLogBrownian θ x t ω
  have hc : Continuous X := constructedIndependentLogBrownian_continuous θ x ω
  have hn : (Icc (0 : Time) T).Nonempty := ⟨0, le_rfl, bot_le⟩
  obtain ⟨r, hr, hmin⟩ := isCompact_Icc.exists_isMinOn hn (hv.comp hc).continuousOn
  obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn hn hc.norm.continuousOn
  have hp : 0 < v (X r) := hstrict r hr.2
  obtain ⟨N, hN⟩ := exists_nat_gt (max ‖X u‖ (v (X r))⁻¹)
  refine eventually_atTop.mpr ⟨N, fun k hk => ?_⟩
  have hNk : max ‖X u‖ (v (X r))⁻¹ < (k : ℝ) + 1 :=
    hN.trans_le (by exact_mod_cast (Nat.le_succ_of_le hk))
  have hfloor : glLogCutoffFloor k < v (X r) := by
    unfold glLogCutoffFloor
    simpa only [inv_inv] using
      inv_strictAnti₀ (inv_pos.mpr hp) ((le_max_right _ _).trans_lt hNk)
  have hbounds (t : Time) (ht : t ≤ T) : ‖X t‖ < (k : ℝ) + 1 ∧ glLogCutoffFloor k < v (X t) :=
    ⟨(hmax ⟨bot_le, ht⟩).trans_lt ((le_max_left _ _).trans_lt hNk),
      hfloor.trans_le (hmin ⟨bot_le, ht⟩)⟩
  refine ⟨le_antisymm (mixedLogStrictCutoff_le θ x v T k ω) ?_, hbounds⟩
  apply le_of_not_gt
  intro hlt
  have hhit := boundedClosedExitTime_touch
    (fun t ω => mixedLogCutoffSensor v k (constructedIndependentLogBrownian θ x t ω)) T ω
    ((continuous_mixedLogCutoffSensor hv k).comp hc) hlt
  have hb := hbounds _ hlt.le
  exact (not_le_of_gt (lt_min (sub_pos.mpr hb.1) (sub_pos.mpr hb.2))) hhit

theorem mixedLogStrictCutoff_eventually_horizon (θ : ℝ) (x : Fin n → ℝ) (v : (Fin n → ℝ) → ℝ)
    (hv : Continuous v) (T : Time) (ω : ConstructedLogBrownianSpace n)
    (hstrict : ∀ t ≤ T, 0 < v (constructedIndependentLogBrownian θ x t ω)) :
    ∀ᶠ k in atTop, mixedLogStrictCutoff θ x v T k ω = T :=
  (mixedLogStrictCutoff_eventually_horizon_and_bounds θ x v hv T ω hstrict).mono fun _ hk => hk.1

end LaguerrePolyaEvolutions
