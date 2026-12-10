module

public import GLNSpde.Finite.LogDoobDensities
public import GLNSpde.Finite.LogDoobGenerator

/-! Strict compact exit times for the logarithmic Doob change of law.
The upper bound on the row and lower bound on the Vandermonde both include
the stopped endpoint. On the changed law the cutoffs exhaust each entire
finite window. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open LaguerreGeneral.Internal
open scoped NNReal ENNReal

namespace GLNSpde

variable {n : ℕ}

def glLogCutoffFloor (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹

theorem glLogCutoffFloor_pos (k : ℕ) : 0 < glLogCutoffFloor k := by
  unfold glLogCutoffFloor
  positivity

/-- Continuous correction equal to the logarithmic gradient where the
Vandermonde is at least the cutoff floor. -/
def glLogCutoffCorrection (k : ℕ) (z : Fin n → ℝ) (j : Fin n) : ℝ :=
  vectorPartial glLogVandermonde j z / max (glLogVandermonde z) (glLogCutoffFloor k)

theorem continuous_glLogCutoffCorrection (k : ℕ) :
    Continuous (glLogCutoffCorrection (n := n) k) := by
  apply continuous_pi
  intro j
  apply (vectorPartial_continuous _ contDiff_glLogVandermonde j).div
    (continuous_glLogVandermonde.max continuous_const)
  intro z
  exact ((glLogCutoffFloor_pos k).trans_le (le_max_right _ _)).ne'

theorem glLogCutoffCorrection_mul (k : ℕ) (z : Fin n → ℝ) (j : Fin n)
    (hz : glLogCutoffFloor k ≤ glLogVandermonde z) :
    glLogVandermonde z * glLogCutoffCorrection k z j = vectorPartial glLogVandermonde j z := by
  rw [glLogCutoffCorrection, max_eq_left hz, mul_comm,
    div_mul_cancel₀ _ ((glLogCutoffFloor_pos k).trans_le hz).ne']

theorem glLogCutoffCorrection_eq (θ : ℝ) (k : ℕ) (z : Fin n → ℝ) (j : Fin n)
    (hz : glLogCutoffFloor k ≤ glLogVandermonde z) (hs : Function.Injective z) :
    glLogCutoffCorrection k z j = glLogParticleDrift θ z j - glLogDrift θ n := by
  apply mul_left_cancel₀ ((glLogCutoffFloor_pos k).trans_le hz).ne'
  rw [glLogCutoffCorrection_mul k z j hz, vectorPartial_glLogVandermonde θ z hs j]

def glLogCutoffSensor (k : ℕ) (z : Fin n → ℝ) : ℝ :=
  min ((k : ℝ) + 1 - ‖z‖) (glLogVandermonde z - glLogCutoffFloor k)

private theorem continuous_glLogCutoffSensor (k : ℕ) :
    Continuous (glLogCutoffSensor (n := n) k) :=
  (continuous_const.sub continuous_norm).min
    (continuous_glLogVandermonde.sub continuous_const)

/-- The original Brownian path stopped on leaving the region with the
specified amplitude and Vandermonde bounds, capped at the fixed horizon. -/
def glLogStrictCutoff (θ : ℝ) (x : Fin n → ℝ) (T : ℝ≥0) (k : ℕ)
    (ω : ConstructedLogBrownianSpace n) : ℝ≥0 :=
  boundedClosedExitTime
    (fun s ω => glLogCutoffSensor k (constructedIndependentLogBrownian θ x s ω)) T ω

theorem glLogStrictCutoff_le (θ : ℝ) (x : Fin n → ℝ) (T : ℝ≥0) (k : ℕ)
    (ω : ConstructedLogBrownianSpace n) :
    glLogStrictCutoff θ x T k ω ≤ T :=
  boundedClosedExitTime_le _ _ _

theorem glLogStrictCutoff_isStoppingTime (θ : ℝ) (x : Fin n → ℝ) (T : ℝ≥0) (k : ℕ) :
    IsStoppingTime (constructedLogBrownianFiltration n)
      (fun ω => (glLogStrictCutoff θ x T k ω : WithTop ℝ≥0)) :=
  Stochastic.boundedClosedExitTime_isStoppingTime_of_continuous
    (constructedLogBrownianFiltration n) _
    (fun t => (continuous_glLogCutoffSensor k).comp_stronglyMeasurable
      (constructedIndependentLogBrownian_adapted θ x t))
    (fun ω => (continuous_glLogCutoffSensor k).comp
      (constructedIndependentLogBrownian_continuous θ x ω)) T

theorem glLogStrictCutoff_bounds (θ : ℝ) (x : Fin n → ℝ) (T : ℝ≥0) (k : ℕ)
    (ω : ConstructedLogBrownianSpace n) (hpos : 0 < glLogStrictCutoff θ x T k ω)
    {s : ℝ≥0} (hs : s ≤ glLogStrictCutoff θ x T k ω) :
    ‖constructedIndependentLogBrownian θ x s ω‖ ≤ (k : ℝ) + 1 ∧
      glLogCutoffFloor k ≤ glLogVandermonde (constructedIndependentLogBrownian θ x s ω) := by
  let τ := glLogStrictCutoff θ x T k ω
  let C := fun u => glLogCutoffSensor k (constructedIndependentLogBrownian θ x u ω)
  have hC : Continuous C := (continuous_glLogCutoffSensor k).comp
    (constructedIndependentLogBrownian_continuous θ x ω)
  have hbefore (u : ℝ≥0) (hu : u < τ) : 0 < C u := boundedClosedExitTime_before _ _ _ _ hu
  have hnonneg : 0 ≤ C s := by
    rcases hs.lt_or_eq with hlt | heq
    · exact (hbefore s hlt).le
    · subst s
      by_contra! hneg
      obtain ⟨r, hr, hz⟩ := intermediate_value_Icc' (show (0 : ℝ≥0) ≤ τ from bot_le)
        hC.continuousOn ⟨hneg.le, (hbefore 0 hpos).le⟩
      have hr' : r < τ := hr.2.lt_of_ne fun he => by
        rw [he] at hz
        exact (ne_of_lt (show C τ < 0 from hneg)) hz
      exact (hbefore r hr').ne' hz
  change 0 ≤ min ((k : ℝ) + 1 - ‖constructedIndependentLogBrownian θ x s ω‖)
    (glLogVandermonde (constructedIndependentLogBrownian θ x s ω) - glLogCutoffFloor k) at hnonneg
  exact ⟨sub_nonneg.mp (hnonneg.trans (min_le_left _ _)),
    sub_nonneg.mp (hnonneg.trans (min_le_right _ _))⟩

theorem glLogStrictCutoff_survival (θ : ℝ) (x : StrictY n) (T : ℝ≥0) (k : ℕ)
    (ω : ConstructedLogBrownianSpace n) {s : ℝ≥0}
    (hs : s ≤ glLogStrictCutoff θ x.val T k ω) :
    ω ∉ collisionEvent (constructedIndependentLogBrownian θ x.val) s := by
  rintro ⟨r, hr, hbad⟩
  by_cases hpos : 0 < glLogStrictCutoff θ x.val T k ω
  · have hp := ((glLogCutoffFloor_pos k).trans_le
      (glLogStrictCutoff_bounds θ x.val T k ω hpos (hr.trans hs)).2).ne'
    exact hbad (fun _ _ h => (Matrix.det_vandermonde_ne_zero_iff.mp hp) (congrArg Real.exp h))
  · have he : r = 0 := le_antisymm ((hr.trans hs).trans (le_of_not_gt hpos)) bot_le
    rw [he, constructedIndependentLogBrownian_zero] at hbad
    exact hbad x.property.injective

theorem glLogStrictCutoff_eventually_horizon (θ : ℝ) (x : StrictY n) (T : ℝ≥0) :
    ∀ᵐ ω ∂constructedLogDoobMeasure θ x T, ∀ᶠ k in atTop, glLogStrictCutoff θ x.val T k ω = T := by
  filter_upwards [constructedLogDoobMeasure_ae_strictMono θ x T] with ω hstrict
  let X := fun t => constructedIndependentLogBrownian θ x.val t ω
  have hc : Continuous X := constructedIndependentLogBrownian_continuous θ x.val ω
  have hn : (Icc (0 : ℝ≥0) T).Nonempty := ⟨0, left_mem_Icc.mpr bot_le⟩
  obtain ⟨r, hr, hlower⟩ := isCompact_Icc.exists_isMinOn hn (continuous_glLogVandermonde.comp hc).continuousOn
  obtain ⟨u, hu, hupper⟩ := isCompact_Icc.exists_isMaxOn hn hc.norm.continuousOn
  have hp : 0 < glLogVandermonde (X r) := vandermonde_pos
    (Real.exp_strictMono.comp (hstrict r hr.2))
  obtain ⟨N, hN⟩ := exists_nat_gt (max ‖X u‖ (glLogVandermonde (X r))⁻¹)
  refine eventually_atTop.mpr ⟨N, fun k hk => ?_⟩
  have hm : max ‖X u‖ (glLogVandermonde (X r))⁻¹ < (k : ℝ) + 1 := by
    exact hN.trans_le (by exact_mod_cast (Nat.le_succ_of_le hk))
  have hcut : ∀ t ≤ T, 0 < glLogCutoffSensor k (X t) := by
    intro t ht
    unfold glLogCutoffSensor
    rw [lt_min_iff]
    refine ⟨sub_pos.mpr ((hupper ⟨bot_le, ht⟩).trans_lt ((le_max_left _ _).trans_lt hm)), ?_⟩
    apply sub_pos.mpr
    apply lt_of_lt_of_le _ (hlower ⟨bot_le, ht⟩)
    unfold glLogCutoffFloor
    change ((k : ℝ) + 1)⁻¹ < glLogVandermonde (X r)
    calc
      _ < ((glLogVandermonde (X r))⁻¹)⁻¹ :=
        inv_strictAnti₀ (inv_pos.mpr hp) ((le_max_right _ _).trans_lt hm)
      _ = _ := inv_inv _
  apply le_antisymm (glLogStrictCutoff_le θ x.val T k ω)
  by_contra! hlt
  have hhit := boundedClosedExitTime_touch
    (fun s ω => glLogCutoffSensor k (constructedIndependentLogBrownian θ x.val s ω))
    T ω ((continuous_glLogCutoffSensor k).comp hc) hlt
  exact (not_le_of_gt (hcut _ hlt.le)) hhit

end GLNSpde
