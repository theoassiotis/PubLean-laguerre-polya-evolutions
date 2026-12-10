import GLNSpde.Draft.Processes
import ISDE.Probability.GoodHittingLevels

/-! A simultaneous amplitude bound for two continuous residuals and their
compensator. The clock may be intersected with a separate spectral-jet clock. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace GLNSpde
open Draft LaguerreGeneral.Internal

variable {Ω : Type}

private def hpWindowAmplitudePath (Y₁ Y₂ B : Ω → Path ℝ) (p : Ω) : Path ℝ :=
  ⟨fun t => max ‖Y₁ p t‖ (max ‖Y₂ p t‖ ‖B p t‖),
    (Y₁ p).continuous.norm.max ((Y₂ p).continuous.norm.max (B p).continuous.norm)⟩

/-- The common exit at amplitude `n+1`, capped at time `n`. -/
def hpWindowAmplitudeStop (Y₁ Y₂ B : Ω → Path ℝ) (n : ℕ) (p : Ω) : Time :=
  ISDE.cappedUpwardHitTime (n : Time) ((n : ℝ) + 1) (hpWindowAmplitudePath Y₁ Y₂ B p)

theorem hpWindowAmplitudeStop_le (Y₁ Y₂ B : Ω → Path ℝ) (n : ℕ) (p : Ω) :
    hpWindowAmplitudeStop Y₁ Y₂ B n p ≤ n :=
  ISDE.cappedUpwardHitTime_le_cap _ _ _

variable [MeasurableSpace Ω]

theorem isStoppingTime_hpWindowAmplitudeStop (F : Filtration Time (inferInstance : MeasurableSpace Ω))
    (Y₁ Y₂ B : Ω → Path ℝ)
    (h₁ : StronglyAdapted F (fun t p => Y₁ p t)) (h₂ : StronglyAdapted F (fun t p => Y₂ p t))
    (hB : StronglyAdapted F (fun t p => B p t)) (n : ℕ) :
    IsStoppingTime F (fun p => (hpWindowAmplitudeStop Y₁ Y₂ B n p : WithTop Time)) := by
  apply ISDE.isStoppingTime_cappedUpwardHitTime F
  intro t
  let : MeasurableSpace Ω := F t
  exact ((h₁ t).norm.measurable.max ((h₂ t).norm.measurable.max (hB t).norm.measurable)).stronglyMeasurable

omit [MeasurableSpace Ω] in
theorem monotone_hpWindowAmplitudeStop (Y₁ Y₂ B : Ω → Path ℝ) (p : Ω) :
    Monotone (fun n => hpWindowAmplitudeStop Y₁ Y₂ B n p) := by
  intro m n hmn
  have h₁ : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
  have h₂ : (m : Time) ≤ (n : Time) := by exact_mod_cast hmn
  unfold hpWindowAmplitudeStop
  refine (ISDE.monotone_cappedUpwardHitTime (m : Time) _ h₁).trans ?_
  dsimp only
  rw [ISDE.cappedUpwardHitTime_prefix (m : Time) (n : Time) h₂]
  exact min_le_right _ _

omit [MeasurableSpace Ω] in
/-- The amplitude clock exhausts each continuous sample path. -/
theorem tendsto_hpWindowAmplitudeStop (Y₁ Y₂ B : Ω → Path ℝ) (p : Ω) :
    Tendsto (fun n => hpWindowAmplitudeStop Y₁ Y₂ B n p) atTop atTop := by
  rw [tendsto_atTop]
  intro T
  let X := hpWindowAmplitudePath Y₁ Y₂ B p
  obtain ⟨u, _, hMax⟩ := (isCompact_Icc : IsCompact (Icc (0 : Time) T)).exists_isMaxOn
    ⟨0, le_rfl, bot_le⟩ X.continuous.continuousOn
  obtain ⟨N, hN⟩ := exists_nat_gt (X u)
  obtain ⟨K, hK⟩ := exists_nat_gt T
  filter_upwards [eventually_ge_atTop (max N K)] with n hn
  have hCap : T < (n : Time) := hK.trans_le (by exact_mod_cast (le_max_right N K).trans hn)
  have hLevel : X u < (n : ℝ) + 1 :=
    hN.trans_le ((by exact_mod_cast (le_max_left N K).trans hn : (N : ℝ) ≤ n).trans (le_add_of_nonneg_right zero_le_one))
  by_contra! h
  obtain ⟨v, hv, hvLevel⟩ := (ISDE.cappedUpwardHitTime_le_iff (n : Time) ((n : ℝ) + 1) X hCap).mp h.le
  exact hLevel.not_ge (hvLevel.trans (hMax ⟨zero_le, hv⟩))

omit [MeasurableSpace Ω] in
/-- The norm bounds hold up to and including the amplitude exit.
The product is the usual compensated product of the two residuals. -/
theorem hpWindowAmplitudeStop_bounds (Y₁ Y₂ B : Ω → Path ℝ) (p : Ω)
    (h₁ : Y₁ p 0 = 0) (h₂ : Y₂ p 0 = 0) (hB : B p 0 = 0) (n : ℕ)
    {t : Time} (ht : t ≤ hpWindowAmplitudeStop Y₁ Y₂ B n p) :
    ‖Y₁ p t‖ ≤ (n : ℝ) + 1 ∧ ‖Y₂ p t‖ ≤ (n : ℝ) + 1 ∧ ‖B p t‖ ≤ (n : ℝ) + 1 ∧
      ‖Y₁ p t * Y₂ p t - B p t‖ ≤ ((n : ℝ) + 1)^2 + ((n : ℝ) + 1) := by
  let X := hpWindowAmplitudePath Y₁ Y₂ B p
  let R := (n : ℝ) + 1
  have hR : 0 ≤ R := by positivity
  have hinit : 0 ≤ R - X 0 := by
    change 0 ≤ R - max ‖Y₁ p 0‖ (max ‖Y₂ p 0‖ ‖B p 0‖)
    simpa only [h₁, h₂, hB, norm_zero, max_self, sub_zero] using hR
  have hb := boundedClosedExitTime_nonneg_through
    (fun t (p : ℝ × Path ℝ) => p.1 - p.2 t) (n : Time) (R, X)
    (continuous_const.sub X.continuous) hinit t ht
  have hXR : max ‖Y₁ p t‖ (max ‖Y₂ p t‖ ‖B p t‖) ≤ R := sub_nonneg.mp hb
  have ⟨hY₁, hRest⟩ := max_le_iff.mp hXR
  have ⟨hY₂, hB₁⟩ := max_le_iff.mp hRest
  refine ⟨hY₁, hY₂, hB₁, ?_⟩
  calc
    ‖Y₁ p t * Y₂ p t - B p t‖ ≤ ‖Y₁ p t * Y₂ p t‖ + ‖B p t‖ := norm_sub_le _ _
    _ ≤ R^2 + R := by
      rw [norm_mul, pow_two]
      exact add_le_add (mul_le_mul hY₁ hY₂ (norm_nonneg _) hR) hB₁

/-- An arbitrary finite-amplitude or spectral-jet cap may also restrict the
clock used for telescoping the selected windows. -/
def hpWindowAmplitudeStopThrough (Y₁ Y₂ B : Ω → Path ℝ)
    (τ : ℕ → Ω → Time) (n : ℕ) (p : Ω) : Time :=
  min (τ n p) (hpWindowAmplitudeStop Y₁ Y₂ B n p)

theorem isStoppingTime_hpWindowAmplitudeStopThrough
    (F : Filtration Time (inferInstance : MeasurableSpace Ω)) (Y₁ Y₂ B : Ω → Path ℝ)
    (h₁ : StronglyAdapted F (fun t p => Y₁ p t)) (h₂ : StronglyAdapted F (fun t p => Y₂ p t))
    (hB : StronglyAdapted F (fun t p => B p t))
    (τ : ℕ → Ω → Time) (n : ℕ)
    (hτ : IsStoppingTime F (fun p => (τ n p : WithTop Time))) :
    IsStoppingTime F (fun p => (hpWindowAmplitudeStopThrough Y₁ Y₂ B τ n p : WithTop Time)) := by
  simpa only [hpWindowAmplitudeStopThrough, WithTop.coe_min] using
    hτ.min (isStoppingTime_hpWindowAmplitudeStop F Y₁ Y₂ B h₁ h₂ hB n)

/-- The intersection with any almost-sure exhaustion still exhausts. -/
theorem ae_tendsto_hpWindowAmplitudeStopThrough {P : Measure Ω}
    (Y₁ Y₂ B : Ω → Path ℝ) (τ : ℕ → Ω → Time)
    (hτ : ∀ᵐ p ∂P, Tendsto (fun n => τ n p) atTop atTop) :
    ∀ᵐ p ∂P, Tendsto (fun n => hpWindowAmplitudeStopThrough Y₁ Y₂ B τ n p) atTop atTop := by
  filter_upwards [hτ] with p hp
  rw [tendsto_atTop]
  intro T
  filter_upwards [tendsto_atTop.mp hp T,
    tendsto_atTop.mp (tendsto_hpWindowAmplitudeStop Y₁ Y₂ B p) T] with n hn hn'
  exact le_min hn hn'

theorem ae_hpWindowAmplitudeStopThrough_bounds {P : Measure Ω}
    (Y₁ Y₂ B : Ω → Path ℝ) (τ : ℕ → Ω → Time)
    (h₀ : ∀ᵐ p ∂P, Y₁ p 0 = 0 ∧ Y₂ p 0 = 0 ∧ B p 0 = 0) :
    ∀ᵐ p ∂P, ∀ n t, t ≤ hpWindowAmplitudeStopThrough Y₁ Y₂ B τ n p →
      ‖Y₁ p t‖ ≤ (n : ℝ) + 1 ∧ ‖Y₂ p t‖ ≤ (n : ℝ) + 1 ∧ ‖B p t‖ ≤ (n : ℝ) + 1 ∧
      ‖Y₁ p t * Y₂ p t - B p t‖ ≤ ((n : ℝ) + 1)^2 + ((n : ℝ) + 1) := by
  filter_upwards [h₀] with p hp n t ht
  exact hpWindowAmplitudeStop_bounds Y₁ Y₂ B p hp.1 hp.2.1 hp.2.2 n (ht.trans (min_le_right _ _))

/-- Real clipping preserves the observed value on its bounded chart. -/
def hpWindowAmplitudeClip (R x : ℝ) : ℝ := max (-R) (min R x)

theorem norm_hpWindowAmplitudeClip_le {R : ℝ} (hR : 0 ≤ R) (x : ℝ) :
    ‖hpWindowAmplitudeClip R x‖ ≤ R := by
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨le_max_left _ _, max_le (neg_nonpos.mpr hR |>.trans hR) (min_le_left _ _)⟩

theorem hpWindowAmplitudeClip_eq {R x : ℝ} (h : ‖x‖ ≤ R) :
    hpWindowAmplitudeClip R x = x := by
  rw [Real.norm_eq_abs, abs_le] at h
  unfold hpWindowAmplitudeClip
  rw [min_eq_right h.2, max_eq_right h.1]

/-- The clipped cross-term multiplier is measurable at the stopped time. -/
theorem stronglyMeasurable_hpWindowAmplitudeClip_stopped
    (F : Filtration Time (inferInstance : MeasurableSpace Ω)) (Y : Ω → Path ℝ)
    (hY : StronglyAdapted F (fun t p => Y p t)) (a : Ω → Time)
    (ha : IsStoppingTime F (fun p => (a p : WithTop Time))) (R : ℝ) :
    StronglyMeasurable[ha.measurableSpace] (fun p => hpWindowAmplitudeClip R (Y p (a p))) := by
  have h := measurable_stoppedValue
    (hY.isStronglyProgressive_of_continuous (fun p => (Y p).continuous)) ha
  have h' : Measurable[ha.measurableSpace] (fun p => Y p (a p)) := by
    rw [show stoppedValue (fun t p => Y p t) (fun p => (a p : WithTop Time)) =
      (fun p => Y p (a p)) from by
        funext p
        simp only [stoppedValue, WithTop.untopA_eq_untop WithTop.coe_ne_top,
          WithTop.untop_coe]] at h
    exact h
  let : MeasurableSpace Ω := ha.measurableSpace
  exact (measurable_const.max (measurable_const.min h')).stronglyMeasurable

end GLNSpde
