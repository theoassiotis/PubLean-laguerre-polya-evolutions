import LaguerreEvolution.Internal.ClosedExitStoppedProcessControl
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-! Bounded continuous martingales on the raw driver filtration, stopped
by the existing countable approximants to a closed exit. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- A bounded, continuous martingale with the specified eventwise integral
equalities. The lemma applies in the given filtration without completion. -/
theorem martingale_of_setIntegral_eq (ℱ : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → E)
    (ha : StronglyAdapted ℱ M) (hi : ∀ t, Integrable (M t) P)
    (heq : ∀ s t, s ≤ t → ∀ A : Set Ω, MeasurableSet[ℱ s] A →
      (∫ w in A, M t w ∂P) = ∫ w in A, M s w ∂P) :
    Martingale M ℱ P := by
  refine ⟨ha, fun s t hst => ?_⟩
  symm
  exact ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hi t)
    (fun _ _ _ => (hi s).integrableOn) (fun A hA _ => (heq s t hst A hA).symm) (ha s).aestronglyMeasurable

/-- Eventwise optional sampling for the value at a countable clock clamped
to two deterministic times. The later clock can be floored at the earlier
time because before that time the difference of stopped values is zero. -/
theorem setIntegral_min_countableClock (ℱ : Filtration ℝ≥0 mΩ)
    (M : ℝ≥0 → Ω → E) (hM : Martingale M ℱ P)
    (ρ : Ω → ℝ≥0) (hρ : IsStoppingTime ℱ (fun w => (ρ w : WithTop ℝ≥0)))
    (hc : (range (fun w => (ρ w : WithTop ℝ≥0))).Countable)
    (s t : ℝ≥0) (hst : s ≤ t) (A : Set Ω) (hA : MeasurableSet[ℱ s] A)
    (hI : ∀ u, Integrable (fun w => M (min u (ρ w)) w) P) :
    (∫ w in A, M (min t (ρ w)) w ∂P) = ∫ w in A, M (min s (ρ w)) w ∂P := by
  let σ (w : Ω) : WithTop ℝ≥0 := (max (min (ρ w) t) s : ℝ≥0)
  have hσ : IsStoppingTime ℱ σ := by
    simpa only [σ, WithTop.coe_max, WithTop.coe_min] using (hρ.min_const t).max_const s
  have hσt (w : Ω) : σ w ≤ t := WithTop.coe_le_coe.mpr (max_le (min_le_right _ _) hst)
  have hσs (w : Ω) : (s : WithTop ℝ≥0) ≤ σ w := WithTop.coe_le_coe.mpr (le_max_right _ _)
  have hσc : (range σ).Countable := by
    have himage := hc.image (fun r => max (min r (t : WithTop ℝ≥0)) (s : WithTop ℝ≥0))
    apply himage.mono
    rintro _ ⟨w,rfl⟩
    exact ⟨(ρ w : WithTop ℝ≥0), mem_range_self w, by simp only [σ,WithTop.coe_max,WithTop.coe_min]⟩
  have hsCount : (range (fun _ : Ω => (s : WithTop ℝ≥0))).Countable :=
    (countable_singleton (s : WithTop ℝ≥0)).mono fun _ ⟨_,he⟩ => he ▸ mem_singleton _
  have h := hM.stoppedValue_ae_eq_condExp_of_le_of_countable_range hσ (isStoppingTime_const ℱ s)
    hσs hσt hσc hsCount
  rw [IsStoppingTime.measurableSpace_const] at h
  have hMσ : Integrable (stoppedValue M σ) P :=
    integrable_condExp.congr (hM.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range hσ hσt hσc).symm
  have hSet : (∫ w in A, (stoppedValue M σ w - M s w) ∂P) = 0 := by
    rw [integral_sub hMσ.integrableOn (hM.integrable s).integrableOn]
    have he : (∫ w in A, stoppedValue M σ w ∂P) = ∫ w in A, M s w ∂P := by
      rw [← setIntegral_condExp (ℱ.le s) hMσ hA]
      apply integral_congr_ae
      exact ae_restrict_of_ae (h.symm.trans (ae_of_all _ fun w => by
        change M ((s : WithTop ℝ≥0).untopA) w = M s w
        rw [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]))
    rw [he, sub_self]
  have hPoint (w : Ω) : M (min t (ρ w)) w - M (min s (ρ w)) w =
      stoppedValue M σ w - M s w := by
    change _ = M (σ w).untopA w - M s w
    simp only [σ,WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
    by_cases hw : ρ w ≤ s
    · rw [min_eq_right (hw.trans hst), min_eq_right hw, min_eq_left (hw.trans hst), max_eq_right hw]
      simp
    · have hs : s ≤ ρ w := le_of_not_ge hw
      rw [min_eq_left hs, min_comm (ρ w) t, max_eq_left (le_min hst hs)]
  have he := (integral_congr_ae (ae_of_all (P.restrict A) hPoint)).trans hSet
  rw [integral_sub (hI t).integrableOn (hI s).integrableOn] at he
  exact sub_eq_zero.mp he

/-- The adapted version of the stopped process obtained from the checked
closed-exit grids. It agrees simultaneously at every deterministic time
with the literal path evaluated at the raw closed exit. -/
noncomputable def closedExitStopped (q : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (M : ℝ≥0 → Ω → E) (t : ℝ≥0) (w : Ω) : E :=
  limUnder atTop fun k => M (min t (prefixGridExitTime q T k w)) w

theorem stronglyAdapted_closedExitStopped (ℱ : Filtration ℝ≥0 mΩ)
    (q : ℝ≥0 → Ω → ℝ) (hq : StronglyAdapted ℱ q) (T : ℝ≥0)
    (M : ℝ≥0 → Ω → E) (hM : StronglyAdapted ℱ M) :
    StronglyAdapted ℱ (closedExitStopped q T M) := by
  intro t
  let : MeasurableSpace Ω := ℱ t
  unfold closedExitStopped
  apply StronglyMeasurable.limUnder
  intro k
  let ρ (w : Ω) : WithTop ℝ≥0 := min (prefixGridExitTime q T k w : WithTop ℝ≥0) t
  have hρ : IsStoppingTime ℱ ρ := (prefixGridExitTime_isStoppingTime ℱ q hq T k).min_const t
  have hc : (range ρ).Countable := by
    have h := (prefixGridExitTime_countable q T k).image (fun r => min r (t : WithTop ℝ≥0))
    apply h.mono
    rintro _ ⟨w,rfl⟩
    exact ⟨_,mem_range_self w,rfl⟩
  have hm : Measurable ρ := hρ.measurable_of_le (fun w => min_le_right _ _)
  have hEval (a : WithTop ℝ≥0) : Measurable (M (min t a.untopA)) :=
    ((hM (min t a.untopA)).mono (ℱ.mono (min_le_left _ _))).measurable
  convert (measurable_countable_clock_evaluation _ hEval ρ hm hc).stronglyMeasurable using 1
  funext w
  simp only [ρ, ← WithTop.coe_min, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  rw [min_comm (prefixGridExitTime q T k w) t, ← min_assoc, min_self]

theorem ae_closedExitStopped_eq (q : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (hqc : ∀ᵐ w ∂P, Continuous (fun t => q t w))
    (M : ℝ≥0 → Ω → E) (hMc : ∀ᵐ w ∂P, Continuous (fun t => M t w)) :
    ∀ᵐ w ∂P, ∀ t, closedExitStopped q T M t w = M (min t (boundedClosedExitTime q T w)) w := by
  filter_upwards [hqc,hMc] with w hq hM t
  exact ((hM.tendsto _).comp (tendsto_const_nhds.min (prefixGridExitTime_tendsto q T w hq))).limUnder_eq

/-- A bounded continuous martingale remains a martingale after closed-exit
localization. The proof uses actual discrete stopping times and then takes
the continuous limit on the original filtration. -/
theorem martingale_closedExitStopped (ℱ : Filtration ℝ≥0 mΩ)
    (q : ℝ≥0 → Ω → ℝ) (hqa : StronglyAdapted ℱ q)
    (hqc : ∀ᵐ w ∂P, Continuous (fun t => q t w)) (T : ℝ≥0)
    (M : ℝ≥0 → Ω → E) (hM : Martingale M ℱ P)
    (hMc : ∀ᵐ w ∂P, Continuous (fun t => M t w))
    (C : ℝ) (hB : ∀ᵐ w ∂P, ∀ t, ‖M t w‖ ≤ C) :
    Martingale (closedExitStopped q T M) ℱ P := by
  let I := closedExitStopped q T M
  let X (k : ℕ) (t : ℝ≥0) (w : Ω) := M (min t (prefixGridExitTime q T k w)) w
  have hIa := stronglyAdapted_closedExitStopped ℱ q hqa T M hM.stronglyAdapted
  have hIB (t : ℝ≥0) : ∀ᵐ w ∂P, ‖I t w‖ ≤ C := by
    filter_upwards [hB,ae_closedExitStopped_eq q T hqc M hMc] with w hw he
    rw [show I t w = _ from he t]
    exact hw _
  have hIm (t : ℝ≥0) : AEStronglyMeasurable (I t) P := ((hIa t).mono (ℱ.le t)).aestronglyMeasurable
  have hXm (k : ℕ) (t : ℝ≥0) : AEStronglyMeasurable (X k t) P := by
    have h := measurable_countable_clock_evaluation
      (fun (r : WithTop ℝ≥0) w => M (min t r.untopA) w)
      (fun r => ((hM.stronglyAdapted (min t r.untopA)).mono (ℱ.le _)).measurable)
      (fun w => (prefixGridExitTime q T k w : WithTop ℝ≥0))
      ((prefixGridExitTime_measurable ℱ q hqa T k).mono (ℱ.le T) le_rfl)
      (prefixGridExitTime_countable q T k)
    exact h.stronglyMeasurable.aestronglyMeasurable
  have hXint (k : ℕ) (t : ℝ≥0) : Integrable (X k t) P :=
    (integrable_const C).mono' (hXm k t) (hB.mono fun _ hw => hw _)
  apply martingale_of_setIntegral_eq ℱ I hIa (fun t => (integrable_const C).mono' (hIm t) (hIB t))
  intro s t hst A hA
  have hLimit (u : ℝ≥0) :
      Tendsto (fun k => ∫ w in A, X k u w ∂P) atTop (𝓝 (∫ w in A, I u w ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun k => (hXm k u).restrict) (integrable_const _)
      (fun k => ae_restrict_of_ae (hB.mono fun _ hw => hw _))
    apply ae_restrict_of_ae
    filter_upwards [hqc,hMc,ae_closedExitStopped_eq q T hqc M hMc] with w hq hMc he
    rw [show I u w = _ from he u]
    exact (hMc.tendsto _).comp (tendsto_const_nhds.min (prefixGridExitTime_tendsto q T w hq))
  have he (k : ℕ) : (∫ w in A, X k t w ∂P) = ∫ w in A, X k s w ∂P :=
    setIntegral_min_countableClock ℱ M hM (prefixGridExitTime q T k)
      (prefixGridExitTime_isStoppingTime ℱ q hqa T k) (prefixGridExitTime_countable q T k)
      s t hst A hA (hXint k)
  exact tendsto_nhds_unique (hLimit t) ((funext he).symm ▸ hLimit s)

end ISDE.Finite
