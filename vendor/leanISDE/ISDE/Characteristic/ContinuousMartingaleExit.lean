import ISDE.Finite.ContinuousClosedExitMartingale

/-! Eventwise optional sampling at a bounded raw closed exit. The original
continuous martingale can be unbounded. The grid observations converge in
L¹ by bounded countable optional sampling. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal

/-- Each stopped observation of a continuous martingale is integrable.
Its past-event expectations are preserved by a raw closed exit capped
at a deterministic time. -/
theorem continuousMartingale_rawExit_integrable_setIntegral_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ) (hM : Martingale M ℱ P)
    (hMc : ∀ᵐ w ∂P, Continuous (fun t => M t w))
    (q : ℝ≥0 → Ω → ℝ) (hqa : StronglyAdapted ℱ q)
    (hqc : ∀ᵐ w ∂P, Continuous (fun t => q t w)) (T : ℝ≥0) :
    let Y (t : ℝ≥0) (w : Ω) := M (min t (boundedClosedExitTime q T w)) w
    (∀ t, Integrable (Y t) P) ∧
      (∀ s t, s ≤ t → ∀ A : Set Ω, MeasurableSet[ℱ s] A →
        (∫ w in A, Y t w ∂P) = ∫ w in A, Y s w ∂P) := by
  let Y (t : ℝ≥0) (w : Ω) := M (min t (boundedClosedExitTime q T w)) w
  let X (u : ℝ≥0) (k : ℕ) (w : Ω) := M (min u (prefixGridExitTime q T k w)) w
  let σ (u : ℝ≥0) (k : ℕ) (w : Ω) : WithTop ℝ≥0 :=
    (min u (prefixGridExitTime q T k w) : ℝ≥0)
  have hσ (u : ℝ≥0) (k : ℕ) : IsStoppingTime ℱ (σ u k) := by
    simpa only [σ, WithTop.coe_min, min_comm] using
      (prefixGridExitTime_isStoppingTime ℱ q hqa T k).min_const u
  have hσle (u : ℝ≥0) (k : ℕ) (w : Ω) : σ u k w ≤ u :=
    WithTop.coe_le_coe.mpr (min_le_left _ _)
  have hσcount (u : ℝ≥0) (k : ℕ) : (range (σ u k)).Countable := by
    have h := (prefixGridExitTime_countable q T k).image (fun v => min (u : WithTop ℝ≥0) v)
    apply h.mono
    rintro _ ⟨w,rfl⟩
    exact ⟨(prefixGridExitTime q T k w : WithTop ℝ≥0), mem_range_self w,
      by simp only [σ,WithTop.coe_min]⟩
  have hσval (u : ℝ≥0) (k : ℕ) : stoppedValue M (σ u k) = X u k := by
    funext w
    change M ((min u (prefixGridExitTime q T k w) : ℝ≥0) : WithTop ℝ≥0).untopA w = _
    rw [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  have hXi (u : ℝ≥0) (k : ℕ) : Integrable (X u k) P := by
    rw [← hσval]
    exact bounded_countable_stopped_integrable ℱ M hM (σ u k) (hσ u k) u (hσle u k) (hσcount u k)
  have hLim (u : ℝ≥0) : Integrable (Y u) P ∧
      Tendsto (fun k => eLpNorm (X u k - Y u) 1 P) atTop (𝓝 0) := by
    have hτ : ∀ᵐ w ∂P, Tendsto (fun k => (σ u k w).untopA) atTop
        (𝓝 (min u (boundedClosedExitTime q T w))) := by
      filter_upwards [hqc] with w hw
      simpa only [σ, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe] using
        tendsto_const_nhds.min (prefixGridExitTime_tendsto q T w hw)
    obtain ⟨hi,hl,_⟩ := continuous_martingale_bounded_time_limit ℱ M hM hMc (σ u) (hσ u)
      u (hσle u) (hσcount u) (fun w => min u (boundedClosedExitTime q T w)) hτ
    exact ⟨hi, by simpa only [hσval] using hl⟩
  refine ⟨fun t => (hLim t).1,?_⟩
  intro s t hst A hA
  have hI (u : ℝ≥0) : Tendsto (fun k => ∫ w in A, X u k w ∂P) atTop
      (𝓝 (∫ w in A, Y u w ∂P)) := by
    apply tendsto_setIntegral_of_L1 _ (hLim u).1.aestronglyMeasurable
      (Eventually.of_forall (hXi u)) _ A
    apply (hLim u).2.congr'
    exact Eventually.of_forall fun k => eLpNorm_one_eq_lintegral_enorm
      ((hXi u k).aestronglyMeasurable.sub (hLim u).1.aestronglyMeasurable)
  have hEq (k : ℕ) : (∫ w in A, X t k w ∂P) = ∫ w in A, X s k w ∂P :=
    setIntegral_min_countableClock ℱ M hM (prefixGridExitTime q T k)
      (prefixGridExitTime_isStoppingTime ℱ q hqa T k) (prefixGridExitTime_countable q T k)
      s t hst A hA (fun u => hXi u k)
  exact tendsto_nhds_unique (hI t) ((hI s).congr fun k => (hEq k).symm)

end ISDE.Finite
