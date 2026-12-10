module

public import InterlacingDiffusions.Analysis.LaplaceUniqueness
import Mathlib.Tactic

/-! Cumulative probabilities of actual continuous scalar paths and recovery of
the interior Siegmund identity from the actual cumulative Laplace integrals.
Atoms away from the two interior thresholds are retained. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace InterlacingDiffusions

private theorem measureReal_map_eq_integral_indicator
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω} {X : Ω → E}
    (hX : AEMeasurable X P) {A : Set E} (hA : MeasurableSet A) :
    (Measure.map X P).real A = ∫ ω, A.indicator (fun _ => (1 : ℝ)) (X ω) ∂P := by
  rw [measureReal_def, Measure.map_apply_of_aemeasurable hX hA, ← measureReal_def]
  have h : A.indicator (fun _ => (1 : ℝ)) ∘ X = (X ⁻¹' A).indicator (fun _ => 1) := rfl
  rw [show (fun ω => A.indicator (fun _ => (1 : ℝ)) (X ω)) =
    (X ⁻¹' A).indicator (fun _ => 1) from h]
  rw [integral_indicator₀ (hX.nullMeasurable hA), setIntegral_const, smul_eq_mul, mul_one]

/-- The law of the actual path is continuous in time when tested on any
measurable set whose frontier has zero mass at the observed time. -/
theorem measureReal_map_continuousAt_of_frontier_null
    {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℝ → Ω → E} {t : ℝ} {A : Set E} (hA : MeasurableSet A)
    (hX : ∀ s, AEMeasurable (X s) P) (hc : ∀ᵐ ω ∂P, ContinuousAt (fun s => X s ω) t)
    (hnull : Measure.map (X t) P (frontier A) = 0) :
    ContinuousAt (fun s => (Measure.map (X s) P).real A) t := by
  simp only [ContinuousAt, measureReal_map_eq_integral_indicator (hX _) hA]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
  · exact Eventually.of_forall fun s =>
      ((measurable_const.indicator hA).comp_aemeasurable (hX s)).aestronglyMeasurable
  · exact Eventually.of_forall fun s => Eventually.of_forall fun ω => by
      by_cases h : X s ω ∈ A <;> simp [h]
  · exact integrable_const _
  · have hgood : ∀ᵐ ω ∂P, X t ω ∉ frontier A := by
      rw [Measure.map_apply_of_aemeasurable (hX t) isClosed_frontier.measurableSet] at hnull
      change P {ω | X t ω ∈ frontier A} = 0 at hnull
      exact ae_iff.mpr (by simpa only [not_not] using hnull)
    filter_upwards [hc, hgood] with ω hc' hg
    have hloc : X t ω ∈ interior A ∨ X t ω ∈ interior Aᶜ := by
      simpa only [frontier_eq_inter_compl_interior, mem_inter_iff, not_and_or, mem_compl_iff, not_not] using hg
    rcases hloc with h | h
    · have he := hc'.tendsto.eventually (isOpen_interior.mem_nhds h)
      rw [indicator_of_mem (interior_subset h)]
      apply tendsto_const_nhds.congr'
      exact he.mono fun s hs => (indicator_of_mem (interior_subset hs) (fun _ => (1 : ℝ))).symm
    · have he := hc'.tendsto.eventually (isOpen_interior.mem_nhds h)
      rw [indicator_of_notMem (show X t ω ∉ A from interior_subset h)]
      apply tendsto_const_nhds.congr'
      exact he.mono fun s hs => (indicator_of_notMem (show X s ω ∉ A from interior_subset hs) (fun _ => (1 : ℝ))).symm

/-- A left-inclusive cumulative probability is continuous at an atom-free
interior threshold. Atoms at the physical endpoints are permitted. -/
theorem measureReal_map_Iic_continuousAt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℝ → Ω → ℝ} {t y : ℝ} (hX : ∀ s, AEMeasurable (X s) P)
    (hc : ∀ᵐ ω ∂P, ContinuousAt (fun s => X s ω) t)
    (hnull : Measure.map (X t) P {y} = 0) :
    ContinuousAt (fun s => (Measure.map (X s) P).real (Iic y)) t := by
  apply measureReal_map_continuousAt_of_frontier_null measurableSet_Iic hX hc
  simpa only [frontier_Iic] using hnull

/-- The dual right-inclusive cumulative probability has the corresponding
continuity at an atom-free interior threshold. -/
theorem measureReal_map_Ici_continuousAt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℝ → Ω → ℝ} {t x : ℝ} (hX : ∀ s, AEMeasurable (X s) P)
    (hc : ∀ᵐ ω ∂P, ContinuousAt (fun s => X s ω) t)
    (hnull : Measure.map (X t) P {x} = 0) :
    ContinuousAt (fun s => (Measure.map (X s) P).real (Ici x)) t := by
  apply measureReal_map_continuousAt_of_frontier_null measurableSet_Ici hX hc
  simpa only [frontier_Ici] using hnull

private theorem measureReal_mem_unitInterval {G : Type*} [MeasurableSpace G]
    (μ : Measure G) (A : Set G) (hb : μ A ≤ 1) : 0 ≤ μ.real A ∧ μ.real A ≤ 1 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  simpa only [measureReal_def, ENNReal.toReal_one] using (ENNReal.toReal_mono ENNReal.one_ne_top hb)

/-- Equality of the actual positive-time Laplace integrals of two bounded
event probabilities determines the event probabilities at right-continuity
times. The events may live on distinct state spaces. -/
theorem event_measure_eq_of_cumulative_resolvents
    {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (P : ℝ → Measure E) (Phat : ℝ → Measure F) (A : Set E) (B : Set F)
    (hP : ∀ s, P s univ ≤ 1) (hPhat : ∀ s, Phat s univ ≤ 1)
    (hPm : Measurable (fun s => (P s).real A))
    (hPhatm : Measurable (fun s => (Phat s).real B))
    (hR : ∀ n : ℕ,
      (∫ s in Ioi (0 : ℝ), Real.exp (-((n : ℝ) + 1) * s) * (P s).real A) =
        ∫ s in Ioi (0 : ℝ), Real.exp (-((n : ℝ) + 1) * s) * (Phat s).real B)
    {t : ℝ} (ht : 0 < t)
    (hPr : Tendsto (fun s => (P s).real A) (𝓝[>] t) (𝓝 ((P t).real A)))
    (hPhatr : Tendsto (fun s => (Phat s).real B) (𝓝[>] t) (𝓝 ((Phat t).real B))) :
    P t A = Phat t B := by
  have hPB (s : ℝ) : P s A ≤ 1 := (measure_mono (subset_univ _)).trans (hP s)
  have hPhatB (s : ℝ) : Phat s B ≤ 1 := (measure_mono (subset_univ _)).trans (hPhat s)
  have h := eq_of_positive_laplace_moments hPm hPhatm
    (fun s => measureReal_mem_unitInterval _ _ (hPB s))
    (fun s => measureReal_mem_unitInterval _ _ (hPhatB s)) hR ht hPr hPhatr
  exact (ENNReal.toReal_eq_toReal_iff'
    (ne_top_of_le_ne_top ENNReal.one_ne_top (hPB t))
    (ne_top_of_le_ne_top ENNReal.one_ne_top (hPhatB t))).mp h

/-- Recover the actual pointwise Siegmund cumulative identity from the two
cumulative resolvent integrals, at positive times. The two threshold events
include the corresponding side of the full endpoint law. -/
theorem measure_Iic_eq_measure_Ici_of_cumulative_resolvents
    (P Phat : ℝ → Measure ℝ) (x y : ℝ)
    (hP : ∀ s, P s univ ≤ 1) (hPhat : ∀ s, Phat s univ ≤ 1)
    (hPm : Measurable (fun s => (P s).real (Iic y)))
    (hPhatm : Measurable (fun s => (Phat s).real (Ici x)))
    (hR : ∀ n : ℕ,
      (∫ s in Ioi (0 : ℝ), Real.exp (-((n : ℝ) + 1) * s) * (P s).real (Iic y)) =
        ∫ s in Ioi (0 : ℝ), Real.exp (-((n : ℝ) + 1) * s) * (Phat s).real (Ici x))
    {t : ℝ} (ht : 0 < t)
    (hPr : Tendsto (fun s => (P s).real (Iic y)) (𝓝[>] t) (𝓝 ((P t).real (Iic y))))
    (hPhatr : Tendsto (fun s => (Phat s).real (Ici x)) (𝓝[>] t) (𝓝 ((Phat t).real (Ici x)))) :
    P t (Iic y) = Phat t (Ici x) :=
  event_measure_eq_of_cumulative_resolvents P Phat (Iic y) (Ici x)
    hP hPhat hPm hPhatm hR ht hPr hPhatr

end InterlacingDiffusions
