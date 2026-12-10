import ISDE.Probability.ContinuousMartingaleItoSum

/-! Equality and convergence in probability pass through the local events
on which the stochastic integrands and the drivers agree. -/

open Filter MeasureTheory Set TopologicalSpace
open scoped NNReal Topology

namespace ISDE

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Two sequences that agree on an event at every index have the same limits
in probability on that event. The event itself need not be measurable. -/
theorem ae_eq_on_of_tendstoInMeasure (F G : ℕ → Ω → ℝ) (f g : Ω → ℝ) (E : Set Ω)
    (hF : TendstoInMeasure P F atTop f) (hG : TendstoInMeasure P G atTop g)
    (he : ∀ n, ∀ᵐ w ∂P, w ∈ E → F n w = G n w) :
    ∀ᵐ w ∂P, w ∈ E → f w = g w := by
  have hind (n : ℕ) : E.indicator (F n) =ᵐ[P] E.indicator (G n) := by
    filter_upwards [he n] with w hw
    by_cases h : w ∈ E
    · simpa only [indicator_of_mem h] using hw h
    · simp only [indicator_of_notMem h]
  have h := tendstoInMeasure_ae_unique ((hF.indicator E).congr_left hind) (hG.indicator E)
  filter_upwards [h] with w hw hew
  simpa only [indicator_of_mem hew] using hw

/-- Fixed-time agreement of two continuous processes before a clock extends
to simultaneous agreement at all times up to and including that clock. -/
theorem ae_eq_on_stopped_prefix_of_fixed_time (F G : Time → Ω → ℝ) (τ : Ω → Time)
    (hF : ∀ᵐ w ∂P, Continuous (fun t => F t w)) (hG : ∀ᵐ w ∂P, Continuous (fun t => G t w))
    (he : ∀ t, ∀ᵐ w ∂P, t ≤ τ w → F t w = G t w) :
    ∀ᵐ w ∂P, ∀ t ≤ τ w, F t w = G t w := by
  let d : ℕ → Time := denseSeq Time
  filter_upwards [hF,hG,he 0,ae_all_iff.mpr (fun n => he (d n))] with w hc hd hz hh t ht
  by_cases hτ : τ w = 0
  · have ht0 : t = 0 := le_antisymm (hτ ▸ ht) bot_le
    simpa only [ht0] using hz bot_le
  let E : Set Time := {r | F r w = G r w}
  have hE : IsClosed E := isClosed_eq hc hd
  have hJ : Ioo 0 (τ w) ⊆ E := by
    intro r hr
    by_contra hbad
    obtain ⟨n, hn⟩ := (denseRange_denseSeq Time).exists_mem_open
      (isOpen_Ioo.inter hE.isOpen_compl) ⟨r, hr, hbad⟩
    exact hn.2 (hh n hn.1.2.le)
  have hclosure := closure_minimal hJ hE
  rw [closure_Ioo (Ne.symm hτ)] at hclosure
  exact hclosure ⟨bot_le, ht⟩

/-- Convergence in probability on each increasing local event gives global
convergence once the events exhaust almost every sample. -/
theorem tendstoInMeasure_of_event_exhaustion [IsFiniteMeasure P]
    (F : ℕ → Ω → ℝ) (f : Ω → ℝ) (E : ℕ → Set Ω)
    (hEm : ∀ m, MeasurableSet (E m)) (hE : Monotone E)
    (hExhaust : ∀ᵐ w ∂P, ∃ m, w ∈ E m)
    (hLocal : ∀ m, TendstoInMeasure P (fun n => (E m).indicator (F n)) atTop ((E m).indicator f)) :
    TendstoInMeasure P F atTop f := by
  have htail₀ : P (⋂ m, (E m)ᶜ) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.2
    filter_upwards [hExhaust] with w hw
    obtain ⟨m, hm⟩ := hw
    exact fun hin => mem_iInter.mp hin m hm
  have htail₁ := tendsto_measure_iInter_atTop (μ := P)
    (s := fun m => (E m)ᶜ) (fun m => (hEm m).compl.nullMeasurableSet)
    (fun _ _ h => compl_subset_compl.mpr (hE h)) ⟨0, measure_ne_top P _⟩
  rw [htail₀] at htail₁
  have htail : Tendsto (fun m => P.real ((E m)ᶜ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, measureReal_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htail₁
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact Eventually.of_forall fun _ => hb.trans_le measureReal_nonneg
  · intro b hb
    obtain ⟨m, hm⟩ := (htail.eventually (gt_mem_nhds (show 0 < b / 2 by positivity))).exists
    have hlim := (tendstoInMeasure_iff_measureReal_norm.mp (hLocal m)) ε hε
    filter_upwards [hlim.eventually (gt_mem_nhds (show 0 < b / 2 by positivity))] with n hn
    have hs : {w | ε ≤ ‖F n w - f w‖} ⊆ (E m)ᶜ ∪
        {w | ε ≤ ‖(E m).indicator (F n) w - (E m).indicator f w‖} := by
      intro w hw
      by_cases h : w ∈ E m
      · exact Or.inr (by simpa only [mem_ofPred_eq, indicator_of_mem h] using hw)
      · exact Or.inl h
    have hle := (measureReal_mono (μ := P) hs).trans (measureReal_union_le _ _)
    linarith only [hle, hm, hn]

/-- A version of the exhaustion theorem with separate local approximants and
limits, which need agree with the desired processes only on their local events. -/
theorem tendstoInMeasure_of_localized_event_exhaustion [IsFiniteMeasure P]
    (F : ℕ → Ω → ℝ) (f : Ω → ℝ) (E : ℕ → Set Ω)
    (hEm : ∀ m, MeasurableSet (E m)) (hE : Monotone E)
    (hExhaust : ∀ᵐ w ∂P, ∃ m, w ∈ E m)
    (G : ℕ → ℕ → Ω → ℝ) (g : ℕ → Ω → ℝ)
    (hLoc : ∀ m, TendstoInMeasure P (G m) atTop (g m))
    (hF : ∀ m n, ∀ᵐ w ∂P, w ∈ E m → G m n w = F n w)
    (hf : ∀ m, ∀ᵐ w ∂P, w ∈ E m → g m w = f w) : TendstoInMeasure P F atTop f := by
  apply tendstoInMeasure_of_event_exhaustion F f E hEm hE hExhaust
  intro m
  have h₁ (n : ℕ) : (E m).indicator (G m n) =ᵐ[P] (E m).indicator (F n) := by
    filter_upwards [hF m n] with w hw
    by_cases h : w ∈ E m
    · simpa only [indicator_of_mem h] using hw h
    · simp only [indicator_of_notMem h]
  have h₂ : (E m).indicator (g m) =ᵐ[P] (E m).indicator f := by
    filter_upwards [hf m] with w hw
    by_cases h : w ∈ E m
    · simpa only [indicator_of_mem h] using hw h
    · simp only [indicator_of_notMem h]
  exact (hLoc m).indicator (E m) |>.congr h₁ h₂

end ISDE
