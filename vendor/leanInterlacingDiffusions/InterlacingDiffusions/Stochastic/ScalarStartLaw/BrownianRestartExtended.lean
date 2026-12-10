module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianRestart

/-! Restart at a potentially infinite stopping clock on its finite event. -/

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic

private theorem brownianFuture_aemeasurable_of_measurable_clock
    {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {B : ℝ≥0 → Ω → E}
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ᵐ ω ∂P, Continuous (B · ω))
    {r : Ω → ℝ≥0} (hr : Measurable r) : AEMeasurable (brownianFuture B r) P := by
  apply brownianFuture_aemeasurable_of_stoppingTime
    (ℱ := Filtration.const ℝ≥0 m le_rfl) hBm hBc
  intro t
  change MeasurableSet {ω | (r ω : WithTop ℝ≥0) ≤ ↑t}
  rw [show {ω | (r ω : WithTop ℝ≥0) ≤ ↑t} = r ⁻¹' Iic t from
    Set.ext fun ω => WithTop.coe_le_coe]
  exact hr measurableSet_Iic

/-- Deterministic future-law factorization extends to each stopped event
contained in the finite event of a potentially infinite clock. -/
theorem brownianFuture_map_restrict_of_stoppingTime_of_finite_event_of_deterministic
    {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {ℱ : Filtration ℝ≥0 m} {B : ℝ≥0 → Ω → E}
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ᵐ ω ∂P, Continuous (B · ω))
    (hLaw : ∀ a : ℝ≥0, IdentDistrib (brownianFuture B (fun _ => a)) (fun ω t => B t ω) P P)
    (hInd : ∀ a : ℝ≥0,
      Indep (MeasurableSpace.comap (brownianFuture B (fun _ => a)) inferInstance) (ℱ a) P)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    (hAf : A ⊆ {ω | τ ω ≠ ⊤}) :
    (P.restrict A).map (brownianFuture B (fun ω => (τ ω).untopA)) =
      P A • P.map (fun ω t => B t ω) := by
  let D (n : ℕ) := A ∩ {ω | τ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)}
  let r (n : ℕ) (ω : Ω) := (min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0)).untopA
  let X := brownianFuture B (fun ω => (τ ω).untopA)
  let ν : Measure (ℝ≥0 → E) := P.map (fun ω t => B t ω)
  have hr_eq (n : ℕ) (ω : Ω) :
      (r n ω : WithTop ℝ≥0) = min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0) := by
    have hn : min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0) ≠ ⊤ :=
      ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
    simp only [r, WithTop.untopA_eq_untop hn, WithTop.coe_untop]
  have hr (n : ℕ) : IsStoppingTime ℱ (fun ω => (r n ω : WithTop ℝ≥0)) := by
    simp_rw [hr_eq]
    exact hτ.min_const (n : ℝ≥0)
  have hEn (n : ℕ) : MeasurableSet[ℱ (n : ℝ≥0)] (D n) :=
    ((hτ.measurableSet A).mp hA).2 _
  have hE (n : ℕ) : MeasurableSet[(hr n).measurableSpace] (D n) := by
    refine ((hr n).measurableSet (D n)).mpr ⟨le_iSup ℱ (n : ℝ≥0) _ (hEn n), fun t => ?_⟩
    simp_rw [hr_eq]
    by_cases ht : (n : ℝ≥0) ≤ t
    · have hEvent : {ω : Ω | min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0) ≤ ↑t} = univ := by
        exact eq_univ_of_forall fun ω => (min_le_right _ _).trans (WithTop.coe_le_coe.mpr ht)
      rw [hEvent, inter_univ]
      exact ℱ.mono ht _ (hEn n)
    · have hEvent : D n ∩
          {ω : Ω | min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0) ≤ ↑t} = A ∩ {ω | τ ω ≤ ↑t} := by
        ext ω
        have ht' : (t : WithTop ℝ≥0) ≤ ((n : ℝ≥0) : WithTop ℝ≥0) :=
          WithTop.coe_le_coe.mpr (le_of_not_ge ht)
        simp only [D, mem_inter_iff, mem_ofPred_eq, min_le_iff,
          WithTop.coe_le_coe, ht, or_false]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans ht'⟩, h.2⟩⟩
      rw [hEvent]
      exact ((hτ.measurableSet A).mp hA).2 t
  have hX : AEMeasurable X P :=
    brownianFuture_aemeasurable_of_measurable_clock hBm hBc hτ.measurable'.untopA
  have hEq (n : ℕ) : (P.restrict (D n)).map X = P (D n) • ν := by
    have hOn : X =ᵐ[P.restrict (D n)] brownianFuture B (r n) := by
      filter_upwards [ae_restrict_mem (ℱ.le _ _ (hEn n)) (μ := P)] with ω hω
      have hω' : τ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0) := hω.2
      have hClock : r n ω = (τ ω).untopA := congrArg WithTop.untopA (min_eq_left hω')
      funext t
      change B ((τ ω).untopA + t) ω - B (τ ω).untopA ω =
        B (r n ω + t) ω - B (r n ω) ω
      rw [hClock]
    rw [Measure.map_congr hOn]
    exact brownianFuture_map_restrict_of_stoppingTime_of_deterministic
      hBm hBc hLaw hInd (hr n) (hE n)
  have hUnion : (⋃ n, D n) = A := by
    ext ω
    constructor
    · intro hω
      obtain ⟨n, hn⟩ := mem_iUnion.mp hω
      exact hn.1
    · intro hω
      have hω' := hAf hω
      lift τ ω to ℝ≥0 using hω' with t ht
      obtain ⟨n, hn⟩ := exists_nat_ge t
      refine mem_iUnion.mpr ⟨n, hω, ?_⟩
      change τ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)
      simpa only [← ht, WithTop.coe_le_coe] using hn
  have hMono : Monotone D := by
    intro j k hjk ω hω
    have hω' : τ ω ≤ ((j : ℝ≥0) : WithTop ℝ≥0) := hω.2
    refine ⟨hω.1, ?_⟩
    change τ ω ≤ ((k : ℝ≥0) : WithTop ℝ≥0)
    exact hω'.trans (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hjk))
  ext C hC
  have hTerm (n : ℕ) : P (X ⁻¹' C ∩ D n) = P (D n) * ν C := by
    have he := congrArg (fun μ : Measure (ℝ≥0 → E) => μ C) (hEq n)
    simpa only [Measure.map_apply_of_aemeasurable
      (hX.mono_measure Measure.restrict_le_self) hC,
      Measure.restrict_apply₀' ((ℱ.le _ _ (hEn n)).nullMeasurableSet),
      Measure.smul_apply, smul_eq_mul] using he
  rw [Measure.map_apply_of_aemeasurable (hX.mono_measure Measure.restrict_le_self) hC,
    Measure.restrict_apply₀' ((hτ.measurableSpace_le A hA).nullMeasurableSet),
    Measure.smul_apply, smul_eq_mul, ← hUnion, inter_iUnion, hMono.measure_iUnion,
    (show Monotone (fun n => X ⁻¹' C ∩ D n) from fun _ _ hn =>
      inter_subset_inter_right _ (hMono hn)).measure_iUnion,
    ENNReal.iSup_mul]
  exact iSup_congr hTerm

/-- The literal Brownian future of a potentially infinite stopping clock
has the Brownian path law on each stopped event contained in the finite
event. The totalized clock in the formula uses its actual value on that event. -/
theorem brownianFuture_map_restrict_of_stoppingTime_of_finite_event
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 m} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance)
      (ℱ s) P)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    (hAf : A ⊆ {ω | τ ω ≠ ⊤}) :
    (P.restrict A).map (brownianFuture B (fun ω => (τ ω).untopA)) =
      P A • P.map (fun ω t => B t ω) := by
  have hBm (t) : Measurable (B t) := ((hBa t).mono (ℱ.le t)).measurable
  exact brownianFuture_map_restrict_of_stoppingTime_of_finite_event_of_deterministic hBm hB.cont
    (brownianFuture_identDistrib_const hB hBm) (brownianFuture_indep_const hBa hind) hτ hA hAf

/-- Conditioning on a stopped event together with finite occurrence of the
clock gives an unnormalised Brownian future path law. -/
theorem brownianFuture_map_restrict_of_stoppingTime_inter_finite
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 m} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance)
      (ℱ s) P)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) :
    (P.restrict (A ∩ {ω | τ ω ≠ ⊤})).map (brownianFuture B (fun ω => (τ ω).untopA)) =
      P (A ∩ {ω | τ ω ≠ ⊤}) • P.map (fun ω t => B t ω) := by
  have hFinite : MeasurableSet[hτ.measurableSpace] {ω | τ ω ≠ ⊤} :=
    ((measurableSet_singleton ⊤).preimage hτ.measurable).compl
  exact brownianFuture_map_restrict_of_stoppingTime_of_finite_event hB hBa hind hτ
    (hA.inter hFinite) inter_subset_right

end InterlacingDiffusions.Stochastic
