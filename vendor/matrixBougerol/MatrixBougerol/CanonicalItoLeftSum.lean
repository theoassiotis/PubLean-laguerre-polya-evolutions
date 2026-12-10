module

public import MatrixBougerol.InitiallyKnownItoReversal
public import MatrixBougerol.ContinuousLocalItoLocality
public import Mathlib.MeasureTheory.Integral.Indicator

/-! Uniform left sums converge to the actual continuous local Itô integral
for arbitrary continuous adapted real integrands. Integer clipping and
countably defined agreement events remove all amplitude and moment bounds. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal MatrixBougerol.InitiallyKnownItoReversal

namespace MatrixBougerol.CanonicalItoLeftSum

/-- A finite-measure approximation lemma: measurable agreement events that
eventually contain almost every sample transfer convergent approximants. -/
theorem tendstoInMeasure_of_agreement_events
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    (F : ℕ → Ω → ℝ) (f : Ω → ℝ) (G : ℕ → ℕ → Ω → ℝ) (g : ℕ → Ω → ℝ)
    (E : ℕ → Set Ω) (hEm : ∀ r, MeasurableSet (E r))
    (hE : ∀ᵐ ω ∂P, ∀ᶠ r in atTop, ω ∈ E r)
    (hagree : ∀ r ω, ω ∈ E r → f ω = g r ω ∧ ∀ n, F n ω = G r n ω)
    (hconv : ∀ r, TendstoInMeasure P (G r) atTop (g r)) :
    TendstoInMeasure P F atTop f := by
  have htail : Tendsto (fun r => P (E r)ᶜ) atTop (𝓝 0) := by
    simpa using tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
      (μ := P) MeasurableSet.empty (fun r => (hEm r).compl)
      (hE.mono fun ω hω => hω.mono fun r hr => by simp [hr])
  have htailR : Tendsto (fun r => P.real (E r)ᶜ) atTop (𝓝 0) := by
    simpa only [measureReal_def] using
      (ENNReal.tendsto_toReal_zero_iff (fun r => measure_ne_top P (E r)ᶜ)).mpr htail
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans_le measureReal_nonneg
  · intro δ hδ
    obtain ⟨r, hr⟩ := (htailR.eventually (gt_mem_nhds (half_pos hδ))).exists
    have hGr := (tendstoInMeasure_iff_measureReal_dist.mp (hconv r)) ε hε
    filter_upwards [hGr.eventually (gt_mem_nhds (half_pos hδ))] with n hn
    have hsub : {ω | ε ≤ dist (F n ω) (f ω)} ⊆
        (E r)ᶜ ∪ {ω | ε ≤ dist (G r n ω) (g r ω)} := by
      intro ω hω
      by_cases he : ω ∈ E r
      · exact Or.inr (by simpa [(hagree r ω he).1, (hagree r ω he).2 n] using hω)
      · exact Or.inl he
    exact (measureReal_mono hsub).trans_lt
      ((measureReal_union_le _ _).trans_lt (by linarith))

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ}

/-- Each actual uniform left sum is measurable; no integrability is needed. -/
theorem randomLeftSum_measurable (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : StronglyAdapted ℱ B) (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (T : ℝ≥0) (n : ℕ) : Measurable (randomLeftSum B K T n) := by
  change Measurable (fun ω => ∑ i ∈ Finset.range (n + 1),
    K (uniformItoTime T n i) ω *
      (B (uniformItoTime T n (i + 1)) ω - B (uniformItoTime T n i) ω))
  exact Finset.measurable_sum _ fun i _ =>
    ((hKa _).mono (ℱ.le _)).measurable.mul
      (((hBa _).mono (ℱ.le _)).measurable.sub ((hBa _).mono (ℱ.le _)).measurable)

/-- The actual local Itô integral is the in-measure limit of literal uniform
left sums for every continuous adapted integrand, without amplitude or moment
assumptions. The Brownian/past-independence data refer to the stated filtration. -/
theorem continuousLocalIto_leftSum_tendstoInMeasure
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (T : ℝ≥0) :
    TendstoInMeasure P (randomLeftSum B K T) atTop
      (continuousLocalIto hB ℱ hBa hind K hKa hKc T) := by
  let Kr := fun (r : ℕ) t ω => realAmplitudeClip r (K t ω)
  have hKra (r) : StronglyAdapted ℱ (Kr r) := fun t =>
    (realAmplitudeClip_continuous r).comp_stronglyMeasurable (hKa t)
  have hKrc (r) : ∀ᵐ ω ∂P, Continuous (fun t => Kr r t ω) :=
    hKc.mono fun _ hc => (realAmplitudeClip_continuous r).comp hc
  let J := continuousLocalIto hB ℱ hBa hind K hKa hKc
  let Jr := fun r => continuousLocalIto hB ℱ hBa hind (Kr r) (hKra r) (hKrc r)
  let E := fun r => {ω | J T ω = Jr r T ω ∧
    ∀ n : ℕ, randomLeftSum B K T n ω = randomLeftSum B (Kr r) T n ω}
  have hJm : Measurable (J T) :=
    (((continuousLocalIto_spec hB ℱ hBa hind K hKa hKc).1 T).mono (ℱ.le T)).measurable
  have hJrm (r) : Measurable (Jr r T) :=
    (((continuousLocalIto_spec hB ℱ hBa hind (Kr r) (hKra r) (hKrc r)).1 T).mono
      (ℱ.le T)).measurable
  have hEm (r) : MeasurableSet (E r) := by
    simpa only [E, ofPred_and, ofPred_forall] using
      (measurableSet_eq_fun hJm (hJrm r)).inter (MeasurableSet.iInter fun n =>
      measurableSet_eq_fun (randomLeftSum_measurable ℱ hBa K hKa T n)
        (randomLeftSum_measurable ℱ hBa (Kr r) (hKra r) T n))
  have hloc (r) := ContinuousLocalItoLocality.continuousLocalIto_prefix_locality
    hB ℱ hBa hind K (Kr r) hKa (hKra r) hKc (hKrc r)
  have hE : ∀ᵐ ω ∂P, ∀ᶠ r in atTop, ω ∈ E r := by
    filter_upwards [hKc, ae_all_iff.mpr hloc] with ω hc hl
    obtain ⟨D, hD⟩ :=
      (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_bound_of_continuousOn hc.continuousOn
    refine eventually_atTop.2 ⟨⌈D⌉₊, fun r hr => ?_⟩
    have heq (t : ℝ≥0) (ht : t ≤ T) : K t ω = Kr r t ω := by
      exact (realAmplitudeClip_eq_of_bound r _ ((hD t ⟨bot_le, ht⟩).trans
        ((Nat.le_ceil D).trans (by exact_mod_cast hr)))).symm
    refine ⟨hl r T heq T le_rfl, ?_⟩
    intro n
    simp only [randomLeftSum, simpleItoSum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [heq _ (uniformItoTime_le T n i (Nat.le_of_lt (Finset.mem_range.mp hi)))]
  exact tendstoInMeasure_of_agreement_events _ _ _ _ E hEm hE
    (fun r ω hω => hω) (fun r => bounded_left_tendsto_canonical hB ℱ hBa hind
      (Kr r) (hKra r) (hKrc r) r
      (Eventually.of_forall fun ω t => realAmplitudeClip_bound r (K t ω)) T)

end MatrixBougerol.CanonicalItoLeftSum
