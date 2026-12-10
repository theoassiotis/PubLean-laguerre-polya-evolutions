module

public import LaguerrePolyaEvolutions.EventLocalisation
public import Mathlib.MeasureTheory.Integral.Prod

/-! Test-event and Fubini steps in Proposition 3.3, after (49). The stopped backward
Itô local-martingale assertion is a premise of these steps. The test event is on
the supplied solution filtration. The dual expectation uses a separate probability law. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace LaguerrePolyaEvolutions

open GLNSpde.Draft

/-- The bounded backward local martingale has constant mean on its finite horizon. -/
theorem integral_at_horizon_eq_of_bounded_localMartingale
    {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {Z : Process Ω ℝ} (hZ : isLocalMartingale P F Z)
    {T : Time} {c : ℝ} (hc : ∀ᵐ ω ∂P, ∀ s ≤ T, ‖Z s ω‖ ≤ c) :
    (∫ ω, Z T ω ∂P) = ∫ ω, Z 0 ω ∂P := by
  have h := isLocalMartingale_setIntegral_eq_of_event_envelope hZ
    (show (0 : Time) ≤ T from bot_le) (MeasurableSet.univ : MeasurableSet[F 0] univ)
    (MeasurableSet.univ : MeasurableSet[F 0] univ) (integrable_const c).integrableOn
    (by simpa only [Measure.restrict_univ] using hc)
  simpa only [univ_inter, Measure.restrict_univ] using h.symm

/-- Complex version, used for the signed dual and its complex potential. -/
theorem integral_at_horizon_eq_of_bounded_complexLocalMartingale
    {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {Z : Process Ω ℂ} (hZ : isComplexLocalMartingale P F Z)
    (hZa : StronglyAdapted F Z)
    {T : Time} {c : ℝ} (hc : ∀ᵐ ω ∂P, ∀ s ≤ T, ‖Z s ω‖ ≤ c) :
    (∫ ω, Z T ω ∂P) = ∫ ω, Z 0 ω ∂P := by
  have h := isComplexLocalMartingale_setIntegral_eq_of_event_envelope hZ hZa
    (show (0 : Time) ≤ T from bot_le) (MeasurableSet.univ : MeasurableSet[F 0] univ)
    (MeasurableSet.univ : MeasurableSet[F 0] univ) (integrable_const c).integrableOn
    (by simpa only [Measure.restrict_univ] using hc)
  simpa only [univ_inter, Measure.restrict_univ] using h.symm

/-- Independence in (41) and (42) is implemented by integrating on the product of the
restricted original law and the dual law. The test-event restriction stays in place. -/
theorem setIntegral_dual_expectation {Ω Λ S D 𝕜 : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
    [MeasurableSpace S] [MeasurableSpace D] [RCLike 𝕜]
    (P : Measure Ω) [IsFiniteMeasure P] (ν : Measure Λ) [IsFiniteMeasure ν] (A : Set Ω)
    {X : Ω → S} (hX : Measurable X) {terminal : Λ → D} (ht : Measurable terminal)
    {w : Λ → 𝕜} (hw : Measurable w) {H : S → D → 𝕜} (hH : Measurable (Function.uncurry H))
    (hbounded : ∀ᵐ p ∂ν, ∀ g, ‖w p * H g (terminal p)‖ ≤ 1) :
    (∫ p, w p * (∫ ω in A, H (X ω) (terminal p) ∂P) ∂ν) =
      ∫ ω in A, ∫ p, w p * H (X ω) (terminal p) ∂ν ∂P := by
  let f (q : Ω × Λ) := w q.2 * H (X q.1) (terminal q.2)
  have hf : Measurable f := (hw.comp measurable_snd).mul <|
    hH.comp ((hX.comp measurable_fst).prodMk (ht.comp measurable_snd))
  have hbd : ∀ᵐ q ∂(P.restrict A).prod ν, ‖f q‖ ≤ 1 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_le hf.norm measurable_const)).mpr <|
      Eventually.of_forall fun ω => hbounded.mono fun p hp => hp (X ω)
  have hI : Integrable f ((P.restrict A).prod ν) :=
    Integrable.of_bound hf.aestronglyMeasurable 1 hbd
  simp_rw [← integral_const_mul]
  exact (integral_prod_symm f hI).symm.trans (integral_prod f hI)

/-- Remove the signed initial-data cutoff after the bounded duality calculation. -/
theorem setIntegral_eq_of_cutoff_tests {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    (P : Measure Ω) [IsFiniteMeasure P] (A : Set Ω) {B : ℕ → Set Ω}
    (hB : ∀ k, MeasurableSet (B k))
    (hexhaust : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ω ∈ B k)
    {f g : Ω → 𝕜} (hf : Measurable f) (hg : Measurable g)
    {c : ℝ} (hfb : ∀ ω, ‖f ω‖ ≤ c) (hgb : ∀ ω, ‖g ω‖ ≤ c)
    (he : ∀ k, (∫ ω in A ∩ B k, f ω ∂P) = ∫ ω in A ∩ B k, g ω ∂P) :
    (∫ ω in A, f ω ∂P) = ∫ ω in A, g ω ∂P := by
  have hlim {u : Ω → 𝕜} (hu : Measurable u) (hub : ∀ ω, ‖u ω‖ ≤ c) :
      Tendsto (fun k => ∫ ω in A ∩ B k, u ω ∂P) atTop (𝓝 (∫ ω in A, u ω ∂P)) := by
    have hrew (k : ℕ) :
        (∫ ω in A ∩ B k, u ω ∂P) = ∫ ω in A, (B k).indicator u ω ∂P := by
      rw [integral_indicator (hB k), Measure.restrict_restrict (hB k), inter_comm]
    simp_rw [hrew]
    apply tendsto_integral_of_dominated_convergence (fun _ => max c 0)
    · intro k
      exact (hu.indicator (hB k)).aestronglyMeasurable
    · exact integrable_const _
    · intro k
      apply Eventually.of_forall
      intro ω
      by_cases hm : ω ∈ B k
      · rw [indicator_of_mem hm]
        exact (hub ω).trans (le_max_left _ _)
      · rw [indicator_of_notMem hm, norm_zero]
        exact le_max_right _ _
    · apply ae_restrict_of_ae
      filter_upwards [hexhaust] with ω hω
      apply tendsto_const_nhds.congr'
      filter_upwards [hω] with k hk
      exact (indicator_of_mem hk _).symm
  have hl := hlim hf hfb
  simp_rw [he] at hl
  exact tendsto_nhds_unique hl (hlim hg hgb)

end LaguerrePolyaEvolutions
