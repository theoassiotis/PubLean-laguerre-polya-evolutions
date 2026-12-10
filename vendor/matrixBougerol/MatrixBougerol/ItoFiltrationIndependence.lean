module

public import LaguerreEvolution.Internal.ContinuousLocalItoObject

/-!
# Filtration independence of actual continuous local Itô integrals

The Brownian driver and continuous adapted integrand are the same in both
filtrations. Literal left Brownian sums supply a common limit in probability
for bounded integrands. The actual clipped integral characterizations then
give indistinguishability without a deterministic bound on the original
integrand. Neither filtration is assumed contained in the other.
-/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace MatrixBougerol.ItoFiltrationIndependence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ}

/-- The bounded terminal integral is determined by the common literal left
sums, even when its predictable L² input classes use different filtrations. -/
theorem bounded_ito_terminal_filtration_independent
    (hB : IsPreBrownianReal B P) (ℱ 𝒢 : Filtration ℝ≥0 mΩ)
    (hBaF : StronglyAdapted ℱ B) (hBaG : StronglyAdapted 𝒢 B)
    (hindF : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hindG : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (𝒢 s) P)
    (K : ℝ≥0 → Ω → ℝ) (hKaF : StronglyAdapted ℱ K) (hKaG : StronglyAdapted 𝒢 K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (C T : ℝ≥0)
    (hKb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ))
    (H : predictableL2Closure ℱ P) (G : predictableL2Closure 𝒢 P)
    (hH : (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand K T)
    (hG : (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand K T) :
    itoTerminalIsometry hB ℱ hBaF hindF H =ᵐ[P]
      itoTerminalIsometry hB 𝒢 hBaG hindG G := by
  let HF := continuousAdaptedInput ℱ K hKaF hKc C T hKb
  let HG := continuousAdaptedInput 𝒢 K hKaG hKc C T hKb
  have heH : H = HF := Subtype.ext (Lp.ext (hH.trans
    (continuousAdaptedInput_coeFn ℱ K hKaF hKc C T hKb).symm))
  have heG : G = HG := Subtype.ext (Lp.ext (hG.trans
    (continuousAdaptedInput_coeFn 𝒢 K hKaG hKc C T hKb).symm))
  rw [heH, heG]
  let S := fun n => simpleItoSum B (uniformItoTime T n)
    (fun i => K (uniformItoTime T n i)) (n + 1)
  have hSF : TendstoInMeasure P S atTop (itoTerminalIsometry hB ℱ hBaF hindF HF) := by
    apply TendstoInMeasure.congr (fun n => uniformItoSumLp_coeFn hB ℱ hindF K hKaF
      (boundedAdapted_memLp_two ℱ K hKaF C hKb) T n) ae_eq_rfl
    exact tendstoInMeasure_of_tendsto_Lp (continuousAdapted_uniformItoSum_tendsto hB ℱ hBaF hindF
      K hKaF hKc C T hKb)
  have hSG : TendstoInMeasure P S atTop (itoTerminalIsometry hB 𝒢 hBaG hindG HG) := by
    apply TendstoInMeasure.congr (fun n => uniformItoSumLp_coeFn hB 𝒢 hindG K hKaG
      (boundedAdapted_memLp_two 𝒢 K hKaG C hKb) T n) ae_eq_rfl
    exact tendstoInMeasure_of_tendsto_Lp (continuousAdapted_uniformItoSum_tendsto hB 𝒢 hBaG hindG
      K hKaG hKc C T hKb)
  exact tendstoInMeasure_ae_unique hSF hSG

/-- One full-measure event identifies the actual continuous local Itô
integrals for all times, with no amplitude bound or filtration inclusion. -/
theorem continuousLocalIto_filtration_independent
    (hB : IsBrownianReal B P) (ℱ 𝒢 : Filtration ℝ≥0 mΩ)
    (hBaF : StronglyAdapted ℱ B) (hBaG : StronglyAdapted 𝒢 B)
    (hindF : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hindG : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (𝒢 s) P)
    (K : ℝ≥0 → Ω → ℝ) (hKaF : StronglyAdapted ℱ K) (hKaG : StronglyAdapted 𝒢 K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) :
    ∀ᵐ ω ∂P, ∀ t,
      continuousLocalIto hB ℱ hBaF hindF K hKaF hKc t ω =
        continuousLocalIto hB 𝒢 hBaG hindG K hKaG hKc t ω := by
  obtain ⟨_, _, I, hIf, hFchar⟩ := continuousLocalIto_spec hB ℱ hBaF hindF K hKaF hKc
  obtain ⟨_, _, J, hJf, hGchar⟩ := continuousLocalIto_spec hB 𝒢 hBaG hindG K hKaG hKc
  let Kn := fun (n : ℕ) t ω => realAmplitudeClip n (K t ω)
  have hnaF (n : ℕ) : StronglyAdapted ℱ (Kn n) := fun t =>
    (realAmplitudeClip_continuous n).comp_stronglyMeasurable (hKaF t)
  have hnaG (n : ℕ) : StronglyAdapted 𝒢 (Kn n) := fun t =>
    (realAmplitudeClip_continuous n).comp_stronglyMeasurable (hKaG t)
  have hnc (n : ℕ) : ∀ᵐ ω ∂P, Continuous (fun t => Kn n t ω) :=
    hKc.mono fun _ h => (realAmplitudeClip_continuous n).comp h
  have hnb (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, ‖Kn n t ω‖ ≤ ((n : ℝ≥0) : ℝ) :=
    Eventually.of_forall fun ω t => realAmplitudeClip_bound n (K t ω)
  have hIJfixed (n : ℕ) (T : ℝ≥0) : I n T =ᵐ[P] J n T := by
    obtain ⟨H, hH, hI⟩ := (hIf n).2.2.2.2 T
    obtain ⟨G, hG, hJ⟩ := (hJf n).2.2.2.2 T
    have hterm := bounded_ito_terminal_filtration_independent hB.toIsPreBrownianReal ℱ 𝒢
      hBaF hBaG hindF hindG (Kn n) (hnaF n) (hnaG n) (hnc n) n T (hnb n) H G hH hG
    exact hI.trans (hterm.trans hJ.symm)
  have hIJ (n : ℕ) := continuous_process_indistinguishable (I n) (J n)
    (hIf n).2.2.1 (hJf n).2.2.1 (hIJfixed n)
  filter_upwards [hKc, hFchar, hGchar, ae_all_iff.mpr hIJ] with ω hKω hFω hGω hIJω
  intro t
  obtain ⟨D, hD⟩ :=
    (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) t)).exists_bound_of_continuousOn hKω.continuousOn
  let n : ℕ := ⌈D⌉₊
  have hb (s : ℝ≥0) (hs : s ≤ t) : ‖K s ω‖ ≤ (n : ℝ) :=
    (hD s ⟨bot_le, hs⟩).trans (Nat.le_ceil D)
  exact (hFω t n hb t le_rfl).trans ((hIJω n t).trans (hGω t n hb t le_rfl).symm)

end MatrixBougerol.ItoFiltrationIndependence
