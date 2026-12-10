module

public import InterlacingDiffusions.Stochastic.YamadaWatanabePrefixUniqueness
public import InterlacingDiffusions.Stochastic.YamadaWatanabePrefixRestriction

/-! Actual prefix consistency of canonical integrals and reflected equations.
No path, net or push consistency is assumed by the uniqueness producer. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}

/-- The actual canonical local integral depends only on its actual integrand
through the common samplewise prefix. No stopping-time hypothesis is needed
for this locality assertion on one common full event. -/
theorem continuousLocalIto_congr_on_prefix (K L : ℝ≥0 → Ω → ℝ)
    (hKa : StronglyAdapted ℱ K) (hLa : StronglyAdapted ℱ L)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (hLc : ∀ᵐ ω ∂P, Continuous (fun t => L t ω))
    (τ : Ω → ℝ≥0) (hKL : ∀ᵐ ω ∂P, ∀ t, t ≤ τ ω → K t ω = L t ω) :
    ∀ᵐ ω ∂P, ∀ t, t ≤ τ ω → continuousLocalIto hB ℱ hBa hind K hKa hKc t ω =
      continuousLocalIto hB ℱ hBa hind L hLa hLc t ω := by
  obtain ⟨_, _, I, hIf, hchar⟩ := continuousLocalIto_spec hB ℱ hBa hind L hLa hLc
  let Ln := fun n t ω => realAmplitudeClip n (L t ω)
  have hLna (n) : StronglyAdapted ℱ (Ln n) := fun t =>
    (realAmplitudeClip_continuous n).comp_stronglyMeasurable (hLa t)
  have hLnc (n) : ∀ᵐ ω ∂P, Continuous (fun t => Ln n t ω) :=
    hLc.mono fun _ h => (realAmplitudeClip_continuous n).comp h
  have hLnb (n) : ∀ᵐ ω ∂P, ∀ t, ‖Ln n t ω‖ ≤ ((n : ℝ≥0) : ℝ) :=
    Eventually.of_forall fun _ _ => realAmplitudeClip_bound _ _
  have hKI (n) := continuousLocalIto_prefix_bounded_agreement hB ℱ hBa hind K hKa hKc
    (Ln n) (hLna n) (hLnc n) n (hLnb n) (I n) (hIf n).2.2.1 (hIf n).2.2.2.2
  filter_upwards [hLc, hKL, hchar, ae_all_iff.mpr hKI] with ω hl hkl hc hki
  intro T hT
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_bound_of_continuousOn hl.continuousOn
  let n : ℕ := ⌈C⌉₊
  have hb (s : ℝ≥0) (hs : s ≤ T) : ‖L s ω‖ ≤ (n : ℝ) :=
    (hC s ⟨bot_le, hs⟩).trans (Nat.le_ceil C)
  have he : ∀ s ≤ T, K s ω = Ln n s ω := fun s hs =>
    (hkl s (hs.trans hT)).trans (realAmplitudeClip_eq_of_bound n _ (hb s hs)).symm
  exact (hki n T he T le_rfl).trans (hc T n hb T le_rfl).symm

/-- Equality of actual paths on a prefix determines the actual signed
regulator net there through the original stochastic equations. This is an
internal locality adapter; the producer below proves its path premise. -/
theorem ReflectedPrefixEquation.regulator_net_eq_on_prefix
    {σ b : ℝ → ℝ} {lower upper : Ω → C(ℝ≥0, ℝ)} {τ : Ω → ℝ≥0}
    (S R : ReflectedPrefixEquation P B hB ℱ hBa hind σ b lower upper τ)
    (hp : ∀ᵐ ω ∂P, ∀ t, t ≤ τ ω → S.path t ω = R.path t ω) :
    ∀ᵐ ω ∂P, ∀ t, t ≤ τ ω →
      S.lowerPush ω t - S.upperPush ω t = R.lowerPush ω t - R.upperPush ω t := by
  have hnoise : ∀ᵐ ω ∂P, ∀ t, t ≤ τ ω → S.noise t ω = R.noise t ω := by
    filter_upwards [hp, S.noise_prefix, R.noise_prefix] with ω h hs hr t ht
    rw [hs t ht, hr t ht, h t ht]
  have hIto := continuousLocalIto_congr_on_prefix (hB := hB) (hBa := hBa) (hind := hind)
    S.noise R.noise S.noise_adapted R.noise_adapted S.noise_continuous R.noise_continuous τ hnoise
  filter_upwards [hp, hIto, S.drift_prefix, R.drift_prefix, S.integral_equation,
    R.integral_equation] with ω h hn hS hR heS heR
  intro t ht
  have hd : (∫ r in Ioc (0 : ℝ) (t : ℝ), S.drift r.toNNReal ω) =
      ∫ r in Ioc (0 : ℝ) (t : ℝ), R.drift r.toNNReal ω := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have hrτ := (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht
    change S.drift r.toNNReal ω = R.drift r.toNNReal ω
    rw [hS _ hrτ, hR _ hrτ, h _ hrτ]
  have hs := heS t ht
  have hr := heR t ht
  rw [h t ht, h 0 bot_le, hd, hn t ht] at hs
  linarith only [hs, hr]

/-- Actual YW uniqueness on the smaller raw closed-exit clock proves path
AND net consistency of equations constructed at different cutoffs. Neither
consistency conclusion is a hypothesis. -/
theorem ReflectedPrefixEquation.path_net_consistent
    {σ b : ℝ → ℝ} {lower upper : Ω → C(ℝ≥0, ℝ)}
    {q : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {θ : Ω → ℝ≥0}
    (S : ReflectedPrefixEquation P B hB ℱ hBa hind σ b lower upper (boundedClosedExitTime q T))
    (R : ReflectedPrefixEquation P B hB ℱ hBa hind σ b lower upper θ)
    (hcut : ∀ᵐ ω ∂P, boundedClosedExitTime q T ω ≤ θ ω)
    (hqa : StronglyAdapted ℱ q) (hqc : ∀ᵐ ω ∂P, Continuous (fun t => q t ω))
    {D₀ : Set ℝ} {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (K : ℝ≥0)
    (hnoise : ∀ x ∈ D₀, ∀ y ∈ D₀, x ≠ y → (σ x - σ y) ^ 2 ≤ (K : ℝ) * ρ |x-y|)
    (hSD : ∀ᵐ ω ∂P, ∀ t, t ≤ boundedClosedExitTime q T ω → S.path t ω ∈ D₀)
    (hRD : ∀ᵐ ω ∂P, ∀ t, t ≤ boundedClosedExitTime q T ω → R.path t ω ∈ D₀)
    (L : ℝ≥0) (hb : LipschitzOnWith L b D₀) (h0 : S.path 0 =ᵐ[P] R.path 0) :
    ∀ᵐ ω ∂P, ∀ t, t ≤ boundedClosedExitTime q T ω →
      S.path t ω = R.path t ω ∧
      S.lowerPush ω t - S.upperPush ω t = R.lowerPush ω t - R.upperPush ω t := by
  let R' := R.restrictPrefix (boundedClosedExitTime q T) hcut lower upper
    (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)
  have hp := S.pathwise_unique R' hqa hqc (hρ.testFamilyOn σ D₀ K hnoise) hSD hRD L hb h0
  have hn := S.regulator_net_eq_on_prefix R' hp
  filter_upwards [hp, hn] with ω h hn t ht
  exact ⟨h t ht, hn t ht⟩

end InterlacingDiffusions.Stochastic
