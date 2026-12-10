module

public import InterlacingDiffusions.Analysis.ScalarDiffusionUnreflectedTransform
public import InterlacingDiffusions.Analysis.ScalarDiffusionPrefixCanonical
public import InterlacingDiffusions.Analysis.ScalarDiffusionLipschitz

/-! Strong uniqueness on a shared compact scalar stopping prefix under the
exact interior assumption (R). Actual forward scale Itô transforms the given
canonical equations; no uniqueness-in-law or Markov conclusion is inferred. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- A compact Lipschitz noise bound supplies the exact linear-modulus
constant used by the checked YW uniqueness theorem. -/
theorem scalar_lipschitz_noise_bound {σ : ℝ → ℝ} {p q : ℝ} (hpq : p ≤ q)
    {L : ℝ≥0} (hL : LipschitzOnWith L σ (Icc p q)) :
    ∃ K : ℝ≥0, ∀ z ∈ Icc p q, ∀ w ∈ Icc p q,
      (σ z - σ w)^2 ≤ (K : ℝ) * |z-w| := by
  let K : ℝ≥0 := L^2 * (q-p).toNNReal
  refine ⟨K, ?_⟩
  intro z hz w hw
  have hn : |σ z-σ w| ≤ (L : ℝ)*|z-w| := by
    simpa only [Real.dist_eq] using hL.dist_le_mul z hz w hw
  have hd : |z-w| ≤ q-p := abs_le.mpr ⟨by linarith [hz.1, hw.2], by linarith [hz.2, hw.1]⟩
  have hsq : (σ z-σ w)^2 ≤ (L : ℝ)^2*|z-w|^2 := by
    have h := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg L.coe_nonneg (abs_nonneg _))).mpr hn
    simpa only [sq_abs, mul_pow] using h
  have hd2 : |z-w|^2 ≤ (q-p)*|z-w| := by nlinarith [abs_nonneg (z-w)]
  calc
    (σ z-σ w)^2 ≤ (L : ℝ)^2*|z-w|^2 := hsq
    _ ≤ (L : ℝ)^2*((q-p)*|z-w|) := mul_le_mul_of_nonneg_left hd2 (sq_nonneg _)
    _ = (K : ℝ)*|z-w| := by
      dsimp [K]
      rw [max_eq_left (sub_nonneg.mpr hpq)]
      ring

/-- Actual forward-scale transport of the supplied canonical original
coefficient equation. The common smooth test is an explicitly constructed
extension in the application below. -/
theorem scalar_unreflected_forward_scale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {c p q : ℝ} (hc : c ∈ I) (hI : Icc p q ⊆ I)
    {cutoff : Ω → ℝ≥0}
    (S : UnreflectedPrefixEquation P B hB ℱ hBa hind (fun y => Real.sqrt (2*a y)) b cutoff)
    (hSD : ∀ᵐ ω ∂P, ∀ t, t ≤ cutoff ω → S.path t ω ∈ Icc p q)
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hge : ∀ y ∈ Icc p q, g =ᶠ[𝓝 y] scalarScalePrimitive a b c 1) :
    ∃ Q : UnreflectedPrefixEquation P B hB ℱ hBa hind
      (fun z => scalarScaleDensity a b c 1 (scalarScaleInverse a b I c 1 z) *
        Real.sqrt (2*a (scalarScaleInverse a b I c 1 z))) (fun _ => 0) cutoff,
      Q.path = fun t ω => g (S.path t ω) := by
  apply scalar_unreflected_prefix_C2_transform hB ℱ hBa hind S g hg
  · filter_upwards [hSD] with ω hd t ht
    have hy := hI (hd t ht)
    have he := hge _ (hd t ht)
    rw [he.deriv_eq, he.self_of_nhds, (R.hasDerivAt_scalePrimitive hc hy 1).deriv,
      R.scaleInverse_scale hc (by norm_num : (0 : ℝ) < 1) hy]
  · filter_upwards [hSD] with ω hd t ht
    have hy := hI (hd t ht)
    have he := hge _ (hd t ht)
    have htwo (f : ℝ → ℝ) : iteratedDeriv 2 f = deriv (deriv f) := by
      rw [show (2 : ℕ) = 1+1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    rw [htwo, he.deriv.deriv_eq, he.deriv_eq,
      Real.sq_sqrt (mul_nonneg (by norm_num) (R.positive _ hy).le)]
    have h := R.scalePrimitive_generator_zero (k := 1) hc hy
    convert h using 1
    ring

/-- Exact-(R) strong uniqueness on any genuine shared compact closed-exit
prefix, for arbitrary canonical source continuations. The original b is only
continuous; Lipschitz regularity is derived for the scale noise instead. -/
theorem scalar_unreflected_pathwise_unique_of_regular {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {p q : ℝ} (hpq : p ≤ q) (hI : Icc p q ⊆ I)
    {sensor : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hqa : StronglyAdapted ℱ sensor) (hqc : ∀ᵐ ω ∂P, Continuous (fun t => sensor t ω))
    (S U : UnreflectedPrefixEquation P B hB ℱ hBa hind
      (fun y => Real.sqrt (2*a y)) b (boundedClosedExitTime sensor T))
    (hSD : ∀ᵐ ω ∂P, ∀ t, t ≤ boundedClosedExitTime sensor T ω → S.path t ω ∈ Icc p q)
    (hUD : ∀ᵐ ω ∂P, ∀ t, t ≤ boundedClosedExitTime sensor T ω → U.path t ω ∈ Icc p q)
    (h0 : S.path 0 =ᵐ[P] U.path 0) :
    ∀ᵐ ω ∂P, ∀ t, t ≤ boundedClosedExitTime sensor T ω → S.path t ω = U.path t ω := by
  have hp : p ∈ I := hI ⟨le_rfl, hpq⟩
  have hq : q ∈ I := hI ⟨hpq, le_rfl⟩
  let s := scalarScalePrimitive a b p 1
  have hm := R.scalePrimitive_strictMonoOn hp (by norm_num : (0 : ℝ) < 1)
  obtain ⟨g, hg, _hgs, _hgb, hge⟩ := exists_scalar_C2_segment_extension R.isOpen
    (R.scalePrimitive_contDiffOn hp 1) hpq hI
  obtain ⟨Q, hQ⟩ := scalar_unreflected_forward_scale hB ℱ hBa hind R hp hI S hSD g hg hge
  obtain ⟨V, hV⟩ := scalar_unreflected_forward_scale hB ℱ hBa hind R hp hI U hUD g hg hge
  have himage : Icc (s p) (s q) ⊆ s '' I := by
    rw [← R.scalePrimitive_image_segment hp (by norm_num : (0 : ℝ) < 1) hpq hI]
    exact image_mono hI
  obtain ⟨L, hL⟩ := R.scaleNoise_lipschitzOn_segment hp (by norm_num : (0 : ℝ) < 1) himage
  obtain ⟨K, hK⟩ := scalar_lipschitz_noise_bound (hm.monotoneOn hp hq hpq) hL
  have hQD : ∀ᵐ ω ∂P, ∀ t, t ≤ boundedClosedExitTime sensor T ω → Q.path t ω ∈ Icc (s p) (s q) := by
    filter_upwards [hSD] with ω hd t ht
    rw [hQ]
    dsimp only
    rw [(hge _ (hd t ht)).self_of_nhds]
    exact ⟨hm.monotoneOn hp (hI (hd t ht)) (hd t ht).1,
      hm.monotoneOn (hI (hd t ht)) hq (hd t ht).2⟩
  have hVD : ∀ᵐ ω ∂P, ∀ t, t ≤ boundedClosedExitTime sensor T ω → V.path t ω ∈ Icc (s p) (s q) := by
    filter_upwards [hUD] with ω hd t ht
    rw [hV]
    dsimp only
    rw [(hge _ (hd t ht)).self_of_nhds]
    exact ⟨hm.monotoneOn hp (hI (hd t ht)) (hd t ht).1,
      hm.monotoneOn (hI (hd t ht)) hq (hd t ht).2⟩
  have hQV : ∀ᵐ ω ∂P, ∀ t, t ≤ boundedClosedExitTime sensor T ω → Q.path t ω = V.path t ω := by
    apply Q.pathwise_unique_of_modulus V hqa hqc scalarLinearYWModulus K
      (fun z hz w hw _ => hK z hz w hw) hQD hVD 0 (by simp)
    filter_upwards [h0] with ω he
    rw [hQ, hV]
    exact congrArg g he
  filter_upwards [hQV, hSD, hUD] with ω he hs hu t ht
  apply hm.injOn (hI (hs t ht)) (hI (hu t ht))
  have h := he t ht
  rw [hQ, hV] at h
  dsimp only at h
  rw [(hge _ (hs t ht)).self_of_nhds, (hge _ (hu t ht)).self_of_nhds] at h
  exact h

end InterlacingDiffusions.Stochastic
