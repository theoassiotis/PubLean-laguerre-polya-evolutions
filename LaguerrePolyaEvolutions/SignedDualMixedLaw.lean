import LaguerrePolyaEvolutions.SignedDualMixedCanonicalDriver
import LaguerrePolyaEvolutions.SignedDualMixedDoobClock
import LaguerrePolyaEvolutions.SignedDualMixedLogGlobalization
import LaguerrePolyaEvolutions.SignedDualMixedPhysicalLaw
import LaguerrePolyaEvolutions.SignedDualMixedSpectralLimit
import LaguerrePolyaEvolutions.SignedDualMixedTimeSDE

/-! Assembly of Lemma 3.2 on a mixed-sign chamber. The reference logarithmic
clock has variance one; physical time doubles this clock. -/

noncomputable section

open Filter Set MeasureTheory ProbabilityTheory GLNSpde GLNSpde.Draft InterlacingDiffusions
open scoped BigOperators Topology NNReal ENNReal

namespace LaguerrePolyaEvolutions

private theorem canonicalLogRowSpectralTest_eq_reference {n : ℕ} (θ : ℝ) (x ξ : Fin n → ℝ)
    (v : (Fin n → ℝ) → ℝ) (g : ℝ → ℝ) (t : Time) (ω : ConstructedLogBrownianSpace n) :
    canonicalLogRowSpectralTest (logWeightDoobDrift θ v) ξ g t
        (constructedIndependentLogBrownianPath θ x ω) =
      referenceLogSpectralTest θ x ξ v g t ω := by
  unfold canonicalLogRowSpectralTest referenceLogSpectralTest glLogProjectionVariance
  congr 2

private theorem isOpen_chart_signedChamber {n : ℕ} (ℓ : Fin (n + 1)) (x : Fin n → ℝ) :
    IsOpen ((signedExpRow x) ⁻¹' signedDualChamber ℓ) :=
  (isOpen_signedDualChamber ℓ).preimage
    (continuous_pi fun i => continuous_const.mul (Real.continuous_exp.comp (continuous_apply i)))

private theorem measurableSet_logPaths_in_signedChamber {n : ℕ} (ℓ : Fin (n + 1))
    (x : Fin n → ℝ) :
    MeasurableSet {p : LogRowPath n | ∀ t, signedExpRow x (p t) ∈ signedDualChamber ℓ} := by
  let U := (signedExpRow x) ⁻¹' signedDualChamber ℓ
  have hU : IsOpen U := isOpen_chart_signedChamber ℓ x
  have he : {p : LogRowPath n | ∀ t, signedExpRow x (p t) ∈ signedDualChamber ℓ} =
      ⋂ k : ℕ, {p : LogRowPath n | MapsTo p (Icc 0 (k : Time)) U} := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · exact fun hp _ t _ => hp t
    · intro hp t
      obtain ⟨k, hk⟩ := exists_nat_ge t
      exact hp k ⟨bot_le, hk⟩
  rw [he]
  exact MeasurableSet.iInter fun _ => (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc hU).measurableSet

private theorem signedDualLawSpec_of_logSpectralIdentities {n : ℕ} (a : ℝ)
    (ℓ : Fin (n + 1)) (x : Fin n → ℝ) (μ : Measure (LogRowPath n)) [IsProbabilityMeasure μ]
    (hstart : ∀ᵐ p ∂μ, p 0 = 0)
    (hchamber : ∀ᵐ p ∂μ, ∀ t, signedExpRow x (p t) ∈ signedDualChamber ℓ)
    (hSpec : CanonicalLogRowSpectralIdentities μ (logWeightDoobDrift (-2 * a) (signedLogVandermonde x))) :
    SignedDualLawSpec a ℓ x (μ.toProbabilityMeasure.map (signedDualDoubledPhysicalPath x)) := by
  let v := signedLogVandermonde x
  let b := logWeightDoobDrift (-2 * a) v
  let S : Set (LogRowPath n) := {p | ∀ t, signedExpRow x (p t) ∈ signedDualChamber ℓ}
  have hS : MeasurableSet S := measurableSet_logPaths_in_signedChamber ℓ x
  have hc (p : LogRowPath n) (hp : p ∈ S) : Continuous (fun t => b (p t)) :=
    Continuous.logWeightDoobDrift (-2 * a) (contDiff_signedLogVandermonde x) p.continuous
      fun t => vandermonde_pos (hp t).1
  have hb : Measurable b := measurable_logWeightDoobDrift (-2 * a) (contDiff_signedLogVandermonde x)
  let P := canonicalLogRowTraceMeasure μ S
  let : IsProbabilityMeasure P := canonicalLogRowTraceMeasure_probability μ hS hchamber
  let F := canonicalLogRowTraceFiltration S
  let B := canonicalLogRowDriver b hc
  have hB : isBrownianFamily P F B := canonicalLogRowDriver_brownian hS hchamber hb hc hSpec
  have hm : P.map (Subtype.val : S → LogRowPath n) = μ := canonicalLogRowTraceMeasure_map μ hS hchamber
  have hstart' : ∀ᵐ p ∂P, p.val 0 = 0 := by
    rw [← hm] at hstart
    exact ae_of_ae_map measurable_subtype_coe.aemeasurable hstart
  have hmap : P.toProbabilityMeasure.map (signedDualDoubledPhysicalPath x ∘ (Subtype.val : S → LogRowPath n)) =
      μ.toProbabilityMeasure.map (signedDualDoubledPhysicalPath x) := by
    apply ProbabilityMeasure.toMeasure_injective
    change P.map (signedDualDoubledPhysicalPath x ∘ (Subtype.val : S → LogRowPath n)) =
      μ.map (signedDualDoubledPhysicalPath x)
    rw [← Measure.map_map (measurable_signedDualDoubledPhysicalPath x) measurable_subtype_coe, hm]
  rw [← hmap]
  exact signedDualLawSpec_of_unitLogResidual a ℓ x P.toProbabilityMeasure F Subtype.val B
    measurable_subtype_coe (fun t => (canonicalLogRowTraceEval_adapted S t).measurable)
    hstart' (ae_of_all _ fun p => p.property) hB
    (fun i t => ae_of_all _ fun p => canonicalLogRowDriver_equation b hc i p t)

private theorem measurableSet_logWindow_initial_signedChamber {n : ℕ} (ℓ : Fin (n + 1))
    (x : Fin n → ℝ) (T : Time) :
    MeasurableSet {p : LogRowPath n | ∀ t ≤ T,
      signedExpRow x (p t) ∈ signedDualChamber ℓ ∧ (t = 0 → p t = 0)} := by
  let U := (signedExpRow x) ⁻¹' signedDualChamber ℓ
  have he : {p : LogRowPath n | ∀ t ≤ T,
      signedExpRow x (p t) ∈ signedDualChamber ℓ ∧ (t = 0 → p t = 0)} =
      {p : LogRowPath n | MapsTo p (Icc 0 T) U} ∩ {p : LogRowPath n | p 0 = 0} := by
    ext p
    constructor
    · intro hp
      exact ⟨fun t ht => (hp t ht.2).1, (hp 0 bot_le).2 rfl⟩
    · rintro ⟨hc, h0⟩ t ht
      exact ⟨hc ⟨bot_le, ht⟩, fun h => h.symm ▸ h0⟩
  rw [he]
  exact ((ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc
    (isOpen_chart_signedChamber ℓ x)).measurableSet).inter
    (measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const)

/-- Transfer a real-horizon reference spectral identity to an actual global
log path law that has the corresponding natural-past integrals. -/
theorem canonicalLogRowSpectralIdentities_of_reference {n : ℕ} (θ : ℝ) (x : Fin n → ℝ)
    (v : (Fin n → ℝ) → ℝ) (μ : Measure (LogRowPath n))
    (Q : Time → Measure (ConstructedLogBrownianSpace n))
    (horizon : ∀ (t : Time) (A : Set (LogRowPath n))
      (H : LogRowPath n → ℝ), MeasurableSet[logRowPathNaturalFiltration n t] A →
        StronglyMeasurable[logRowPathNaturalFiltration n t] H →
      (∫ p in A, H p ∂μ) =
        ∫ ω in (constructedIndependentLogBrownianPath θ x) ⁻¹' A,
          H (constructedIndependentLogBrownianPath θ x ω) ∂(Q t))
    (hv : ContDiff ℝ 2 v)
    (hreference : ∀ (ξ : Fin n → ℝ) (g : ℝ → ℝ), (g = Real.cos ∨ g = Real.sin) →
      ∀ s t : Time, s ≤ t → ∀ A : Set (ConstructedLogBrownianSpace n),
        MeasurableSet[constructedLogBrownianFiltration n s] A →
          (∫ ω in A, referenceLogSpectralTest θ x ξ v g s ω ∂(Q t)) =
            ∫ ω in A, referenceLogSpectralTest θ x ξ v g t ω ∂(Q t)) :
    CanonicalLogRowSpectralIdentities μ (logWeightDoobDrift θ v) := by
  intro ξ g hg s t hst A hA
  let F := logRowPathNaturalFiltration n
  have hA' : MeasurableSet[F t] A := F.mono hst _ hA
  have hgm : Measurable g := hg.elim (fun h => h ▸ Real.continuous_cos.measurable)
    (fun h => h ▸ Real.continuous_sin.measurable)
  have hmeas {r : Time} (hr : r ≤ t) :
      StronglyMeasurable[F t] (canonicalLogRowSpectralTest (logWeightDoobDrift θ v) ξ g r) :=
    (canonicalLogRowSpectralTest_adapted (measurable_logWeightDoobDrift θ hv) ξ hgm r)
      |>.stronglyMeasurable.mono (F.mono hr)
  rw [horizon t A _ hA' (hmeas hst), horizon t A _ hA' (hmeas le_rfl)]
  simp only [canonicalLogRowSpectralTest_eq_reference]
  exact hreference ξ g hg s t hst _ (measurable_constructedLogPath_natural θ x s hA)

/-- The actual mixed-sign Doob law on the unit logarithmic clock, with its
finite-window laws and canonical Brownian spectral identities. -/
theorem exists_signedDualLogDoobLaw {n : ℕ} (a : ℝ) (ℓ : Fin (n + 1)) (x : Fin n → ℝ)
    (hx : x ∈ signedDualChamber ℓ) :
    ∃ μ : Measure (LogRowPath n), IsProbabilityMeasure μ ∧
      (∀ᵐ p ∂μ, p 0 = 0) ∧
      (∀ᵐ p ∂μ, ∀ t, signedExpRow x (p t) ∈ signedDualChamber ℓ) ∧
      (∀ T : Time, μ.map (clipContinuousPath T) =
        (signedUnitDoobMeasure a ⟨x, hx.1⟩ T).map
          (clipContinuousPath T ∘ constructedIndependentLogBrownianPath (-2 * a) 0)) ∧
      CanonicalLogRowSpectralIdentities μ (logWeightDoobDrift (-2 * a) (signedLogVandermonde x)) := by
  let θ := -2 * a
  let v := signedLogVandermonde x
  let X := constructedIndependentLogBrownian θ (0 : Fin n → ℝ)
  let Q := signedUnitDoobMeasure a ⟨x, hx.1⟩
  let Φ (t : Time) (z : Fin n → ℝ) := signedExpRow x z ∈ signedDualChamber ℓ ∧ (t = 0 → z = 0)
  let (T : Time) : IsProbabilityMeasure (Q T) := signedUnitDoobMeasure_probability _ _ _
  have hwindow (T : Time) : ∀ᵐ ω ∂Q T, ∀ t ≤ T, Φ t (X t ω) := by
    filter_upwards [signedUnitDoobMeasure_chamber a ℓ x hx T] with ω hω t ht
    exact ⟨hω t ht, fun h => h.symm ▸ constructedIndependentLogBrownian_zero θ 0 ω⟩
  obtain ⟨μ, hμ, hclip, hpaths⟩ := exists_constructedGlobalLogPathLaw_of_consistent θ 0 Q
    (fun {s T} hst {A} hA => signedUnitDoobMeasure_consistent a ⟨x, hx.1⟩
      (s := s) (T := T) hst (A := A) hA) Φ
    (measurableSet_logWindow_initial_signedChamber ℓ x) hwindow
  refine ⟨μ, hμ, hpaths.mono (fun _ hp => (hp 0).2 rfl),
    hpaths.mono (fun _ hp t => (hp t).1), hclip, ?_⟩
  apply canonicalLogRowSpectralIdentities_of_reference θ 0 v μ Q
    (fun T _ _ hA hH => constructedGlobalLogPathLaw_setIntegral_of_clipped θ 0 T (hclip T) hA hH)
    (contDiff_signedLogVandermonde x)
  intro ξ g htrig s T hsT A hA
  have hv0 : 0 < v 0 := by
    have hrow : signedExpRow x 0 = x := by
      ext i
      simp [signedExpRow]
    simpa only [v, signedLogVandermonde, hrow] using (vandermonde_pos hx.1)
  have htest (g dg : ℝ → ℝ) (hgc : ContDiff ℝ 2 g)
      (hg : ∀ q, HasDerivAt g (dg q) q) (hdg : ∀ q, HasDerivAt dg (-g q) q)
      (hgb : ∀ q, ‖g q‖ ≤ 1) (hdgb : ∀ q, ‖dg q‖ ≤ 1) :=
    referenceLogSpectralTest_setIntegral_eq θ 0 ξ v (contDiff_signedLogVandermonde x)
      (glLogBaseGenerator_signedLogVandermonde θ x) hv0 g dg hgc hg hdg hgb hdgb hsT
      (signedUnitKilledWeight_martingale a x) (signedUnitKilledWeight_continuous a x)
      (Q T) rfl (ae_of_all _ (signedUnitKilledWeight_nonneg a x hx.1 T))
      (fun ω t => signedUnitKilledWeight_eq_of_positive_prefix a x t ω)
      (signedUnitDoobMeasure_ae_positive_vandermonde a ℓ x hx T) hA
  rcases htrig with rfl | rfl
  · exact htest Real.cos (fun q => -Real.sin q) Real.contDiff_cos Real.hasDerivAt_cos
      (fun q => (Real.hasDerivAt_sin q).neg)
      (fun q => by simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one q)
      (fun q => by simpa only [norm_neg, Real.norm_eq_abs] using Real.abs_sin_le_one q)
  · exact htest Real.sin Real.cos Real.contDiff_sin Real.hasDerivAt_sin Real.hasDerivAt_cos
      (fun q => by simpa only [Real.norm_eq_abs] using Real.abs_sin_le_one q)
      (fun q => by simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one q)

/-- The global law built from the actual killed Vandermonde density solves
the weak SDE (38), with the prescribed start and simultaneous chamber support. -/
theorem signedBaseGlobalDoobLaw_specifies_dual {n : ℕ} (a : ℝ) (ℓ : Fin (n + 1))
    (x : Fin n → ℝ) (hx : x ∈ signedDualChamber ℓ) :
    SignedDualLawSpec a ℓ x (signedBaseGlobalDoobLaw a ℓ x hx).toProbabilityMeasure := by
  obtain ⟨μ, hμ, h0, hchamber, hclip, hSpec⟩ := exists_signedDualLogDoobLaw a ℓ x hx
  have hν : μ.toProbabilityMeasure.map (signedDualDoubledPhysicalPath x) =
      (signedBaseGlobalDoobLaw a ℓ x hx).toProbabilityMeasure := by
    apply ProbabilityMeasure.toMeasure_injective
    change μ.map (signedDualDoubledPhysicalPath x) = signedBaseGlobalDoobLaw a ℓ x hx
    exact signedDualDoubledPhysicalPath_map_eq_globalDoobLaw a ℓ x hx μ (fun T => hclip T)
  rw [← hν]
  exact signedDualLawSpec_of_logSpectralIdentities a ℓ x μ h0 hchamber hSpec

/-- The genuine mixed-sign input of Lemma 3.2, with an actual Brownian
family and strict signed chamber support at every time. -/
theorem signedDualMixedExternalInput_proved : signedDualMixedExternalInput := by
  intro n _ ℓ _ _ a x hx
  exact ⟨_, signedBaseGlobalDoobLaw_specifies_dual a ℓ x hx⟩

end LaguerrePolyaEvolutions
