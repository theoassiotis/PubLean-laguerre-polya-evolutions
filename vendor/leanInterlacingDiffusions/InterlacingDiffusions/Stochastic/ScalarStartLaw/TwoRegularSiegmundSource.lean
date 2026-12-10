module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularSiegmund
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryReflectedLifetime
public import InterlacingDiffusions.Stochastic.PrefixCoefficientCongruence

/-! Original reflected coefficients and regulator normalization for the
actual two-regular-endpoint Siegmund pair. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E)

local notation "c" => (l + u) / 2
local notation "s" => scalarScalePrimitive E.diffusion E.drift c 1

private theorem inverse_deriv_eq_original_scale (hlu : l < u) (x : Icc l u) {z : ℝ} (hz : z ∈ Icc l u) :
    deriv (F.reflected x).model.inverse (s z) = (scalarScaleDensity a b c 1 z)⁻¹ := by
  have hc : c ∈ (univ : Set ℝ) := mem_univ _
  have hcu : c ∈ Icc l u := ⟨by linarith, by linarith⟩
  have hk : (0 : ℝ) < 1 := by norm_num
  have hm := (E.regular.scalePrimitive_strictMonoOn hc hk).monotoneOn
  have hsz : s z ∈ Icc (s (l - 1)) (s (u + 1)) :=
    ⟨hm (mem_univ _) (mem_univ _) (by linarith [hz.1]),
      hm (mem_univ _) (mem_univ _) (by linarith [hz.2])⟩
  rw [((F.reflected x).model.inverse_eq _ hsz).deriv_eq,
    (E.regular.hasDerivAt_scaleInverse hc hk ⟨z, mem_univ z, rfl⟩).deriv,
    E.regular.scaleInverse_scale hc hk (mem_univ z), E.scaleDensity_eq hcu hz]

/-- The same state appearing on the reflected side of the CDF identity
solves the original SDER through every deterministic horizon. Its pushes
are the common inverse-scale normalized pushes at both physical walls. -/
theorem exists_sourceReflectedPrefix (hlu : l < u)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (x : Icc l u) (T : ℝ≥0) :
    ∃ S : ReflectedPrefixEquation P B hB ℱ hBa hind (fun z => Real.sqrt (2 * a z)) b
      (scalarConstantWall l) (scalarConstantWall u) (fun _ => T),
      S.path = (F.reflected x).path ∧
      (∀ᵐ ω ∂P, ∀ t ≤ T,
        S.lowerPush ω t = (scalarScaleDensity a b c 1 l)⁻¹ * (F.reflected x).reflected.lowerPush t ω ∧
        S.upperPush ω t = (scalarScaleDensity a b c 1 u)⁻¹ * (F.reflected x).reflected.upperPush t ω) ∧
      StronglyAdapted ℱ (fun t ω => S.lowerPush ω t) ∧
      StronglyAdapted ℱ (fun t ω => S.upperPush ω t) ∧
      (∀ ω, S.lowerPush ω 0 = 0 ∧ S.upperPush ω 0 = 0) := by
  have hAl : l - 1 < l := by linarith
  have huC : u < u + 1 := by linarith
  obtain ⟨S, hPath, hPush, hLower, hUpper, hZero⟩ :=
    (F.reflected x).exists_source_reflectedPrefixEquation_with_regulator_agreement E.regular
      (mem_univ _) hAl hlu huC (subset_univ _) hnull T
  have hMem : ∀ᵐ ω ∂P, ∀ t ≤ T, S.path t ω ∈ Icc l u := by
    filter_upwards [S.lower_bound, S.upper_bound] with ω h₁ h₂ t ht
    exact ⟨h₁ t ht, h₂ t ht⟩
  let Q := S.congrCoefficients (fun z => Real.sqrt (2 * a z)) b
    (hMem.mono fun _ h t ht => by rw [E.diffusion_eq (h t ht)])
    (hMem.mono fun _ h t ht => E.drift_eq (h t ht))
  refine ⟨Q, hPath, ?_, hLower, hUpper, hZero⟩
  have hL := F.inverse_deriv_eq_original_scale hlu x ⟨le_rfl, hlu.le⟩
  have hU := F.inverse_deriv_eq_original_scale hlu x ⟨hlu.le, le_rfl⟩
  filter_upwards [hPush] with ω hω t ht
  refine ⟨(hω t ht).1.trans ?_, (hω t ht).2.trans ?_⟩
  · rw [hL]
  · rw [hU]

/-- The actual reflected CDF path is a global original-coordinate solution:
the two separated physical walls never cause a lifetime stop, and the
physical pushes have the original scale normalization on all horizons. -/
theorem exists_sourceReflectedSolution (hlu : l < u)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (x : Icc l u) :
    ∃ Q : ReflectedYWLifetimeSolution P B hB ℱ hBa hind (fun z => Real.sqrt (2 * a z)) b
      (compactWallNormBound l u) (fun _ => x.val) (scalarConstantWall l) (scalarConstantWall u),
      Q.path = (F.reflected x).path ∧ StronglyAdapted ℱ Q.lowerPush ∧ StronglyAdapted ℱ Q.upperPush ∧
      (∀ᵐ ω ∂P, ∀ t,
        Q.lowerPush t ω = (scalarScaleDensity a b c 1 l)⁻¹ * (F.reflected x).reflected.lowerPush t ω ∧
        Q.upperPush t ω = (scalarScaleDensity a b c 1 u)⁻¹ * (F.reflected x).reflected.upperPush t ω) := by
  have hAl : l - 1 < l := by linarith
  have huC : u < u + 1 := by linarith
  obtain ⟨S, hPath, hLower, hUpper, hPush⟩ :=
    (F.reflected x).exists_source_reflectedYWLifetimeSolution E.regular
      (mem_univ _) hAl hlu huC (subset_univ _) x.property hnull
  have hMem (n : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ ywLifetimeClock
      (scalarConstantWall l) (scalarConstantWall u) (compactWallNormBound l u) n ω,
      (S.prefix_data n).path t ω ∈ Icc l u := by
    filter_upwards [(S.prefix_data n).lower_bound, (S.prefix_data n).upper_bound] with ω h₁ h₂ t ht
    exact ⟨h₁ t ht, h₂ t ht⟩
  let Q := S.congrCoefficients (fun z => Real.sqrt (2 * a z)) b
    (fun n => (hMem n).mono fun _ h t ht => by rw [E.diffusion_eq (h t ht)])
    (fun n => (hMem n).mono fun _ h t ht => E.drift_eq (h t ht))
  refine ⟨Q, hPath, hLower, hUpper, ?_⟩
  have hL := F.inverse_deriv_eq_original_scale hlu x ⟨le_rfl, hlu.le⟩
  have hU := F.inverse_deriv_eq_original_scale hlu x ⟨hlu.le, le_rfl⟩
  filter_upwards [hPush] with ω hω t
  refine ⟨(hω t).1.trans ?_, (hω t).2.trans ?_⟩
  · rw [hL]
  · rw [hU]

/-- In the actual reflected CDF path, Lebesgue time spent at either
regular physical wall is zero on almost every sample. -/
theorem reflected_wall_occupation_zero (hlu : l < u) (x : Icc l u) :
    ∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      (F.reflected x).path t.toNNReal ω ≠ l ∧ (F.reflected x).path t.toNNReal ω ≠ u := by
  let G := F.reflected x
  have hAl : l - 1 < l := by linarith
  have huC : u < u + 1 := by linarith
  have hC := (G.path_regular E.regular (mem_univ _) hAl hlu huC (subset_univ _)).mono fun _ h => h.1
  obtain ⟨Y, _, hYm, hYX⟩ := LinearTraceOccupation.exists_joint_measurable_continuous_modification
    G.path (fun t => (G.path_adapted t).mono (ℱ.le t)) hC
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let p (t : ℝ) (ω : Ω) := Y t.toNNReal ω ≠ l ∧ Y t.toNNReal ω ≠ u
  have hm : Measurable (fun q : ℝ × Ω => Y q.1.toNNReal q.2) :=
    hYm.measurable.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  have hp : MeasurableSet {q : ℝ × Ω | p q.1 q.2} :=
    (hm (measurableSet_singleton l).compl).inter (hm (measurableSet_singleton u).compl)
  have hT : ∀ᵐ t ∂ν, ∀ᵐ ω ∂P, p t ω := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
    have hNull (z : ℝ) : ∀ᵐ ω ∂P, G.path t.toNNReal ω ≠ z := by
      have hz := G.fixedTime_singleton_zero E.regular (mem_univ _) hAl hlu huC (subset_univ _) ht' z
      rw [Measure.map_apply ((G.path_adapted _).mono (ℱ.le _)).measurable (measurableSet_singleton _)] at hz
      change P {ω | G.path t.toNNReal ω = z} = 0 at hz
      exact ae_iff.mpr (by simpa only [not_ne_iff] using hz)
    filter_upwards [hYX, hNull l, hNull u] with ω he hl hu
    change Y t.toNNReal ω ≠ l ∧ Y t.toNNReal ω ≠ u
    rw [he]
    exact ⟨hl, hu⟩
  filter_upwards [hYX, (Measure.ae_ae_comm hp).mp hT] with ω he hω
  filter_upwards [hω] with t ht
  change Y t.toNNReal ω ≠ l ∧ Y t.toNNReal ω ≠ u at ht
  rwa [he] at ht

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
