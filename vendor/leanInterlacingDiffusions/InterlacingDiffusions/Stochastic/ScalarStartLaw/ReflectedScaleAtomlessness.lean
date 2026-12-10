module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryReflectedScale
public import InterlacingDiffusions.Stochastic.ReflectedScalarLamperti
public import InterlacingDiffusions.Analysis.ScalarLamperti
public import InterlacingDiffusions.Analysis.ScalarDiffusionC2Extension

/-! Fixed-time atomlessness of the genuine compact reflected scale family,
in both scale and physical coordinates. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic.ScalarCompactReflectedScaleFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {A l x u C c : ℝ}
  (F : ScalarCompactReflectedScaleFamily P B hB ℱ hBa hind a b I A l x u C c)

local notation "s" => scalarScalePrimitive a b c 1

private theorem exists_unitNoise_coordinate (R : ScalarDiffusionRegularOn a b I)
    (hc : c ∈ I) (hAl : A < l) (hlu : l < u) (huC : u < C) (hseg : Icc A C ⊆ I) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧
      ∀ z ∈ Icc (s l) (s u), 0 < F.model.noise z ∧ deriv f z * F.model.noise z = 1 := by
  have hsmall : Icc l u ⊆ Icc A C := Icc_subset_Icc hAl.le huC.le
  have hI := hsmall.trans hseg
  have hk : (0 : ℝ) < 1 := by norm_num
  have hm := R.scalePrimitive_strictMonoOn hc hk
  obtain ⟨g, hg, _, _, hge⟩ := exists_scalar_C2_segment_extension
    R.isOpen (R.lampertiPrimitive_contDiffOn hc) hlu.le hI
  refine ⟨fun z => g (F.model.inverse z), hg.comp F.model.smooth, ?_⟩
  intro z hz
  rw [← R.scalePrimitive_image_segment hc hk hlu.le hI] at hz
  obtain ⟨q, hq, rfl⟩ := hz
  have hqI := hI hq
  have hq' := hsmall hq
  have hAC := hq'.1.trans hq'.2
  have hz : s q ∈ Icc (s A) (s C) := ⟨
    hm.monotoneOn (hseg ⟨le_rfl, hAC⟩) hqI hq'.1,
    hm.monotoneOn hqI (hseg ⟨hAC, le_rfl⟩) hq'.2⟩
  have hN : F.model.noise (s q) =
      scalarScaleDensity a b c 1 q * Real.sqrt (2 * a q) := by
    simpa only [R.scaleInverse_scale hc hk hqI] using F.model.noise_eq _ hz
  refine ⟨hN ▸ mul_pos (scalarScaleDensity_pos a b c hk q)
    (Real.sqrt_pos_of_pos (mul_pos (by norm_num) (R.positive q hqI))), ?_⟩
  have hInvN : deriv F.model.inverse (s q) * F.model.noise (s q) = Real.sqrt (2 * a q) := by
    rw [(F.model.inverse_eq _ hz).deriv_eq, hN]
    exact R.inverseScale_noise hc hk hqI
  have hD : deriv (fun z => g (F.model.inverse z)) (s q) =
      deriv g (F.model.inverse (s q)) * deriv F.model.inverse (s q) :=
    (((hg.differentiable (by norm_num) (F.model.inverse (s q))).hasDerivAt).comp (s q)
      (F.model.smooth.differentiable (by norm_num) (s q)).hasDerivAt).deriv
  rw [hD, F.model.inverse_scale_on_compact R hc hseg hq', mul_assoc, hInvN, (hge q hq).deriv_eq]
  exact R.lampertiPrimitive_normalizes_noise hc hqI

/-- The actual reflected scale path has no atom at any real point at
any strictly positive deterministic time. -/
theorem fixedTime_scale_singleton_zero (R : ScalarDiffusionRegularOn a b I)
    (hc : c ∈ I) (hAl : A < l) (hlu : l < u) (huC : u < C) (hseg : Icc A C ⊆ I)
    {t : ℝ≥0} (ht : 0 < t) (y : ℝ) :
    (P.map (F.reflected.path t)) {y} = 0 := by
  have hI := (Icc_subset_Icc hAl.le huC.le).trans hseg
  have hs : s l < s u := R.scalePrimitive_strictMonoOn hc (by norm_num)
    (hI ⟨le_rfl, hlu.le⟩) (hI ⟨hlu.le, le_rfl⟩) hlu
  obtain ⟨n, hn⟩ := scalarConstantWall_clock_covers hs
    (compactWallNormBound (s l) (s u)) t (Ω := Ω)
  let S : ReflectedPrefixEquation P B hB ℱ hBa hind F.model.noise (fun _ => 0)
      (compactScalarOneWall true (s l) (s u)) (compactScalarOneWall false (s l) (s u))
      (ywLifetimeClock (scalarConstantWall (s l)) (scalarConstantWall (s u))
        (compactWallNormBound (s l) (s u)) n) := F.reflected.prefix_data n
  obtain ⟨f, hf, hN⟩ := F.exists_unitNoise_coordinate R hc hAl hlu huC hseg
  have h := S.fixedTime_null_of_C2_unitNoise f hf continuousOn_const F.model.lip.continuous.continuousOn
    (fun z hz => (hN z hz).1) (fun z hz => (hN z hz).2) hs ht y
  rw [Measure.map_apply ((F.reflected.adapted t).mono (ℱ.le t)).measurable
    (measurableSet_singleton _)]
  apply measure_mono_null_ae _ h
  filter_upwards [F.reflected.path_agreement n] with ω hω hEq
  refine ⟨hn ω, ?_⟩
  change (F.reflected.prefix_data n).path t ω = y
  exact (hω t (hn ω)).trans hEq

/-- The physical-coordinate path of the actual compact reflected diffusion
has no atom at any point, including the two reflecting walls. -/
theorem fixedTime_singleton_zero (R : ScalarDiffusionRegularOn a b I)
    (hc : c ∈ I) (hAl : A < l) (hlu : l < u) (huC : u < C) (hseg : Icc A C ⊆ I)
    {t : ℝ≥0} (ht : 0 < t) (y : ℝ) :
    (P.map (F.path t)) {y} = 0 := by
  have hsmall : Icc l u ⊆ Icc A C := Icc_subset_Icc hAl.le huC.le
  have hI := hsmall.trans hseg
  have hk : (0 : ℝ) < 1 := by norm_num
  have hs : s l < s u := R.scalePrimitive_strictMonoOn hc hk
    (hI ⟨le_rfl, hlu.le⟩) (hI ⟨hlu.le, le_rfl⟩) hlu
  have h := F.fixedTime_scale_singleton_zero R hc hAl hlu huC hseg ht (s y)
  rw [Measure.map_apply ((F.reflected.adapted t).mono (ℱ.le t)).measurable
    (measurableSet_singleton _)] at h
  rw [Measure.map_apply ((F.path_adapted t).mono (ℱ.le t)).measurable
    (measurableSet_singleton _)]
  apply measure_mono_null_ae _ h
  filter_upwards [F.scale_path_regular hs] with ω hω hEq
  have hy : F.reflected.path t ω ∈ s '' Icc l u := by
    rw [R.scalePrimitive_image_segment hc hk hlu.le hI]
    exact hω.2 t
  obtain ⟨q, hq, hqeq⟩ := hy
  change F.model.inverse (F.reflected.path t ω) = y at hEq
  rw [← hqeq, F.model.inverse_scale_on_compact R hc hseg (hsmall hq)] at hEq
  change F.reflected.path t ω = s y
  exact hqeq.symm.trans (congrArg s hEq)

end InterlacingDiffusions.Stochastic.ScalarCompactReflectedScaleFamily
