module

public import InterlacingDiffusions.Analysis.ScalarDiffusionItoTransportBounded
public import InterlacingDiffusions.Analysis.ScalarDiffusionLipschitz

/-! Bounded-continuation refinement of actual scalar compact-interior stopped diffusion from the exact interior
assumption (R): a is positive C¹ and b is continuous. The proof constructs
scale, its C² inverse extension, a bounded Lipschitz extension of the scale
noise, the actual Brownian SDE in scale, and its genuine Itô transport back.
There is no extra YW or Lipschitz hypothesis on the original drift. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- A genuine scalar diffusion with coefficients `sqrt(2a), b` up to the
literal bounded first exit of `(l,u)`, constructed under (R) alone on an
auxiliary larger interior compact interval `[A,C]`. Auxiliary integrands are
retained after exit; no scalar density, boundary classification, semigroup,
weak uniqueness, or Siegmund duality is asserted by this existence theorem. -/
theorem exists_scalar_stopped_diffusion_bounded_of_regular {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (A l x u C : ℝ) (hAl : A < l) (hlx : l < x) (hxu : x < u) (huC : u < C)
    (hI : Icc A C ⊆ I) (T : ℝ≥0) (hT : 0 < T) :
    ∃ S : ScalarStoppedPrefixSDE P B hB ℱ hBa hind
      (fun z => Real.sqrt (2 * a z)) b l u x T,
      ∃ D : ℝ≥0, ∀ᵐ ω ∂P, ∀ t, ‖S.noise t ω‖ ≤ (D : ℝ) := by
  have hAC := hAl.trans (hlx.trans (hxu.trans huC))
  have hA : A ∈ I := hI ⟨le_rfl, hAC.le⟩
  have hC : C ∈ I := hI ⟨hAC.le, le_rfl⟩
  have hl : l ∈ I := hI ⟨hAl.le, (hlx.trans (hxu.trans huC)).le⟩
  have hx : x ∈ I := hI ⟨(hAl.trans hlx).le, (hxu.trans huC).le⟩
  have hu : u ∈ I := hI ⟨(hAl.trans (hlx.trans hxu)).le, huC.le⟩
  let s := scalarScalePrimitive a b x 1
  let inv := scalarScaleInverse a b I x 1
  let σs := fun z => scalarScaleDensity a b x 1 (inv z) * Real.sqrt (2 * a (inv z))
  have hm := R.scalePrimitive_strictMonoOn hx (by norm_num : (0 : ℝ) < 1)
  have horder : s A ≤ s C := (hm hA hC hAC).le
  have himage : Icc (s A) (s C) ⊆ s '' I := by
    rw [← R.scalePrimitive_image_segment hx (by norm_num : (0 : ℝ) < 1) hAC.le hI]
    exact image_mono hI
  obtain ⟨Lσ, hσL⟩ := R.scaleNoise_lipschitzOn_segment hx (by norm_num : (0 : ℝ) < 1) himage
  let σe := Analysis.retractCoefficient σs (s A) (s C) horder
  obtain ⟨Cσ, heL, heEq, heB⟩ :=
    Analysis.bounded_lipschitz_drift_extension_Icc σs (s A) (s C) horder Lσ hσL
  obtain ⟨S⟩ := exists_scalar_compact_stopped_sde_lipschitz hB ℱ hBa hind hnull
    (fun _ => 0) σe (s A) (s l) (s x) (s u) (s C)
    (hm hA hl hAl) (hm hl hx hlx) (hm hx hu hxu) (hm hu hC huC)
    0 Lσ (by simp) heL.lipschitzOnWith T hT
  obtain ⟨g, hgc, _hgs, ⟨C₁, C₂, h₁, h₂⟩, hge⟩ :=
    R.exists_scaleInverse_C2_extension hx (by norm_num : (0 : ℝ) < 1) hAC.le hI
  have hzinner : ∀ ω t, t ≤ scalarInteriorExit S.path (s l) (s u) T ω →
      S.path t ω ∈ Icc (s l) (s u) := by
    intro ω t ht
    apply scalarInteriorExit_bounds S.path (s l) (s u) T ω (S.continuous_path ω) hT
      (by rw [S.initial]; exact hm hl hx hlx) (by rw [S.initial]; exact hm hx hu hxu) ht
  have hzouter : ∀ ω t, t ≤ scalarInteriorExit S.path (s l) (s u) T ω →
      S.path t ω ∈ Icc (s A) (s C) := fun ω t ht =>
    Icc_subset_Icc (hm hA hl hAl).le (hm hu hC huC).le (hzinner ω t ht)
  have hclock : ∀ ω, scalarInteriorExit S.path (s l) (s u) T ω =
      scalarInteriorExit (fun t ω => g (S.path t ω)) l u T ω := by
    apply R.inverseScale_exit_eq S.path S.continuous_path hx (by norm_num) hl hu g hgc.continuous T
    intro ω t ht
    exact ⟨himage (hzouter ω t ht), (hge _ (hzouter ω t ht)).self_of_nhds⟩
  have hinit : g (s x) = x := by
    rw [(hge (s x) ⟨(hm hA hx (hAl.trans hlx)).le, (hm hx hC (hxu.trans huC)).le⟩).self_of_nhds]
    exact R.scaleInverse_scale hx (by norm_num) hx
  apply scalar_stopped_C2_transport_bounded hB ℱ hBa hind S heL.continuous Cσ heB
    g hgc C₁ C₂ h₁ h₂ (fun z => Real.sqrt (2*a z)) b l u x hinit hclock
  · intro ω t ht
    have hz := hzouter ω t ht
    have hzim := himage hz
    have hix := ScalarDiffusionRegularOn.scaleInverse_mem hzim
    have he := hge _ hz
    rw [he.deriv_eq, (show σe (S.path t ω) = σs (S.path t ω) from heEq _ hz), he.self_of_nhds]
    have h := R.inverseScale_noise hx (by norm_num : (0 : ℝ) < 1) hix
    rw [ScalarDiffusionRegularOn.scale_scaleInverse hzim] at h
    exact h
  · intro ω t ht
    have hz := hzouter ω t ht
    have hzim := himage hz
    have hix := ScalarDiffusionRegularOn.scaleInverse_mem hzim
    have he := hge _ hz
    have htwo (f : ℝ → ℝ) : iteratedDeriv 2 f = deriv (deriv f) := by
      rw [show (2 : ℕ) = 1+1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    rw [htwo, he.deriv.deriv_eq, (show σe (S.path t ω) = σs (S.path t ω) from heEq _ hz), he.self_of_nhds]
    change (1 / 2 : ℝ) * (deriv (deriv (scalarScaleInverse a b I x 1)) (S.path t ω) *
      (scalarScaleDensity a b x 1 (inv (S.path t ω)) * Real.sqrt (2 * a (inv (S.path t ω))))^2) =
      b (inv (S.path t ω))
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num) (R.positive _ hix).le)]
    have h := R.inverseScale_drift hx (by norm_num : (0 : ℝ) < 1) hix
    rw [ScalarDiffusionRegularOn.scale_scaleInverse hzim] at h
    convert h using 1
    ring

/-- The actual dual scalar diffusion is constructed on the same compact
interior assumptions, since (R) itself supplies continuity of `a′-b`. -/
theorem exists_dual_scalar_stopped_diffusion_bounded_of_regular {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (A l x u C : ℝ) (hAl : A < l) (hlx : l < x) (hxu : x < u) (huC : u < C)
    (hI : Icc A C ⊆ I) (T : ℝ≥0) (hT : 0 < T) :
    ∃ S : ScalarStoppedPrefixSDE P B hB ℱ hBa hind
      (fun z => Real.sqrt (2 * a z)) (fun z => deriv a z - b z) l u x T,
      ∃ D : ℝ≥0, ∀ᵐ ω ∂P, ∀ t, ‖S.noise t ω‖ ≤ (D : ℝ) :=
  exists_scalar_stopped_diffusion_bounded_of_regular hB ℱ hBa hind hnull R.dual
    A l x u C hAl hlx hxu huC hI T hT

end InterlacingDiffusions.Stochastic
