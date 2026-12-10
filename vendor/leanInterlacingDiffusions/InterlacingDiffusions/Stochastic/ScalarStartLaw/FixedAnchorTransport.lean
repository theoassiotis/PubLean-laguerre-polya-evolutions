module

public import InterlacingDiffusions.Stochastic.ScalarWeakLaw.RegularScaleModel

/-! Actual compact source-coordinate transport with one deterministic scale
anchor for all scalar starts. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions InterlacingDiffusions.Stochastic

namespace InterlacingDiffusions.Stochastic.ScalarWeakLaw

/-- Transport a global scale-coordinate solution to the actual source prefix.
The shared scale model has anchor `c` and the physical starting point is `x`. -/
theorem RegularScaleModel.toStoppedAtAnchor {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (A l x u C c : ℝ) (hc : c ∈ I) (hAl : A<l) (hlx : l<x) (hxu : x<u) (huC : u<C)
    (hI : Icc A C ⊆ I) (T : ℝ≥0) (hT : 0<T)
    (M : RegularScaleModel a b I A C c)
    (Z : GlobalScalarSolution P B hB ℱ hBa hind M.noise M.lip.continuous
      (scalarScalePrimitive a b c 1 x)) :
    ∃ S : ScalarStoppedPrefixSDE P B hB ℱ hBa hind
        (fun z => Real.sqrt (2*a z)) b l u x T,
      S.path = (fun t ω => M.inverse (Z.path t ω)) ∧
      (∀ ω, scalarInteriorExit Z.path (scalarScalePrimitive a b c 1 l)
        (scalarScalePrimitive a b c 1 u) T ω = scalarInteriorExit S.path l u T ω) ∧
      ∃ D : ℝ≥0, ∀ᵐ ω ∂P, ∀ t, ‖S.noise t ω‖ ≤ (D : ℝ) := by
  have hAC := hAl.trans (hlx.trans (hxu.trans huC))
  have hA : A ∈ I := hI ⟨le_rfl,hAC.le⟩
  have hC : C ∈ I := hI ⟨hAC.le,le_rfl⟩
  have hl : l ∈ I := hI ⟨hAl.le,(hlx.trans (hxu.trans huC)).le⟩
  have hx : x ∈ I := hI ⟨(hAl.trans hlx).le,(hxu.trans huC).le⟩
  have hu : u ∈ I := hI ⟨(hAl.trans (hlx.trans hxu)).le,huC.le⟩
  let s := scalarScalePrimitive a b c 1
  have hm := R.scalePrimitive_strictMonoOn hc (by norm_num : (0 : ℝ)<1)
  have himage : Icc (s A) (s C) ⊆ s '' I := by
    rw [← R.scalePrimitive_image_segment hc (by norm_num : (0 : ℝ)<1) hAC.le hI]
    exact image_mono hI
  obtain ⟨S, hSZ⟩ := Z.toCompact M.D M.bound (s l) (s u) T
  have hzinner : ∀ ω t, t ≤ scalarInteriorExit S.path (s l) (s u) T ω →
      S.path t ω ∈ Icc (s l) (s u) := by
    intro ω t ht
    apply scalarInteriorExit_bounds S.path (s l) (s u) T ω (S.continuous_path ω) hT
      (by rw [S.initial]; exact hm hl hx hlx) (by rw [S.initial]; exact hm hx hu hxu) ht
  have hzouter : ∀ ω t, t ≤ scalarInteriorExit S.path (s l) (s u) T ω →
      S.path t ω ∈ Icc (s A) (s C) := fun ω t ht =>
    Icc_subset_Icc (hm hA hl hAl).le (hm hu hC huC).le (hzinner ω t ht)
  have hclock : ∀ ω, scalarInteriorExit S.path (s l) (s u) T ω =
      scalarInteriorExit (fun t ω => M.inverse (S.path t ω)) l u T ω := by
    apply R.inverseScale_exit_eq S.path S.continuous_path hc (by norm_num) hl hu
      M.inverse M.smooth.continuous T
    intro ω t ht
    exact ⟨himage (hzouter ω t ht),(M.inverse_eq _ (hzouter ω t ht)).self_of_nhds⟩
  have hinit : M.inverse (s x) = x := by
    rw [(M.inverse_eq (s x) ⟨(hm hA hx (hAl.trans hlx)).le,
      (hm hx hC (hxu.trans huC)).le⟩).self_of_nhds]
    exact R.scaleInverse_scale hc (by norm_num) hx
  obtain ⟨Q,hQ,hD⟩ := scalar_stopped_C2_transport_path hB ℱ hBa hind S M.lip.continuous M.D M.bound
    M.inverse M.smooth M.C₁ M.C₂ M.first_bound M.second_bound
    (fun z => Real.sqrt (2*a z)) b l u x hinit hclock (by
      intro ω t ht
      have hz := hzouter ω t ht
      have hzim := himage hz
      have hix := ScalarDiffusionRegularOn.scaleInverse_mem hzim
      have he := M.inverse_eq _ hz
      rw [he.deriv_eq, M.noise_eq _ hz, he.self_of_nhds]
      have h := R.inverseScale_noise hc (by norm_num : (0 : ℝ)<1) hix
      rw [ScalarDiffusionRegularOn.scale_scaleInverse hzim] at h
      exact h) (by
      intro ω t ht
      have hz := hzouter ω t ht
      have hzim := himage hz
      have hix := ScalarDiffusionRegularOn.scaleInverse_mem hzim
      have he := M.inverse_eq _ hz
      have htwo (f : ℝ → ℝ) : iteratedDeriv 2 f = deriv (deriv f) := by
        rw [show (2 : ℕ)=1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one]
      rw [htwo,he.deriv.deriv_eq,M.noise_eq _ hz,he.self_of_nhds]
      rw [mul_pow,Real.sq_sqrt (mul_nonneg (by norm_num) (R.positive _ hix).le)]
      have h := R.inverseScale_drift hc (by norm_num : (0 : ℝ)<1) hix
      rw [ScalarDiffusionRegularOn.scale_scaleInverse hzim] at h
      convert h using 1
      ring)
  refine ⟨Q,?_,?_,hD⟩
  · simpa only [hSZ] using hQ
  · intro ω
    rw [hQ,←hclock ω,hSZ]

end InterlacingDiffusions.Stochastic.ScalarWeakLaw
