module

public import InterlacingDiffusions.Stochastic.ScalarWeakLaw.RegularScaleModel
public import InterlacingDiffusions.Analysis.ScalarDiffusionScaleUniqueness
public import InterlacingDiffusions.Analysis.ScalarDiffusionLipschitz
public import InterlacingDiffusions.Analysis.ScalarResolventPrimitive
public import InterlacingDiffusions.Stochastic.ReflectedYWCompactLifetime
public import InterlacingDiffusions.Stochastic.ReflectedYWLifetimeRegularity
public import InterlacingDiffusions.Stochastic.OneWallClockExhaustion

/-! Exact source regularity gives a compact reflected process in smooth
scale coordinates. Its drift is zero and its noise has the checked compact
Lipschitz continuation. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

/-- Constant reflecting wall, viewed as an adapted continuous path. -/
def scalarConstantWall {Ω : Type*} (z : ℝ) : Ω → C(ℝ≥0, ℝ) :=
  fun _ => ContinuousMap.const _ z

theorem scalarConstantWall_apply {Ω : Type*} (z : ℝ) (ω : Ω) (t : ℝ≥0) :
    scalarConstantWall z ω t = z := rfl

/-- One deterministic wall-clock index covers a deterministic horizon for
every sample when both walls are constant. -/
theorem scalarConstantWall_clock_covers {Ω : Type*} {p q : ℝ} (hpq : p < q)
    (M : ℝ≥0) (T : ℝ≥0) :
    ∃ n, ∀ ω : Ω, T ≤ ywLifetimeClock (scalarConstantWall p) (scalarConstantWall q) M n ω := by
  classical
  by_cases hΩ : Nonempty Ω
  · let ω₀ := Classical.choice hΩ
    have ht : (T : WithTop ℝ≥0) <
        reflectedWallTouch (scalarConstantWall p) (scalarConstantWall q) ω₀ := by
      rw [reflectedWallTouch_eq_top_of_separated _ _ (fun _ _ => hpq)]
      exact WithTop.coe_lt_top T
    obtain ⟨n, hn⟩ := ywLifetimeClock_covers_before_touch _ _ M ω₀ hpq T ht
    exact ⟨n, fun _ => hn⟩
  · exact ⟨0, fun ω => (hΩ ⟨ω⟩).elim⟩

/-- A genuine all-time fixed-wall reflected scale process and the same
deterministic inverse-scale model used in the unreflected scalar branch. -/
structure ScalarCompactReflectedScaleFamily {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (a b : ℝ → ℝ) (I : Set ℝ) (A l x u C c : ℝ) where
  model : ScalarWeakLaw.RegularScaleModel a b I A C c
  reflected : ReflectedYWLifetimeSolution P B hB ℱ hBa hind model.noise (fun _ => 0)
    (compactWallNormBound (scalarScalePrimitive a b c 1 l) (scalarScalePrimitive a b c 1 u))
    (fun _ => scalarScalePrimitive a b c 1 x)
    (scalarConstantWall (scalarScalePrimitive a b c 1 l))
    (scalarConstantWall (scalarScalePrimitive a b c 1 u))

/-- Exact (R) constructs an actual scale-reflected family for any start in
the closed compact interval, including the prescribed reflecting endpoints. -/
theorem exists_compact_reflectedScaleFamily_of_regular
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {A l x u C c : ℝ} (hc : c ∈ I) (hAl : A < l) (hlu : l < u) (huC : u < C)
    (hseg : Icc A C ⊆ I) (hx : x ∈ Icc l u) :
    Nonempty (ScalarCompactReflectedScaleFamily P B hB ℱ hBa hind a b I A l x u C c) := by
  let s := scalarScalePrimitive a b c 1
  have hAC := hAl.trans (hlu.trans huC)
  have hI : Icc l u ⊆ I := (Icc_subset_Icc hAl.le huC.le).trans hseg
  have h₁ : (0 : ℝ) < 1 := by norm_num
  have hm := R.scalePrimitive_strictMonoOn hc h₁
  have hlI : l ∈ I := hI ⟨le_rfl, hlu.le⟩
  have huI : u ∈ I := hI ⟨hlu.le, le_rfl⟩
  have hs : s l < s u := hm hlI huI hlu
  have hsL : s l ≤ s x := hm.monotoneOn hlI (hI hx) hx.1
  have hsU : s x ≤ s u := hm.monotoneOn (hI hx) huI hx.2
  obtain ⟨M⟩ := ScalarWeakLaw.exists_regular_scale_model R A C c hAC hseg hc
  obtain ⟨K, hK⟩ := scalar_lipschitz_noise_bound hs.le M.lip.lipschitzOnWith
  obtain ⟨F⟩ := exists_reflected_yw_compact_wall_lifetime hB ℱ hBa hind hnull
    (fun _ => 0) M.noise (s l) (s u) hs.le 0
    (LipschitzWith.const _).lipschitzOnWith M.lip.continuous.continuousOn
    scalarLinearYWModulus K (fun z hz w hw _ => hK z hz w hw)
    (fun _ => s x) stronglyMeasurable_const
    (scalarConstantWall (s l)) (scalarConstantWall (s u))
    (fun _ => measurable_const) (fun _ => measurable_const)
    (fun _ => hs) (fun _ => hsL) (fun _ => hsU)
    (fun _ _ => ⟨le_rfl, le_rfl⟩)
  exact ⟨⟨M, F⟩⟩

namespace ScalarWeakLaw.RegularScaleModel

variable {a b : ℝ → ℝ} {I : Set ℝ} {A C c : ℝ}
  (M : ScalarWeakLaw.RegularScaleModel a b I A C c)
  (R : ScalarDiffusionRegularOn a b I)

local notation "s" => scalarScalePrimitive a b c 1

include R

/-- The inverse extension recovers the original coordinate at each point
of the entire outer compact interval. -/
theorem inverse_scale_on_compact
    (hc : c ∈ I) (hseg : Icc A C ⊆ I) {z : ℝ} (hz : z ∈ Icc A C) :
    M.inverse (s z) = z := by
  have h₁ : (0 : ℝ) < 1 := by norm_num
  have hAC := hz.1.trans hz.2
  have hm := (R.scalePrimitive_strictMonoOn hc h₁).monotoneOn.mono hseg
  have hsz : s z ∈ Icc (s A) (s C) :=
    ⟨hm ⟨le_rfl, hAC⟩ hz hz.1, hm hz ⟨hAC, le_rfl⟩ hz.2⟩
  exact (M.inverse_eq _ hsz).self_of_nhds.trans (R.scaleInverse_scale hc h₁ (hseg hz))

/-- Pullback through the actual inverse scale preserves the original
generator at every point of the compact carrier. -/
theorem scale_pullback_generator
    (hc : c ∈ I) (hseg : Icc A C ⊆ I)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) {z : ℝ} (hz : z ∈ Icc A C) :
    (1 / 2 : ℝ) * deriv (deriv (fun y => f (M.inverse y))) (s z) * M.noise (s z)^2 =
      scalarDiffusionGenerator a b f z := by
  have h₁ : (0 : ℝ) < 1 := by norm_num
  have hzI := hseg hz
  have hAC := hz.1.trans hz.2
  have hm := (R.scalePrimitive_strictMonoOn hc h₁).monotoneOn.mono hseg
  have hsz : s z ∈ Icc (s A) (s C) :=
    ⟨hm ⟨le_rfl, hAC⟩ hz hz.1, hm hz ⟨hAC, le_rfl⟩ hz.2⟩
  have hInv := M.inverse_scale_on_compact R hc hseg hz
  have hN : M.noise (s z) = scalarScaleDensity a b c 1 z * Real.sqrt (2 * a z) := by
    simpa only [R.scaleInverse_scale hc h₁ hzI] using M.noise_eq _ hsz
  have hInvN : deriv M.inverse (s z) * M.noise (s z) = Real.sqrt (2 * a z) := by
    rw [(M.inverse_eq _ hsz).deriv_eq, hN]
    exact R.inverseScale_noise hc h₁ hzI
  have hInvD : a z * scalarScaleDensity a b c 1 z ^ 2 *
      deriv (deriv M.inverse) (s z) = b z := by
    rw [(M.inverse_eq _ hsz).deriv.deriv_eq]
    exact R.inverseScale_drift hc h₁ hzI
  have hD₁ (y : ℝ) :
      deriv (fun q => f (M.inverse q)) y = deriv f (M.inverse y) * deriv M.inverse y :=
    (((hf.differentiable (by norm_num) (M.inverse y)).hasDerivAt).comp y
      ((M.smooth.differentiable (by norm_num) y).hasDerivAt)).deriv
  have hfd : Differentiable ℝ (deriv f) :=
    ((contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1+1) f from hf)).2.2).differentiable (by norm_num)
  have hgd : Differentiable ℝ (deriv M.inverse) :=
    ((contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1+1) M.inverse from M.smooth)).2.2).differentiable
      (by norm_num)
  have hD₂ : deriv (deriv (fun q => f (M.inverse q))) (s z) =
      (deriv (deriv f) (M.inverse (s z)) * deriv M.inverse (s z)) * deriv M.inverse (s z) +
        deriv f (M.inverse (s z)) * deriv (deriv M.inverse) (s z) := by
    rw [show deriv (fun q => f (M.inverse q)) =
        (fun y => deriv f (M.inverse y) * deriv M.inverse y) from funext hD₁]
    exact ((((hfd (M.inverse (s z))).hasDerivAt).comp (s z)
      (M.smooth.differentiable (by norm_num) (s z)).hasDerivAt).mul
        (hgd (s z)).hasDerivAt).deriv
  have hQ : (1 / 2 : ℝ) * M.noise (s z)^2 * (deriv M.inverse (s z))^2 = a z := by
    calc
      _ = (1 / 2 : ℝ) * (deriv M.inverse (s z) * M.noise (s z))^2 := by ring
      _ = _ := by
        rw [hInvN, Real.sq_sqrt (mul_nonneg (by norm_num) (R.positive z hzI).le)]
        ring
  have hD : (1 / 2 : ℝ) * M.noise (s z)^2 * deriv (deriv M.inverse) (s z) = b z := by
    rw [hN, mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num) (R.positive z hzI).le)]
    convert hInvD using 1
    ring
  calc
    _ = ((1 / 2 : ℝ) * M.noise (s z)^2 * (deriv M.inverse (s z))^2) * deriv (deriv f) z +
        ((1 / 2 : ℝ) * M.noise (s z)^2 * deriv (deriv M.inverse) (s z)) * deriv f z := by
      rw [hD₂, hInv]
      ring
    _ = _ := by rw [hQ, hD, scalarDiffusionGenerator]

/-- Neumann traces are transported exactly by the increasing smooth scale. -/
theorem scale_pullback_deriv_zero
    (hc : c ∈ I) (hseg : Icc A C ⊆ I)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) {z : ℝ} (hz : z ∈ Icc A C)
    (hzero : deriv f z = 0) :
    deriv (fun y => f (M.inverse y)) (s z) = 0 := by
  have hd := (((hf.differentiable (by norm_num) (M.inverse (s z))).hasDerivAt).comp (s z)
    ((M.smooth.differentiable (by norm_num) (s z)).hasDerivAt)).deriv
  change deriv (fun y => f (M.inverse y)) (s z) =
    deriv f (M.inverse (s z)) * deriv M.inverse (s z) at hd
  rw [hd, M.inverse_scale_on_compact R hc hseg hz, hzero, zero_mul]

end ScalarWeakLaw.RegularScaleModel

namespace ScalarCompactReflectedScaleFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {A l x u C c : ℝ}
  (F : ScalarCompactReflectedScaleFamily P B hB ℱ hBa hind a b I A l x u C c)

local notation "s" => scalarScalePrimitive a b c 1

/-- Actual source-coordinate path obtained by applying the checked smooth
inverse scale to the corresponding genuine reflected path. -/
def path (t : ℝ≥0) (ω : Ω) : ℝ := F.model.inverse (F.reflected.path t ω)

theorem path_adapted : StronglyAdapted ℱ F.path :=
  fun t => F.model.smooth.continuous.comp_stronglyMeasurable (F.reflected.adapted t)

theorem scale_path_regular (h : s l < s u) :
    ∀ᵐ ω ∂P, Continuous (fun t => F.reflected.path t ω) ∧
      ∀ t, F.reflected.path t ω ∈ Icc (s l) (s u) := by
  let L : Ω → C(ℝ≥0, ℝ) := scalarConstantWall (s l)
  let U : Ω → C(ℝ≥0, ℝ) := scalarConstantWall (s u)
  have ht (ω : Ω) (T : ℝ≥0) : (T : WithTop ℝ≥0) < reflectedWallTouch L U ω := by
    rw [reflectedWallTouch_eq_top_of_separated L U (fun _ _ => h)]
    exact WithTop.coe_lt_top _
  filter_upwards [F.reflected.regular_before_touch (fun _ => h)] with ω hω
  refine ⟨continuous_iff_continuousAt.mpr ?_, fun t => (hω t (ht ω t)).2.2.2.2.2 t le_rfl⟩
  intro t
  exact (hω (t+1) (ht ω (t+1))).1.continuousAt (Iic_mem_nhds (lt_add_one t))

theorem path_regular (R : ScalarDiffusionRegularOn a b I)
    (hc : c ∈ I) (hAl : A < l) (hlu : l < u) (huC : u < C) (hseg : Icc A C ⊆ I) :
    ∀ᵐ ω ∂P, Continuous (fun t => F.path t ω) ∧ ∀ t, F.path t ω ∈ Icc l u := by
  have hI : Icc l u ⊆ I := (Icc_subset_Icc hAl.le huC.le).trans hseg
  have h₁ : (0 : ℝ) < 1 := by norm_num
  have hm := R.scalePrimitive_strictMonoOn hc h₁
  have hA : A ∈ I := hseg ⟨le_rfl, (hAl.trans (hlu.trans huC)).le⟩
  have hC : C ∈ I := hseg ⟨(hAl.trans (hlu.trans huC)).le, le_rfl⟩
  have hlI : l ∈ I := hI ⟨le_rfl, hlu.le⟩
  have huI : u ∈ I := hI ⟨hlu.le, le_rfl⟩
  have hs : s l < s u := hm hlI huI hlu
  filter_upwards [F.scale_path_regular hs] with ω ⟨hY, hYb⟩
  refine ⟨F.model.smooth.continuous.comp hY, ?_⟩
  intro t
  obtain ⟨z, hz, he⟩ : F.reflected.path t ω ∈ s '' Icc l u := by
    rw [R.scalePrimitive_image_segment hc h₁ hlu.le hI]
    exact hYb t
  change F.model.inverse (F.reflected.path t ω) ∈ Icc l u
  rw [← he, (F.model.inverse_eq _ ⟨(hm hA (hI hz) (hAl.trans_le hz.1)).le,
    (hm (hI hz) hC (hz.2.trans_lt huC)).le⟩).self_of_nhds, R.scaleInverse_scale hc h₁ (hI hz)]
  exact hz

theorem path_initial (R : ScalarDiffusionRegularOn a b I)
    (hc : c ∈ I) (hseg : Icc A C ⊆ I) (hx : x ∈ Icc A C) (ω : Ω) :
    F.path 0 ω = x := by
  have h₁ : (0 : ℝ) < 1 := by norm_num
  have hAC := hx.1.trans hx.2
  have hm := (R.scalePrimitive_strictMonoOn hc h₁).monotoneOn.mono hseg
  rw [path, F.reflected.initial, (F.model.inverse_eq _ ⟨
      hm ⟨le_rfl, hAC⟩ hx hx.1, hm hx ⟨hAC, le_rfl⟩ hx.2⟩).self_of_nhds,
    R.scaleInverse_scale hc h₁ (hseg hx)]

end ScalarCompactReflectedScaleFamily
end InterlacingDiffusions.Stochastic
