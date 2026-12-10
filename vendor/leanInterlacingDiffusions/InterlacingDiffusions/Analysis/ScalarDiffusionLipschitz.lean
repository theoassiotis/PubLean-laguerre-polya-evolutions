module

public import InterlacingDiffusions.Analysis.ScalarDiffusionStopped
public import InterlacingDiffusions.Analysis.ScalarDiffusionScaleInverse
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Actual compact scalar stopped constructors for Lipschitz noise, and their
application to the scale-coordinate noise derived from (R) alone. The modulus
used internally is constructed explicitly, not assumed. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions

/-- The linear YW modulus has an actually divergent reciprocal integral. -/
theorem scalarLinearYWModulus : Analysis.YWModulusData (fun x : ℝ => x) where
  positive := fun _ hx => hx
  monotone := fun _ _ _ _ h => h
  reciprocal_diverges := by
    intro b hb M
    let q := max M 0 + 1
    have hq : 0 < q := by dsimp [q]; linarith [le_max_right M 0]
    have he : 1 < Real.exp q := by simpa using Real.exp_lt_exp.mpr hq
    let a := b / Real.exp q
    have ha : 0 < a := div_pos hb (Real.exp_pos q)
    have hab : a < b := (div_lt_self hb he)
    refine ⟨a, ha, hab, ?_⟩
    rw [integral_one_div_of_pos ha hb]
    have hba : b / a = Real.exp q := by dsimp [a]; field_simp
    rw [hba, Real.log_exp]
    dsimp [q]
    linarith [le_max_left M 0]

namespace Stochastic

/-- Lipschitz noise on a compact interval supplies its own valid YW bound. -/
theorem exists_scalar_compact_stopped_sde_lipschitz {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (b σ : ℝ → ℝ) (A l x u C : ℝ) (hAl : A < l) (hlx : l < x)
    (hxu : x < u) (huC : u < C) (Lb Lσ : ℝ≥0)
    (hbL : LipschitzOnWith Lb b (Icc A C)) (hσL : LipschitzOnWith Lσ σ (Icc A C))
    (T : ℝ≥0) (hT : 0 < T) :
    Nonempty (ScalarCompactStoppedSDE P B hB ℱ hBa hind σ b l u x T) := by
  have hAC : 0 ≤ C - A := sub_nonneg.mpr (hAl.trans (hlx.trans (hxu.trans huC))).le
  let K : ℝ≥0 := Lσ^2 * (C-A).toNNReal
  apply exists_scalar_compact_stopped_sde hB ℱ hBa hind hnull b σ A l x u C
    hAl hlx hxu huC Lb hbL hσL.continuousOn scalarLinearYWModulus K _ T hT
  intro z hz w hw _hzw
  have hn : |σ z - σ w| ≤ (Lσ : ℝ) * |z-w| := by
    simpa only [Real.dist_eq] using hσL.dist_le_mul z hz w hw
  have hd : |z-w| ≤ C-A := abs_le.mpr ⟨by linarith [hz.1, hw.2], by linarith [hz.2, hw.1]⟩
  have hsq : (σ z-σ w)^2 ≤ (Lσ : ℝ)^2 * |z-w|^2 := by
    have h := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg Lσ.coe_nonneg (abs_nonneg _))).mpr hn
    simpa only [sq_abs, mul_pow] using h
  have hd2 : |z-w|^2 ≤ (C-A)*|z-w| := by nlinarith [abs_nonneg (z-w)]
  calc
    (σ z - σ w)^2 ≤ (Lσ : ℝ)^2 * |z-w|^2 := hsq
    _ ≤ (Lσ : ℝ)^2 * ((C-A)*|z-w|) := mul_le_mul_of_nonneg_left hd2 (sq_nonneg _)
    _ = (K : ℝ) * (fun r : ℝ => r) |z-w| := by
      dsimp [K]
      rw [max_eq_left hAC]
      ring

/-- Under (R) alone, the actual scale-coordinate noise has a genuine stopped
Brownian SDE with zero drift. Inverse-scale stochastic transport back to the
original coefficients is a separate theorem. -/
theorem exists_scalar_compact_scale_sde {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k)
    (A l x u C : ℝ) (hAl : A < l) (hlx : l < x) (hxu : x < u) (huC : u < C)
    (hI : Icc A C ⊆ I) (T : ℝ≥0) (hT : 0 < T) :
    Nonempty (ScalarCompactStoppedSDE P B hB ℱ hBa hind
      (fun z => scalarScaleDensity a b c k (scalarScaleInverse a b I c k z) *
        Real.sqrt (2 * a (scalarScaleInverse a b I c k z))) (fun _ => 0)
      (scalarScalePrimitive a b c k l) (scalarScalePrimitive a b c k u)
      (scalarScalePrimitive a b c k x) T) := by
  have hAC := hAl.trans (hlx.trans (hxu.trans huC))
  have hA : A ∈ I := hI ⟨le_rfl, hAC.le⟩
  have hC : C ∈ I := hI ⟨hAC.le, le_rfl⟩
  have hl : l ∈ I := hI ⟨hAl.le, (hlx.trans (hxu.trans huC)).le⟩
  have hx : x ∈ I := hI ⟨(hAl.trans hlx).le, (hxu.trans huC).le⟩
  have hu : u ∈ I := hI ⟨(hAl.trans (hlx.trans hxu)).le, huC.le⟩
  have hmono := R.scalePrimitive_strictMonoOn hc hk
  have himage : Icc (scalarScalePrimitive a b c k A) (scalarScalePrimitive a b c k C) ⊆
      scalarScalePrimitive a b c k '' I := by
    rw [← R.scalePrimitive_image_segment hc hk hAC.le hI]
    exact image_mono hI
  obtain ⟨Lσ, hσ⟩ := R.scaleNoise_lipschitzOn_segment hc hk himage
  exact exists_scalar_compact_stopped_sde_lipschitz hB ℱ hBa hind hnull (fun _ => 0) _
    (scalarScalePrimitive a b c k A) (scalarScalePrimitive a b c k l)
    (scalarScalePrimitive a b c k x) (scalarScalePrimitive a b c k u)
    (scalarScalePrimitive a b c k C) (hmono hA hl hAl) (hmono hl hx hlx)
    (hmono hx hu hxu) (hmono hu hC huC) 0 Lσ
    (by simp) hσ T hT

end Stochastic
end InterlacingDiffusions
