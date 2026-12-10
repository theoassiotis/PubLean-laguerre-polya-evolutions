module

public import InterlacingDiffusions.Analysis.ScalarDiffusionScale
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The genuine interior inverse of scale and its C² jets under exactly (R).
These deterministic facts prepare the scale-coordinate construction of scalar
laws. No SDE change-of-variables or law identification is inferred here. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace InterlacingDiffusions

/-- The inverse of the actual scale primitive on its actual interior image. -/
def scalarScaleInverse (a b : ℝ → ℝ) (I : Set ℝ) (c k : ℝ) : ℝ → ℝ :=
  Function.invFunOn (scalarScalePrimitive a b c k) I

namespace ScalarDiffusionRegularOn
variable {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
include R

/-- The normalized scale primitive is genuinely C², even though b is only
continuous. -/
theorem scalePrimitive_contDiffOn {c : ℝ} (hc : c ∈ I) (k : ℝ) :
    ContDiffOn ℝ 2 (scalarScalePrimitive a b c k) I := by
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen R.isOpen]
  refine ⟨fun x hx => (R.hasDerivAt_scalePrimitive hc hx k).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  apply (R.scaleDensity_contDiffOn hc k).congr
  intro x hx
  exact (R.hasDerivAt_scalePrimitive hc hx k).deriv

theorem scalePrimitive_strictMonoOn {c k : ℝ} (hc : c ∈ I) (hk : 0 < k) :
    StrictMonoOn (scalarScalePrimitive a b c k) I := by
  apply strictMonoOn_of_deriv_pos R.ordConnected.convex
    (R.scalePrimitive_contDiffOn hc k).continuousOn
  intro x hx
  rw [(R.hasDerivAt_scalePrimitive hc (interior_subset hx) k).deriv]
  exact scalarScaleDensity_pos a b c hk x

theorem scaleInverse_scale {c k x : ℝ} (hc : c ∈ I) (hk : 0 < k) (hx : x ∈ I) :
    scalarScaleInverse a b I c k (scalarScalePrimitive a b c k x) = x :=
  (R.scalePrimitive_strictMonoOn hc hk).injOn.leftInvOn_invFunOn hx

omit R in
theorem scale_scaleInverse {c k y : ℝ} (hy : y ∈ scalarScalePrimitive a b c k '' I) :
    scalarScalePrimitive a b c k (scalarScaleInverse a b I c k y) = y :=
  Function.invFunOn_eq hy

omit R in
theorem scaleInverse_mem {c k y : ℝ} (hy : y ∈ scalarScalePrimitive a b c k '' I) :
    scalarScaleInverse a b I c k y ∈ I := Function.invFunOn_mem hy

/-- At each interior image point the actual set inverse agrees with the
C² inverse supplied by the inverse function theorem, on a full neighborhood.
This also proves that the actual scale image is open. -/
theorem scaleInverse_local {c k x : ℝ} (hc : c ∈ I) (hk : 0 < k) (hx : x ∈ I) :
    ∃ g : ℝ → ℝ, ContDiffAt ℝ 2 g (scalarScalePrimitive a b c k x) ∧
      g (scalarScalePrimitive a b c k x) = x ∧
      (∀ᶠ y in 𝓝 (scalarScalePrimitive a b c k x),
        scalarScalePrimitive a b c k (g y) = y ∧ g y ∈ I ∧
          scalarScaleInverse a b I c k y = g y) := by
  let f := scalarScalePrimitive a b c k
  let d := scalarScaleDensity a b c k x
  have hf : ContDiffAt ℝ 2 f x :=
    (R.scalePrimitive_contDiffOn hc k).contDiffAt (R.isOpen.mem_nhds hx)
  have hd : d ≠ 0 := (scalarScaleDensity_pos a b c hk x).ne'
  have hD := (R.hasDerivAt_scalePrimitive hc hx k).hasFDerivAt_equiv hd
  let g := hf.localInverse hD (by norm_num)
  have hg : ContDiffAt ℝ 2 g (f x) := hf.to_localInverse hD (by norm_num)
  have hgx : g (f x) = x := hf.localInverse_apply_image hD (by norm_num)
  have hright : ∀ᶠ y in 𝓝 (f x), f (g y) = y :=
    (hf.hasStrictFDerivAt' hD (by norm_num)).eventually_right_inverse
  have hmem : ∀ᶠ y in 𝓝 (f x), g y ∈ I := by
    apply hg.continuousAt.preimage_mem_nhds
    rw [hgx]
    exact R.isOpen.mem_nhds hx
  refine ⟨g, hg, hgx, ?_⟩
  filter_upwards [hright, hmem] with y hy hyI
  refine ⟨hy, hyI, ?_⟩
  calc
    scalarScaleInverse a b I c k y = scalarScaleInverse a b I c k (f (g y)) := congrArg _ hy.symm
    _ = g y := R.scaleInverse_scale hc hk hyI

/-- C² inverse scale under (R), on the entire actual interior image. -/
theorem scaleInverse_contDiffAt {c k y : ℝ} (hc : c ∈ I) (hk : 0 < k)
    (hy : y ∈ scalarScalePrimitive a b c k '' I) :
    ContDiffAt ℝ 2 (scalarScaleInverse a b I c k) y := by
  obtain ⟨x, hx, rfl⟩ := hy
  obtain ⟨g, hg, _, heq⟩ := R.scaleInverse_local hc hk hx
  exact hg.congr_of_eventuallyEq (heq.mono fun _ h => h.2.2)

theorem scaleImage_isOpen {c k : ℝ} (hc : c ∈ I) (hk : 0 < k) :
    IsOpen (scalarScalePrimitive a b c k '' I) := by
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨x, hx, rfl⟩
  obtain ⟨g, _, _, heq⟩ := R.scaleInverse_local hc hk hx
  filter_upwards [heq] with y hy
  exact ⟨g y, hy.2.1, hy.1⟩

/-- First derivative of the actual inverse, with no abstract inverse hypothesis. -/
theorem hasDerivAt_scaleInverse {c k y : ℝ} (hc : c ∈ I) (hk : 0 < k)
    (hy : y ∈ scalarScalePrimitive a b c k '' I) :
    HasDerivAt (scalarScaleInverse a b I c k)
      (scalarScaleDensity a b c k (scalarScaleInverse a b I c k y))⁻¹ y := by
  apply HasDerivAt.of_local_left_inverse
    (R.scaleInverse_contDiffAt hc hk hy).continuousAt
    (R.hasDerivAt_scalePrimitive hc (scaleInverse_mem hy) k)
    (scalarScaleDensity_pos a b c hk _).ne'
  filter_upwards [(R.scaleImage_isOpen hc hk).mem_nhds hy] with z hz
  exact scale_scaleInverse hz

/-- The second inverse derivative is `b/(a(s′)²)`, the drift needed in
inverse-scale Itô. Only continuity of b is used. -/
theorem hasDerivAt_deriv_scaleInverse {c k y : ℝ} (hc : c ∈ I) (hk : 0 < k)
    (hy : y ∈ scalarScalePrimitive a b c k '' I) :
    HasDerivAt (deriv (scalarScaleInverse a b I c k))
      (b (scalarScaleInverse a b I c k y) /
        (a (scalarScaleInverse a b I c k y) *
          scalarScaleDensity a b c k (scalarScaleInverse a b I c k y)^2)) y := by
  have hx := scaleInverse_mem hy
  have hinv := R.hasDerivAt_scaleInverse hc hk hy
  have hs := (R.hasDerivAt_scaleDensity hc hx k).comp y hinv
  have hs0 := (scalarScaleDensity_pos a b c hk (scalarScaleInverse a b I c k y)).ne'
  have ha0 := (R.positive _ hx).ne'
  have hjet : HasDerivAt
      (fun z => (scalarScaleDensity a b c k (scalarScaleInverse a b I c k z))⁻¹)
      (b (scalarScaleInverse a b I c k y) /
        (a (scalarScaleInverse a b I c k y) *
          scalarScaleDensity a b c k (scalarScaleInverse a b I c k y)^2)) y := by
    convert hs.inv hs0 using 1
    · rfl
    · dsimp only [Function.comp_apply]
      field_simp
  apply hjet.congr_of_eventuallyEq
  filter_upwards [(R.scaleImage_isOpen hc hk).mem_nhds hy] with z hz
  exact (R.hasDerivAt_scaleInverse hc hk hz).deriv

/-- Actual inverse scale is C² on its whole open scale interval. -/
theorem scaleInverse_contDiffOn {c k : ℝ} (hc : c ∈ I) (hk : 0 < k) :
    ContDiffOn ℝ 2 (scalarScaleInverse a b I c k) (scalarScalePrimitive a b c k '' I) :=
  fun _ hy => (R.scaleInverse_contDiffAt hc hk hy).contDiffWithinAt

/-- The transformed scale noise is C¹ under (R), even if b is merely continuous. -/
theorem scaleNoise_contDiffOn {c k : ℝ} (hc : c ∈ I) (hk : 0 < k) :
    ContDiffOn ℝ 1 (fun z =>
      scalarScaleDensity a b c k (scalarScaleInverse a b I c k z) *
        Real.sqrt (2 * a (scalarScaleInverse a b I c k z)))
      (scalarScalePrimitive a b c k '' I) := by
  have hinv := (R.scaleInverse_contDiffOn hc hk).of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)
  have hmap : MapsTo (scalarScaleInverse a b I c k) (scalarScalePrimitive a b c k '' I) I :=
    fun _ hy => scaleInverse_mem hy
  exact ((R.scaleDensity_contDiffOn hc k).comp hinv hmap).mul
    ((contDiffOn_const.mul (R.diffusion.comp hinv hmap)).sqrt
      (fun z hz => (mul_pos (by norm_num) (R.positive _ (hmap hz))).ne'))

/-- Every closed scale segment in the interior has an actual Lipschitz bound
for the transformed noise; none is an additional source assumption. -/
theorem scaleNoise_lipschitzOn_segment {c k p q : ℝ} (hc : c ∈ I) (hk : 0 < k)
    (hseg : Icc p q ⊆ scalarScalePrimitive a b c k '' I) :
    ∃ K, LipschitzOnWith K (fun z =>
      scalarScaleDensity a b c k (scalarScaleInverse a b I c k z) *
        Real.sqrt (2 * a (scalarScaleInverse a b I c k z))) (Icc p q) :=
  ((R.scaleNoise_contDiffOn hc hk).mono hseg).exists_lipschitzOnWith
    (by norm_num) (convex_Icc _ _) isCompact_Icc

/-- The inverse-scale drift jet recovers the original b with the exact
normalization of the source generator. -/
theorem inverseScale_drift {c k x : ℝ} (hc : c ∈ I) (hk : 0 < k) (hx : x ∈ I) :
    a x * scalarScaleDensity a b c k x^2 *
      deriv (deriv (scalarScaleInverse a b I c k)) (scalarScalePrimitive a b c k x) = b x := by
  rw [(R.hasDerivAt_deriv_scaleInverse hc hk ⟨x, hx, rfl⟩).deriv,
    R.scaleInverse_scale hc hk hx]
  field_simp [(R.positive x hx).ne', (scalarScaleDensity_pos a b c hk x).ne']

/-- The inverse-scale noise jet recovers the original `sqrt(2a)`. -/
theorem inverseScale_noise {c k x : ℝ} (hc : c ∈ I) (hk : 0 < k) (hx : x ∈ I) :
    deriv (scalarScaleInverse a b I c k) (scalarScalePrimitive a b c k x) *
      (scalarScaleDensity a b c k x * Real.sqrt (2 * a x)) = Real.sqrt (2 * a x) := by
  rw [(R.hasDerivAt_scaleInverse hc hk ⟨x, hx, rfl⟩).deriv, R.scaleInverse_scale hc hk hx]
  field_simp [(scalarScaleDensity_pos a b c hk x).ne']

/-- Every finite closed interior segment is carried onto the literal closed
segment between its scale values. -/
theorem scalePrimitive_image_segment {c k A C : ℝ} (hc : c ∈ I) (hk : 0 < k)
    (hAC : A ≤ C) (hseg : Icc A C ⊆ I) :
    scalarScalePrimitive a b c k '' Icc A C =
      Icc (scalarScalePrimitive a b c k A) (scalarScalePrimitive a b c k C) :=
  ContinuousOn.image_Icc_of_monotoneOn hAC
    ((R.scalePrimitive_contDiffOn hc k).continuousOn.mono hseg)
    ((R.scalePrimitive_strictMonoOn hc hk).monotoneOn.mono hseg)

/-- Scale is L-harmonic pointwise in the interior. -/
theorem scalePrimitive_generator_zero {c k x : ℝ} (hc : c ∈ I) (hx : x ∈ I) :
    a x * deriv (deriv (scalarScalePrimitive a b c k)) x +
      b x * deriv (scalarScalePrimitive a b c k) x = 0 := by
  have he : deriv (scalarScalePrimitive a b c k) =ᶠ[𝓝 x] scalarScaleDensity a b c k := by
    filter_upwards [R.isOpen.mem_nhds hx] with y hy
    exact (R.hasDerivAt_scalePrimitive hc hy k).deriv
  rw [he.deriv_eq, (R.hasDerivAt_scaleDensity hc hx k).deriv,
    (R.hasDerivAt_scalePrimitive hc hx k).deriv]
  field_simp [(R.positive x hx).ne']
  ring

end ScalarDiffusionRegularOn
end InterlacingDiffusions
