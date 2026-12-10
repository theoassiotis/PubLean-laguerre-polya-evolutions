module

public import InterlacingDiffusions.Analysis.ScalarDiffusionScaleInverse
public import LaguerreEvolution.Internal.C2BoundedCutoff
public import Mathlib.Topology.MetricSpace.Thickening

/-! Genuine bounded-jet C² extensions of inverse scale on finite segments.
The compact extension is constructed using an actual smooth bump supported
inside the open scale image; no Whitney extension assumption is introduced. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal
namespace InterlacingDiffusions

/-- A C² function on an open real domain has a globally C² compactly
supported extension agreeing on a neighborhood of each point of a prescribed
closed segment in that domain. Both derivative bounds are constructed. -/
theorem exists_scalar_C2_segment_extension {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) {p q : ℝ} (hpq : p ≤ q) (hseg : Icc p q ⊆ U) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧ HasCompactSupport g ∧
      (∃ C₁ C₂ : ℝ≥0, (∀ z, ‖deriv g z‖ ≤ (C₁ : ℝ)) ∧
        ∀ z, ‖iteratedDeriv 2 g z‖ ≤ (C₂ : ℝ)) ∧
      ∀ z ∈ Icc p q, g =ᶠ[𝓝 z] f := by
  obtain ⟨δ, hδ, hthick⟩ := isCompact_Icc.exists_thickening_subset_open hU hseg
  let v := (p+q)/2
  let r := (q-p)/2
  have hr : 0 ≤ r := by dsimp [r]; linarith
  let β : ContDiffBump v := ⟨r+δ/4, r+δ/2, by positivity, by linarith⟩
  have hbU : tsupport (β : ℝ → ℝ) ⊆ U := by
    rw [β.tsupport_eq]
    intro z hz
    apply hthick
    apply mem_thickening_iff.mpr
    have hdist := abs_le.mp (show |z-v| ≤ r+δ/2 from hz)
    by_cases hzp : z < p
    · refine ⟨p, ⟨le_rfl, hpq⟩, ?_⟩
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hzp)]
      dsimp [v, r] at hdist
      linarith
    · by_cases hqz : q < z
      · refine ⟨q, ⟨hpq, le_rfl⟩, ?_⟩
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hqz)]
        dsimp [v, r] at hdist
        linarith
      · exact ⟨z, ⟨le_of_not_gt hzp, le_of_not_gt hqz⟩, by simpa using hδ⟩
  let g : ℝ → ℝ := fun z => β z * f z
  have hgc : ContDiff ℝ 2 g := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ tsupport (β : ℝ → ℝ)
    · exact β.contDiff.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds (hbU hz)))
    · apply contDiffAt_const.congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport (β : ℝ → ℝ)).isOpen_compl.mem_nhds hz] with w hw
      change β w * f w = 0
      rw [image_eq_zero_of_notMem_tsupport hw, zero_mul]
  have hgs : HasCompactSupport g := β.hasCompactSupport.mul_right
  have hd : Continuous (deriv g) := by
    simpa only [iteratedDeriv_one] using hgc.continuous_iteratedDeriv 1 (by norm_num)
  obtain ⟨C₁, hC₁⟩ := LaguerreGeneral.Internal.continuous_compactSupport_real_bound
    (deriv g) hd hgs.deriv
  have htwo (u : ℝ → ℝ) : iteratedDeriv 2 u = deriv (deriv u) := by
    rw [show (2 : ℕ) = 1+1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have h₂s : HasCompactSupport (iteratedDeriv 2 g) := by
    rw [htwo]
    exact hgs.deriv.deriv
  obtain ⟨C₂, hC₂⟩ := LaguerreGeneral.Internal.continuous_compactSupport_real_bound
    (iteratedDeriv 2 g) (hgc.continuous_iteratedDeriv' 2) h₂s
  refine ⟨g, hgc, hgs, ⟨C₁, C₂, hC₁, hC₂⟩, ?_⟩
  intro z hz
  have hzb : z ∈ ball v β.rIn := by
    change |z-v| < r+δ/4
    apply lt_of_le_of_lt _ (by linarith : r < r+δ/4)
    apply abs_le.mpr
    dsimp [v, r]
    constructor <;> linarith [hz.1, hz.2]
  filter_upwards [β.eventuallyEq_one_of_mem_ball hzb] with w hw
  change β w * f w = f w
  change β w = (1 : ℝ) at hw
  rw [hw, one_mul]

namespace ScalarDiffusionRegularOn
variable {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
include R

/-- The inverse-scale test required for compact scalar Itô is actually
constructed, including bounded global first/second derivatives and all jets. -/
theorem exists_scaleInverse_C2_extension {c k A C : ℝ} (hc : c ∈ I) (hk : 0 < k)
    (hAC : A ≤ C) (hseg : Icc A C ⊆ I) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧ HasCompactSupport g ∧
      (∃ C₁ C₂ : ℝ≥0, (∀ z, ‖deriv g z‖ ≤ (C₁ : ℝ)) ∧
        ∀ z, ‖iteratedDeriv 2 g z‖ ≤ (C₂ : ℝ)) ∧
      ∀ z ∈ Icc (scalarScalePrimitive a b c k A) (scalarScalePrimitive a b c k C),
        g =ᶠ[𝓝 z] scalarScaleInverse a b I c k := by
  have himage : Icc (scalarScalePrimitive a b c k A) (scalarScalePrimitive a b c k C) ⊆
      scalarScalePrimitive a b c k '' I := by
    rw [← R.scalePrimitive_image_segment hc hk hAC hseg]
    exact image_mono hseg
  exact exists_scalar_C2_segment_extension (R.scaleImage_isOpen hc hk)
    (R.scaleInverse_contDiffOn hc hk)
    ((R.scalePrimitive_strictMonoOn hc hk).monotoneOn
      (hseg ⟨le_rfl, hAC⟩) (hseg ⟨hAC, le_rfl⟩) hAC) himage

end ScalarDiffusionRegularOn
end InterlacingDiffusions
