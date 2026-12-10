module

public import InterlacingDiffusions.Analysis.C12LocalJets
public import InterlacingDiffusions.Analysis.C12Taylor
import Mathlib.Tactic

/-! Local anisotropic Taylor estimates on compact time-space rectangles.
The entire rectangle lies in the open jet domain, so both increment-splitting
segments are valid. No extension or finite-dimensional hypothesis is used. -/

set_option maxSynthPendingDepth 4

@[expose] public section

open Set Filter
open scoped Topology

namespace InterlacingDiffusions.Analysis
namespace C12JetsOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {U : Set (ℝ × E)} {F : ℝ → E → ℝ} (J : C12JetsOn U F)

noncomputable def spatialRemainder (t : ℝ) (x y : E) : ℝ :=
  F t y - F t x - J.space t x (y - x) -
    (1 / 2 : ℝ) * J.hessian t x (y - x) (y - x)


lemma contDiffOn_space (J : C12JetsOn U F) (hU : IsOpen U) (t : ℝ) :
    ContDiffOn ℝ 2 (F t) {x | (t,x) ∈ U} := by
  let V := {x : E | (t,x) ∈ U}
  have hV : IsOpen V := hU.preimage (continuous_const.prodMk continuous_id)
  have hcont : ContinuousOn (J.hessian t) V :=
    J.continuous_hessian.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => hx)
  have hder : ContDiffOn ℝ 1 (J.space t) V := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num,
      contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hV.uniqueDiffOn]
    refine ⟨by norm_num, J.hessian t, ?_, fun x hx => (J.hasFDerivAt_hessian t x hx).hasFDerivWithinAt⟩
    rwa [contDiffOn_zero]
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num,
    contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hV.uniqueDiffOn]
  exact ⟨by norm_num, J.space t, hder, fun x hx => (J.hasFDerivAt_space t x hx).hasFDerivWithinAt⟩

lemma line_deriv (t : ℝ) (x v : E) (r : ℝ) (hr : (t,x + r • v) ∈ U) :
    deriv (fun s : ℝ => F t (x + s • v)) r = J.space t (x + r • v) v := by
  simpa only [Function.comp_def, id_eq, one_smul] using
    ((J.hasFDerivAt_space t (x + r • v) hr).comp_hasDerivAt r
      (((hasDerivAt_id r).smul_const v).const_add x)).deriv

lemma line_second_deriv (hU : IsOpen U) (t : ℝ) (x v : E) (r : ℝ)
    (hr : (t,x + r • v) ∈ U) :
    iteratedDeriv 2 (fun s : ℝ => F t (x + s • v)) r =
      J.hessian t (x + r • v) v v := by
  have hline := (((hasDerivAt_id r).smul_const v).const_add x)
  have hh := ((J.hasFDerivAt_hessian t (x + r • v) hr).comp_hasDerivAt r
    hline).clm_apply (hasDerivAt_const r v)
  have hn : ∀ᶠ s in 𝓝 r, (t,x + s • v) ∈ U :=
    (continuous_const.prodMk (continuous_const.add (continuous_id.smul continuous_const))).continuousAt.preimage_mem_nhds
      (hU.mem_nhds hr)
  have he : deriv (fun s : ℝ => F t (x + s • v)) =ᶠ[𝓝 r]
      fun s => J.space t (x + s • v) v := hn.mono fun s hs => J.line_deriv t x v s hs
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, he.deriv_eq]
  simpa only [Function.comp_def, id_eq, one_smul, map_zero, add_zero] using hh.deriv

lemma spatial_second_order_mean (hU : IsOpen U) (K : Set E) (hconv : Convex ℝ K)
    (t : ℝ) (ht : ∀ z ∈ K, (t,z) ∈ U) (x y : E) (hx : x ∈ K) (hy : y ∈ K) :
    ∃ s ∈ Ioo (0 : ℝ) 1,
      F t y - F t x - J.space t x (y - x) =
        (1 / 2 : ℝ) * J.hessian t (x + s • (y - x)) (y - x) (y - x) := by
  let g := fun s : ℝ => F t (x + s • (y - x))
  have hseg (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : x + s • (y - x) ∈ K := by
    have hz := hconv hx hy (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
    convert hz using 1; module
  have hgc : ContDiffOn ℝ 2 g (uIcc (0 : ℝ) 1) := by
    apply (J.contDiffOn_space hU t).comp
      (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn
    intro s hs
    apply ht _ (hseg s _)
    simpa using hs
  obtain ⟨s, hs, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) (by norm_num : (0 : ℝ) ≠ 1) hgc
  have hs' : s ∈ Ioo (0 : ℝ) 1 := by simpa using hs
  have hg0 : DifferentiableAt ℝ g 0 := by
    have hh := (J.hasFDerivAt_space t (x + (0 : ℝ) • (y-x)) (by simpa using ht x hx)).comp_hasDerivAt (0 : ℝ)
      (((hasDerivAt_id (0 : ℝ)).smul_const (y-x)).const_add x)
    exact hh.differentiableAt
  have hd : derivWithin g (uIcc (0 : ℝ) 1) 0 = deriv g 0 :=
    hg0.derivWithin ((uniqueDiffOn_uIcc (by norm_num : (0 : ℝ) ≠ 1)) 0 left_mem_uIcc)
  have hp : taylorWithinEval g 1 (uIcc (0 : ℝ) 1) 0 1 = F t x + J.space t x (y-x) := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, taylorWithinEval_succ, taylor_within_zero_eval,
      iteratedDerivWithin_one, hd]
    dsimp [g]
    rw [J.line_deriv t x (y-x) 0 (by simpa using ht x hx)]
    simp
  rw [hp, show g = (fun s : ℝ => F t (x + s • (y-x))) from rfl,
    J.line_second_deriv hU t x (y-x) s (ht _ (hseg s ⟨hs'.1.le, hs'.2.le⟩))] at he
  refine ⟨s, hs', ?_⟩
  dsimp [g] at he
  simp only [one_smul, add_sub_cancel, sub_zero, one_pow, mul_one] at he
  linarith only [he]

set_option backward.isDefEq.respectTransparency false in
/-- The space Taylor estimate is uniform in time; only spatial convexity is used. -/
lemma spatialRemainder_uniform (hU : IsOpen U) (A : Set ℝ) (K : Set E)
    (hAK : A ×ˢ K ⊆ U)
    (hA : IsCompact A) (hK : IsCompact K) (hconv : Convex ℝ K)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ A, ∀ x ∈ K, ∀ y ∈ K, dist x y < δ →
      ‖J.spatialRemainder t x y‖ ≤ ε * ‖y - x‖ ^ 2 := by
  have hu : UniformContinuousOn (Function.uncurry J.hessian) (A ×ˢ K) :=
    (hA.prod hK).uniformContinuousOn_of_continuous (J.continuous_hessian.mono hAK)
  obtain ⟨δ, hδ, hm⟩ := (Metric.uniformContinuousOn_iff (f := Function.uncurry J.hessian)).mp hu (2 * ε) (by positivity)
  refine ⟨δ, hδ, ?_⟩
  intro t ht x hx y hy hxy
  obtain ⟨s, hs, he⟩ := J.spatial_second_order_mean hU K hconv t
    (fun z hz => hAK ⟨ht,hz⟩) x y hx hy
  let z := x + s • (y - x)
  have hz : z ∈ K := by
    have hz' := hconv hx hy (sub_nonneg.mpr hs.2.le) hs.1.le (sub_add_cancel 1 s)
    convert hz' using 1; module
  have hzx : dist z x < δ := by
    rw [dist_eq_norm]
    have hz' : z - x = s • (y - x) := by dsimp [z]; abel
    rw [hz', norm_smul, Real.norm_eq_abs, abs_of_pos hs.1]
    calc
      s * ‖y - x‖ ≤ ‖y - x‖ := mul_le_of_le_one_left (norm_nonneg _) hs.2.le
      _ < δ := by simpa only [dist_eq_norm, norm_sub_rev] using hxy
  have hmod : ‖J.hessian t z - J.hessian t x‖ ≤ 2 * ε := by
    have hm' := hm (t, z) ⟨ht, hz⟩ (t, x) ⟨ht, hx⟩ (by simpa using hzx)
    change dist (J.hessian t z) (J.hessian t x) < 2 * ε at hm'
    rw [dist_eq_norm (J.hessian t z) (J.hessian t x)] at hm'
    exact hm'.le
  have hr : J.spatialRemainder t x y = (1 / 2 : ℝ) *
      (J.hessian t z - J.hessian t x) (y - x) (y - x) := by
    dsimp only [spatialRemainder]
    rw [he]
    simp only [sub_apply]
    ring
  rw [hr, norm_mul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc
    _ ≤ (1 / 2 : ℝ) * (‖J.hessian t z - J.hessian t x‖ * ‖y - x‖ * ‖y - x‖) := by
      gcongr
      exact ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)))
    _ ≤ (1 / 2 : ℝ) * (2 * ε * ‖y - x‖ * ‖y - x‖) := by gcongr
    _ = _ := by ring

noncomputable def timeRemainder (s t : ℝ) (x y : E) : ℝ :=
  F t y - F s y - J.time s x * (t - s)

set_option backward.isDefEq.respectTransparency false in
lemma timeRemainder_bound (s t : ℝ) (x y : E) (hst : s ≤ t) (ε : ℝ)
    (hline : ∀ r ∈ Icc s t, (r,y) ∈ U)
    (hmod : ∀ r ∈ Icc s t, ‖J.time r y - J.time s x‖ ≤ ε) :
    ‖J.timeRemainder s t x y‖ ≤ ε * (t - s) := by
  have hd (r : ℝ) (hr : r ∈ Icc s t) : HasDerivAt (fun r => F r y - J.time s x * r)
      (J.time r y - J.time s x) r :=
    by
      convert (J.hasDerivAt_time r y (hline r hr)).sub ((hasDerivAt_id r).const_mul (J.time s x)) using 1
      · ext r; rfl
      · simp only [mul_one]
  have hb := (convex_Icc s t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r hr => (hd r hr).hasDerivWithinAt) hmod (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst)
  convert hb using 1
  · congr 1
    dsimp only [timeRemainder]
    ring
  · rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)]

/-- Uniform first-order time error with simultaneous small spatial increments. -/
lemma timeRemainder_uniform (A : Set ℝ) (K : Set E)
    (hAK : A ×ˢ K ⊆ U)
    (hA : IsCompact A) (hK : IsCompact K) (hconv : Convex ℝ A)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ A, ∀ t ∈ A, ∀ x ∈ K, ∀ y ∈ K,
      s ≤ t → dist s t < δ → dist x y < δ →
        ‖J.timeRemainder s t x y‖ ≤ ε * (t - s) := by
  have hu : UniformContinuousOn (Function.uncurry J.time) (A ×ˢ K) :=
    (hA.prod hK).uniformContinuousOn_of_continuous (J.continuous_time.mono hAK)
  obtain ⟨δ, hδ, hm⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  refine ⟨δ, hδ, ?_⟩
  intro s hs t ht x hx y hy hst hdt hdxy
  apply J.timeRemainder_bound s t x y hst ε
  · intro r hr
    exact hAK ⟨hconv.ordConnected.out hs ht hr, hy⟩
  intro r hr
  have hrA : r ∈ A := (hconv.ordConnected.out hs ht hr)
  have hdr : dist r s < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.1)]
    have hh : t - s < δ := by simpa [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hst)] using hdt
    linarith [hr.2]
  have hm' := hm (r, y) ⟨hrA, hy⟩ (s, x) ⟨hs, hx⟩ (by
    simpa only [Prod.dist_eq, max_lt_iff, dist_comm y x] using And.intro hdr hdxy)
  exact (show ‖J.time r y - J.time s x‖ < ε by simpa [dist_eq_norm] using hm').le

/-- The increment is split at (s,y), avoiding all mixed derivatives. -/
lemma increment_split (s t : ℝ) (x y : E) :
    F t y - F s x = J.time s x * (t - s) + J.space s x (y - x) +
      (1 / 2 : ℝ) * J.hessian s x (y - x) (y - x) +
        (J.timeRemainder s t x y + J.spatialRemainder s x y) := by
  dsimp only [timeRemainder, spatialRemainder]
  ring

end C12JetsOn
end InterlacingDiffusions.Analysis
