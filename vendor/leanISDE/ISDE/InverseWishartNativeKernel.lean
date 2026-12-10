import InverseWishart.LaguerreHardEdge
import InverseWishart.CorrelationLimit
import ISDE.InverseBesselDilation
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! Exact companion kernel adapters and local bounds for inverse-Bessel kernels.

The companion inverse-Wishart law has reciprocal scale eight. The diagonal
comparison uses the proved compact-uniform hard-edge limit, so it matches the
receiving derivative definition without a separately assumed identity. -/

open Filter Set
open scoped Topology

set_option maxHeartbeats 800000

namespace ISDE

private abbrev NativePositivePair := InverseWishart.Positive × InverseWishart.Positive

theorem continuous_nativeInverseBesselKernel (η : ℝ) (hη : -1 < η) :
    Continuous (fun p : NativePositivePair => InverseWishart.inverseBesselKernel η p.1 p.2) := by
  let : LocallyCompactSpace InverseWishart.Positive :=
    (isOpen_Ioi : IsOpen (Ioi (0 : ℝ))).locallyCompactSpace
  have h : TendstoLocallyUniformlyOn
      (fun N (p : NativePositivePair) => InverseWishart.Draft.scaledInverseLaguerreKernel η N p.1 p.2)
      (fun p : NativePositivePair => InverseWishart.inverseBesselKernel η p.1 p.2) atTop univ := by
    apply (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mpr
    exact fun K _ hK =>
      InverseWishart.inverseLaguerreKernelLimit_of_hardEdge InverseWishart.laguerreHardEdgeLimit η hη K hK
  exact continuousOn_univ.mp (h.continuousOn (Eventually.frequently
    (Eventually.of_forall fun N => (InverseWishart.continuous_scaledInverseLaguerreKernel η hη N).continuousOn)))

theorem continuous_nativeBesselKernel (η : ℝ) (hη : -1 < η) :
    Continuous (fun p : NativePositivePair => InverseWishart.besselKernel η p.1 p.2) := by
  let f (p : InverseWishart.Positive) : InverseWishart.Positive := InverseWishart.reciprocalEight p
  have hf : Continuous f := (continuous_const.div continuous_subtype_val
    (fun p : InverseWishart.Positive => p.property.ne')).subtype_mk (fun x => (f x).property)
  have hJ : Continuous (fun p : NativePositivePair => 8 / (p.1.val * p.2.val)) :=
    continuous_const.div ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd))
      (fun p => mul_ne_zero p.1.property.ne' p.2.property.ne')
  have hP : Continuous (fun p : NativePositivePair => (f p.1, f p.2)) :=
    (hf.comp continuous_fst).prodMk (hf.comp continuous_snd)
  have hc := hJ.mul ((continuous_nativeInverseBesselKernel η hη).comp hP)
  apply hc.congr
  intro p
  show (8 / (p.1.val * p.2.val)) * InverseWishart.inverseBesselKernel η
    (InverseWishart.reciprocalEight p.1) (InverseWishart.reciprocalEight p.2) = _
  have hf₁ (x : InverseWishart.Positive) : InverseWishart.reciprocalEight
      (InverseWishart.reciprocalEight x) = x := by
    apply Subtype.ext
    change 8 / (8 / x.val) = x.val
    field_simp [(show 0 < x.val from x.property).ne']
  rw [InverseWishart.inverseBesselKernel, hf₁, hf₁]
  change (8 / (p.1.val * p.2.val)) * (8 / ((8 / p.1.val) * (8 / p.2.val)) *
    InverseWishart.besselKernel η p.1 p.2) = _
  field_simp [(show 0 < p.1.val from p.1.property).ne', (show 0 < p.2.val from p.2.property).ne']

theorem nativeBesselKernel_eq_besselKernel (η : ℝ) (hη : -1 < η) (x y : InverseWishart.Positive) :
    InverseWishart.besselKernel η x y = ISDE.besselKernel η x.val y.val := by
  classical
  by_cases hxy : x = y
  · subst y
    let g (u : ℝ) :=
      if hu : 0 < u then 2 * InverseWishart.besselKernel η ⟨u, hu⟩ x else 0
    have hg : ContinuousAt g x.val := by
      apply ContinuousWithinAt.continuousAt _ (Ioi_mem_nhds x.property)
      rw [continuousWithinAt_iff_continuousAt_domRestrict g x.property]
      have hfun : (Ioi (0 : ℝ)).domRestrict g =
          (fun u : InverseWishart.Positive => 2 * InverseWishart.besselKernel η u x) := by
        funext u
        change (if hu : 0 < u.val then 2 * InverseWishart.besselKernel η ⟨u.val, hu⟩ x else 0) = _
        have hu : 0 < u.val := u.property
        exact dite_eq_left hu
      rw [hfun]
      exact (continuous_const.mul
        ((continuous_nativeBesselKernel η hη).comp (continuous_id.prodMk continuous_const))).continuousAt
    have hdiag : g x.val = 2 * InverseWishart.besselKernel η x x := dite_eq_left x.property
    have hder : HasDerivAt (fun u => ISDE.besselNumerator η u x.val)
        (2 * InverseWishart.besselKernel η x x) x.val := by
      rw [hasDerivAt_iff_tendsto_slope]
      apply (hdiag ▸ hg.tendsto.mono_left nhdsWithin_le_nhds).congr'
      have hpos : ∀ᶠ u in 𝓝[≠] x.val, 0 < u :=
        (eventually_gt_nhds x.property).filter_mono nhdsWithin_le_nhds
      have hne : ∀ᶠ u in 𝓝[≠] x.val, u ≠ x.val :=
        eventually_nhdsWithin_of_forall (fun u hu => hu)
      filter_upwards [hpos, hne] with u hu hux
      dsimp only [g]
      rw [dite_eq_left hu, InverseWishart.besselKernel,
        ite_eq_right (show (⟨u, hu⟩ : InverseWishart.Positive) ≠ x from
          fun he => hux (congrArg Subtype.val he)), slope_def_field]
      change 2 * (ISDE.besselNumerator η u x.val / (2 * (u-x.val))) =
        (ISDE.besselNumerator η u x.val - ISDE.besselNumerator η x.val x.val) /
          (u-x.val)
      rw [show ISDE.besselNumerator η x.val x.val = 0 by simp [ISDE.besselNumerator]]
      simp only [sub_zero]
      field_simp [sub_ne_zero.mpr hux]
    rw [ISDE.besselKernel, ite_eq_left rfl, hder.deriv]
    ring
  · have hne : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
    rw [InverseWishart.besselKernel, ite_eq_right hxy, ISDE.besselKernel, ite_eq_right hne]
    rfl

theorem nativeInverseBesselKernel_eq_scaleEight (η : ℝ) (hη : -1 < η) (x y : InverseWishart.Positive) :
    InverseWishart.inverseBesselKernel η x y = ISDE.inverseBesselKernelAt 8 η x.val y.val := by
  unfold InverseWishart.inverseBesselKernel ISDE.inverseBesselKernelAt
  rw [nativeBesselKernel_eq_besselKernel η hη]
  rfl

/-- At every positive reciprocal scale, the receiving inverse-Bessel kernel
is jointly continuous, including its removable diagonal, on positive arguments. -/
theorem continuous_inverseBesselKernelAt (c η : ℝ) (hc : 0 < c) (hη : -1 < η) :
    Continuous (fun p : InverseWishart.Positive × InverseWishart.Positive =>
      inverseBesselKernelAt c η p.1.val p.2.val) := by
  let R (x : InverseWishart.Positive) : InverseWishart.Positive :=
    ⟨c / x.val, div_pos hc x.property⟩
  have hR : Continuous R :=
    (continuous_const.div continuous_subtype_val
      (fun x : InverseWishart.Positive => x.property.ne')).subtype_mk _
  have hpair : Continuous (fun p : NativePositivePair => (R p.1, R p.2)) :=
    (hR.comp continuous_fst).prodMk (hR.comp continuous_snd)
  have hJ : Continuous (fun p : NativePositivePair => c / (p.1.val * p.2.val)) :=
    continuous_const.div ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd))
      (fun p => mul_ne_zero p.1.property.ne' p.2.property.ne')
  apply (hJ.mul ((continuous_nativeBesselKernel η hη).comp hpair)).congr
  intro p
  change c / (p.1.val * p.2.val) * InverseWishart.besselKernel η (R p.1) (R p.2) = _
  rw [nativeBesselKernel_eq_besselKernel η hη]
  rfl

/-- The scale-explicit kernel is jointly continuous on the positive quadrant. -/
theorem continuousOn_inverseBesselKernelAt (c η : ℝ) (hc : 0 < c) (hη : -1 < η) :
    ContinuousOn (fun p : ℝ × ℝ => inverseBesselKernelAt c η p.1 p.2)
      {p | 0 < p.1 ∧ 0 < p.2} := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  let R (p : {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}) : NativePositivePair :=
    (⟨p.val.1, p.property.1⟩, ⟨p.val.2, p.property.2⟩)
  have hR : Continuous R :=
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  exact (continuous_inverseBesselKernelAt c η hc hη).comp hR

/-- Every positive compact window has a finite bound for the absolute kernel,
with no separate bound or diagonal-regularity premise. -/
theorem exists_bound_inverseBesselKernelAt_of_isCompact (c η : ℝ)
    (hc : 0 < c) (hη : -1 < η) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hpos : K ⊆ {p | 0 < p.1 ∧ 0 < p.2}) :
    ∃ B : ℝ, ∀ p ∈ K, |inverseBesselKernelAt c η p.1 p.2| ≤ B := by
  simpa only [Real.norm_eq_abs] using hK.exists_bound_of_continuousOn
    ((continuousOn_inverseBesselKernelAt c η hc hη).mono hpos)

/-- In particular, the diagonal and off-diagonal values share one finite
bound on every closed interval bounded away from zero. -/
theorem exists_bound_inverseBesselKernelAt_Icc (c η a b : ℝ)
    (hc : 0 < c) (hη : -1 < η) (ha : 0 < a) :
    ∃ B : ℝ, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      |inverseBesselKernelAt c η x y| ≤ B := by
  obtain ⟨B, hB⟩ := exists_bound_inverseBesselKernelAt_of_isCompact c η hc hη
    (isCompact_Icc.prod isCompact_Icc) (show Icc a b ×ˢ Icc a b ⊆
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} from fun p hp =>
        ⟨ha.trans_le hp.1.1, ha.trans_le hp.2.1⟩)
  exact ⟨B, fun x hx y hy => hB (x,y) ⟨hx,hy⟩⟩

end ISDE
