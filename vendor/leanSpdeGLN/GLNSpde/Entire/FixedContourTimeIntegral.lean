import GLNSpde.Draft.Processes
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-! Compact-rectangle time Fubini for single and double fixed-circle
integrals in the contour extraction of Proposition 1.8. -/

noncomputable section

open Complex Filter MeasureTheory Metric Set
open scoped NNReal Topology

namespace GLNSpde
open Draft

private theorem continuous_circleTangent_fixed (c : ℂ) (r : ℝ) :
    Continuous (deriv (circleMap c r)) := by
  rw [show deriv (circleMap c r) = fun θ => circleMap 0 r θ * I
    from funext (deriv_circleMap c r)]
  exact (continuous_circleMap 0 r).mul continuous_const

private theorem continuousOn_fixedCircleIntegral {α : Type*} [TopologicalSpace α]
    {A : Set α} {c : ℂ} {r : ℝ} (hr : 0 ≤ r) {D : α → ℂ → ℂ}
    (hD : ContinuousOn (Function.uncurry D) (A ×ˢ sphere c r)) :
    ContinuousOn (fun a => circleIntegral (D a) c r) A := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hLift : Continuous (fun v : A × ℝ => D v.1 (circleMap c r v.2)) := by
    let L (v : A × ℝ) : α × ℂ := (v.1.val, circleMap c r v.2)
    exact hD.comp_continuous (f := L)
      ((continuous_subtype_val.comp continuous_fst).prodMk
        ((continuous_circleMap c r).comp continuous_snd))
      (fun v => ⟨v.1.prop, circleMap_mem_sphere c hr v.2⟩)
  change Continuous (fun a : A => circleIntegral (D a) c r)
  simp only [circleIntegral, smul_eq_mul]
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
  · exact ((continuous_circleTangent_fixed c r).comp continuous_snd).mul hLift
  · exact continuous_const

theorem continuousOn_fixedTimeIntegral {α : Type*} [TopologicalSpace α]
    {A : Set α} {a b : ℝ} (hab : a ≤ b) {D : α → ℝ → ℂ}
    (hD : ContinuousOn (Function.uncurry D) (A ×ˢ Icc a b)) :
    ContinuousOn (fun x => ∫ q in a..b, D x q) A := by
  let clamp (q : ℝ) := max a (min q b)
  have hClamp : Continuous clamp := continuous_const.max (continuous_id.min continuous_const)
  have hM (q : ℝ) : clamp q ∈ Icc a b :=
    ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  have hLift : Continuous (fun v : A × ℝ => D v.1 (clamp v.2)) := by
    let L (v : A × ℝ) : α × ℝ := (v.1.val, clamp v.2)
    exact hD.comp_continuous (f := L)
      ((continuous_subtype_val.comp continuous_fst).prodMk (hClamp.comp continuous_snd))
      (fun v => ⟨v.1.prop, hM v.2⟩)
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun x : A => ∫ q in a..b, D x q)
  have hCont : Continuous (fun x : A => ∫ q in a..b, D x (clamp q)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hLift continuous_const
  apply hCont.congr
  intro x
  apply intervalIntegral.integral_congr
  intro q hq
  rw [uIcc_of_le hab] at hq
  simp [clamp, min_eq_left hq.2, max_eq_right hq.1]

theorem fixedCircleIntegral_timeIntegral {a b : ℝ} (hab : a ≤ b)
    {c : ℂ} {r : ℝ} (hr : 0 ≤ r) {D : ℝ → ℂ → ℂ}
    (hD : ContinuousOn (Function.uncurry D) (Icc a b ×ˢ sphere c r)) :
    (∮ z in C(c,r), ∫ q in a..b, D q z) =
      ∫ q in a..b, ∮ z in C(c,r), D q z := by
  let G (θ q : ℝ) := deriv (circleMap c r) θ * D q (circleMap c r θ)
  have hG : ContinuousOn (Function.uncurry G) (Icc 0 (2 * Real.pi) ×ˢ Icc a b) := by
    apply (((continuous_circleTangent_fixed c r).comp continuous_fst).continuousOn).mul
    exact hD.comp (continuous_snd.prodMk ((continuous_circleMap c r).comp continuous_fst)).continuousOn
      (fun v hv => ⟨hv.2, circleMap_mem_sphere c hr v.1⟩)
  have hInt : Integrable (Function.uncurry G)
      ((volume.restrict (Ioc 0 (2 * Real.pi))).prod (volume.restrict (Ioc a b))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod, ← IntegrableOn]
    exact (hG.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  simp only [circleIntegral, smul_eq_mul, intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le Real.two_pi_pos.le]
  simp only [← integral_const_mul]
  exact integral_integral_swap hInt

theorem fixedDoubleCircleIntegral_timeIntegral {a b : ℝ} (hab : a ≤ b)
    {c d : ℂ} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) {D : ℝ → ℂ → ℂ → ℂ}
    (hD : ContinuousOn (fun q : ℝ × (ℂ × ℂ) => D q.1 q.2.1 q.2.2)
      (Icc a b ×ˢ (sphere c r ×ˢ sphere d s))) :
    (∮ z in C(c,r), ∮ w in C(d,s), ∫ q in a..b, D q z w) =
      ∫ q in a..b, ∮ z in C(c,r), ∮ w in C(d,s), D q z w := by
  have hInner : ContinuousOn (fun q : ℝ × ℂ => circleIntegral (D q.1 q.2) d s)
      (Icc a b ×ˢ sphere c r) := by
    apply continuousOn_fixedCircleIntegral hs
    exact hD.comp (((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).continuousOn)
      (fun _ h => ⟨h.1.1, h.1.2, h.2⟩)
  rw [← fixedCircleIntegral_timeIntegral hab hr (D := fun q z => circleIntegral (D q z) d s) hInner]
  apply circleIntegral.integral_congr hr
  intro z hz
  exact fixedCircleIntegral_timeIntegral hab hs (D := fun q w => D q z w)
    (hD.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).continuousOn
      (fun _ h => ⟨h.1, hz, h.2⟩))

theorem hpFixedContour_time_mem {a b : Time} {q : ℝ}
    (h : q ∈ Icc (a : ℝ) (b : ℝ)) : q.toNNReal ∈ Icc a b := by
  exact ⟨by exact_mod_cast h.1.trans_eq (Real.coe_toNNReal _ (NNReal.coe_nonneg a |>.trans h.1)).symm,
    by exact_mod_cast (Real.coe_toNNReal _ (NNReal.coe_nonneg a |>.trans h.1)).trans_le h.2⟩

end GLNSpde
