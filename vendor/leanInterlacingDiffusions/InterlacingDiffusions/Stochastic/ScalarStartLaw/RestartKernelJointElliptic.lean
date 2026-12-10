module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelCompactPrimitives

/-! Continuous scalar Poisson slices with continuous right-hand sides have
jointly continuous spatial derivatives on the interior. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology Interval

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

set_option maxHeartbeats 1000000 in
/-- Joint continuity of the value and a bounded classical scalar generator
implies joint continuity of both spatial derivatives on the open carrier. -/
theorem continuousOn_spatial_derivatives_of_scalarGenerator
    {a b : ℝ → ℝ} {I D : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k) {U W : ℝ → ℝ → ℝ}
    (hU : ContinuousOn (uncurry U) (D ×ˢ I)) (hW : ContinuousOn (uncurry W) (D ×ˢ I))
    (hC2 : ∀ t ∈ D, ContDiffOn ℝ 2 (U t) I)
    (hGen : ∀ t ∈ D, EqOn (scalarDiffusionGenerator a b (U t)) (W t) I)
    (C : ℝ) (hC : 0 ≤ C) (hB : ∀ t ∈ D, ∀ x ∈ I, ‖W t x‖ ≤ C) :
    ContinuousOn (fun p : ℝ × ℝ => deriv (U p.1) p.2) (D ×ˢ I) ∧
    ContinuousOn (fun p : ℝ × ℝ => deriv (deriv (U p.1)) p.2) (D ×ˢ I) := by
  have hFirst : ContinuousOn (fun p : ℝ × ℝ => deriv (U p.1) p.2) (D ×ˢ I) := by
    apply continuousOn_of_locally_continuousOn
    intro z hz
    obtain ⟨L,V,hzLV,hLV⟩ := mem_nhds_iff_exists_Ioo_subset.mp (R.isOpen.mem_nhds hz.2)
    obtain ⟨l,hlL,hlz⟩ := exists_between hzLV.1
    obtain ⟨r,hzr,hrV⟩ := exists_between hzLV.2
    have hl : l ∈ I := hLV ⟨hlL,hlz.trans hzLV.2⟩
    have hr : r ∈ I := hLV ⟨hzLV.1.trans hzr,hrV⟩
    have hlr : l < r := hlz.trans hzr
    let J := Icc l r
    let K := D ×ˢ J
    have hJ : J ⊆ I := R.ordConnected.out hl hr
    let m := scalarSpeedDensity a b c k
    let d := scalarScaleDensity a b c k
    let p := scalarRelativeScale a b c k l
    let A (t x : ℝ) := scalarSpeedIntegral a b c k l (W t) x
    let B (t x : ℝ) := scalarSpeedIntegral a b c k l (fun y => p y*W t y) x
    let G (t : ℝ) := scalarDirichletPotential a b c k l r (W t)
    let Q (t x : ℝ) := A t r - B t r / p r - A t x
    let C₀ (t : ℝ) := (U t r - U t l) / p r
    have hp : 0 < p r := R.relativeScale_pos hc hk hl hr hlr
    have hWF (t : ℝ) (ht : t ∈ D) : ContinuousOn (W t) I :=
      hW.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨ht,hx⟩)
    have hM : ContinuousOn m J := (R.speedDensity_continuousOn hc hk).mono hJ
    have hpC : ContinuousOn p J := (R.relativeScale_continuousOn hc).mono hJ
    have hMeasA : ContinuousOn (fun v : ℝ × ℝ => m v.2*W v.1 v.2) K :=
      (hM.comp continuous_snd.continuousOn (fun _ hv => hv.2)).mul
        (hW.mono (prod_mono (subset_refl _) hJ))
    have hMeasB : ContinuousOn (fun v : ℝ × ℝ => (m v.2*p v.2)*W v.1 v.2) K :=
      ((hM.mul hpC).comp continuous_snd.continuousOn (fun _ hv => hv.2)).mul
        (hW.mono (prod_mono (subset_refl _) hJ))
    obtain ⟨M,hM'⟩ := isCompact_Icc.exists_bound_of_continuousOn hM
    obtain ⟨N,hN'⟩ := isCompact_Icc.exists_bound_of_continuousOn (hM.mul hpC)
    have hAc : ContinuousOn (uncurry A) K := by
      apply continuousOn_intervalPrimitive_parameter (D := D) (l := l) (r := r)
        (f := fun t x => m x*W t x) hMeasA (max 0 M*C) (mul_nonneg (le_max_left _ _) hC)
      intro t ht x hx
      rw [norm_mul]
      exact mul_le_mul ((hM' x hx).trans (le_max_right _ _)) (hB t ht x (hJ hx)) (norm_nonneg _) (le_max_left _ _)
    have hBc : ContinuousOn (uncurry B) K := by
      have h := continuousOn_intervalPrimitive_parameter (D := D) (l := l) (r := r)
        (f := fun t x => (m x*p x)*W t x) hMeasB (max 0 N*C) (mul_nonneg (le_max_left _ _) hC)
        (fun t ht x hx => by
          rw [norm_mul]
          exact mul_le_mul ((hN' x hx).trans (le_max_right _ _)) (hB t ht x (hJ hx)) (norm_nonneg _) (le_max_left _ _))
      apply h.congr
      intro v _
      apply intervalIntegral.integral_congr
      intro y _
      dsimp [B,scalarSpeedIntegral,m]
      ring
    have hAt (y : ℝ) (hy : y ∈ J) : MapsTo (fun v : ℝ × ℝ => (v.1,y)) K K := fun _ hz => ⟨hz.1,hy⟩
    have hAtI (y : ℝ) (hy : y ∈ I) : MapsTo (fun v : ℝ × ℝ => (v.1,y)) K (D ×ˢ I) :=
      fun _ hz => ⟨hz.1,hy⟩
    have hMap (y : ℝ) : Continuous (fun v : ℝ × ℝ => (v.1,y)) := continuous_fst.prodMk continuous_const
    have hQ : ContinuousOn (uncurry Q) K :=
      ((hAc.comp (hMap r).continuousOn (hAt r ⟨hlr.le,le_rfl⟩)).sub
        ((hBc.comp (hMap r).continuousOn (hAt r ⟨hlr.le,le_rfl⟩)).div_const (p r))).sub hAc
    have hC₀ : ContinuousOn (fun v : ℝ × ℝ => C₀ v.1) K :=
      ((hU.comp (hMap r).continuousOn (hAtI r hr)).sub
        (hU.comp (hMap l).continuousOn (hAtI l hl))).div_const (p r)
    have hD : ContinuousOn (fun v : ℝ × ℝ => d v.2) K :=
      ((R.scaleDensity_continuousOn hc k).comp continuous_snd.continuousOn (fun _ hv => hJ hv.2))
    have heq (t : ℝ) (ht : t ∈ D) (x : ℝ) (hx : x ∈ J) :
        deriv (U t) x = d x*(C₀ t-Q t x) := by
      let flux (y : ℝ) := scalarScaleFlux a b c k (U t) y + scalarScaleFlux a b c k (G t) y
      have hG : ContDiffOn ℝ 2 (G t) I := R.dirichletPotential_contDiffOn (hWF t ht) hc hk hl
      have hGgen (y : ℝ) (hy : y ∈ I) : scalarDiffusionGenerator a b (G t) y = -W t y :=
        R.dirichletPotential_generator (hWF t ht) hc hk hl hy
      have hFluxDer (y : ℝ) (hy : y ∈ I) : HasDerivAt flux 0 y := by
        have h := (R.hasDerivAt_scaleFlux (hC2 t ht) hc hk hy).add (R.hasDerivAt_scaleFlux hG hc hk hy)
        rw [hGen t ht hy,hGgen y hy,mul_neg,add_neg_cancel] at h
        exact h
      have hFlux (y : ℝ) (hy : y ∈ J) : flux y = flux l := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun z hz => hFluxDer z (hJ (uIcc_subset_Icc ⟨le_rfl,hlr.le⟩ hy hz)))
          (intervalIntegrable_const (μ := volume) (c := (0 : ℝ)))
        exact sub_eq_zero.mp (by simpa only [intervalIntegral.integral_zero] using h.symm)
      have hSum (y : ℝ) (hy : y ∈ J) : deriv (U t) y + deriv (G t) y = d y*flux l := by
        have hd0 := (scalarScaleDensity_pos a b c hk y).ne'
        rw [← hFlux y hy]
        dsimp only [flux,scalarScaleFlux,d]
        field_simp
      have hDer (y : ℝ) (hy : y ∈ uIcc l r) :
          HasDerivAt (fun x => U t x + G t x) (d y*flux l) y := by
        rw [uIcc_of_le hlr.le] at hy
        have hy' := R.isOpen.mem_nhds (hJ hy)
        rw [← hSum y hy]
        exact ((hC2 t ht).contDiffAt hy').differentiableAt (by norm_num) |>.hasDerivAt.add
          ((hG.contDiffAt hy').differentiableAt (by norm_num)).hasDerivAt
      have hi : IntervalIntegrable (fun y => d y*flux l) volume l r :=
        (((R.scaleDensity_continuousOn hc k).mul continuousOn_const).mono hJ).intervalIntegrable_of_Icc hlr.le
      have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hDer hi
      have hBound := R.dirichletPotential_boundary hc hk hl hr hlr (W t)
      rw [show G t l = 0 from hBound.1, show G t r = 0 from hBound.2,add_zero,add_zero,
        intervalIntegral.integral_mul_const] at he
      have hS : (∫ y in l..r, d y) = p r := by
        unfold p d scalarRelativeScale scalarScalePrimitive
        have hcl : IntervalIntegrable (scalarScaleDensity a b c k) volume c l :=
          ((R.scaleDensity_continuousOn hc k).mono (R.ordConnected.uIcc_subset hc hl)).intervalIntegrable
        have hlr' : IntervalIntegrable (scalarScaleDensity a b c k) volume l r :=
          ((R.scaleDensity_continuousOn hc k).mono (R.ordConnected.uIcc_subset hl hr)).intervalIntegrable
        linarith only [intervalIntegral.integral_add_adjacent_intervals hcl hlr']
      rw [hS] at he
      have hFl : flux l = C₀ t := by
        apply (eq_div_iff hp.ne').mpr
        exact (mul_comm _ _).trans he
      have hd := (R.hasDerivAt_dirichletPotential (r := r) (hWF t ht) hc hk hl (hJ hx)).deriv
      have hd' : deriv (G t) x = d x*Q t x := hd
      have hs := hSum x hx
      rw [hd',hFl] at hs
      linarith only [hs,mul_sub (d x) (C₀ t) (Q t x)]
    have hOn : ContinuousOn (fun v : ℝ × ℝ => deriv (U v.1) v.2) K :=
      (hD.mul (hC₀.sub hQ)).congr (fun v hv => heq v.1 hv.1 v.2 hv.2)
    refine ⟨univ ×ˢ Ioo l r, isOpen_univ.prod isOpen_Ioo, ⟨mem_univ _,hlz,hzr⟩, ?_⟩
    exact hOn.mono (fun v hv => ⟨hv.1.1,Ioo_subset_Icc_self hv.2.2⟩)
  refine ⟨hFirst,?_⟩
  have hb : ContinuousOn (fun v : ℝ × ℝ => b v.2) (D ×ˢ I) :=
    R.drift.comp continuous_snd.continuousOn (fun _ hv => hv.2)
  have ha : ContinuousOn (fun v : ℝ × ℝ => a v.2) (D ×ˢ I) :=
    R.diffusion.continuousOn.comp continuous_snd.continuousOn (fun _ hv => hv.2)
  refine ((hW.sub (hb.mul hFirst)).div ha (fun _ hv => (R.positive _ hv.2).ne')).congr ?_
  intro v hv
  have he := hGen v.1 hv.1 hv.2
  unfold scalarDiffusionGenerator at he
  apply (eq_div_iff (R.positive _ hv.2).ne').mpr
  change deriv (deriv (U v.1)) v.2 * a v.2 = W v.1 v.2 - b v.2 * deriv (U v.1) v.2
  linarith only [he, mul_comm (deriv (deriv (U v.1)) v.2) (a v.2)]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
