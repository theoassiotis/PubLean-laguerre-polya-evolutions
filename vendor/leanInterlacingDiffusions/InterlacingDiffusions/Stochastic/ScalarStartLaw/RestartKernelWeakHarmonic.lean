module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelEllipticTest
public import InterlacingDiffusions.Analysis.C12Cutoff

/-! A continuous function weakly annihilating the interior scalar generator
is locally affine in the source scale coordinate. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology Interval

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

set_option maxHeartbeats 850000 in
/-- Weak harmonicity for globally C² interior compact tests forces a
continuous function to be locally affine in the source scale coordinate. -/
theorem eventuallyEq_affine_scale_of_weak_harmonic
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k)
    {H : ℝ → ℝ} (hH : ContinuousOn H I)
    (hWeak : ∀ f : ℝ → ℝ, ContDiff ℝ 2 f → HasCompactSupport f → tsupport f ⊆ I →
      (∫ x, H x * scalarDiffusionGenerator a b f x ∂scalarSpeedMeasure a b I c k) = 0)
    {x : ℝ} (hx : x ∈ I) :
    ∃ A B : ℝ, H =ᶠ[𝓝 x] (fun y => A + B * scalarScalePrimitive a b c k y) := by
  obtain ⟨L,U,hxLU,hLU⟩ := mem_nhds_iff_exists_Ioo_subset.mp (R.isOpen.mem_nhds hx)
  obtain ⟨l,hlL,hlx⟩ := exists_between hxLU.1
  obtain ⟨r,hxr,hrU⟩ := exists_between hxLU.2
  have hl : l ∈ I := hLU ⟨hlL,(hlx.trans hxLU.2)⟩
  have hr : r ∈ I := hLU ⟨hxLU.1.trans hxr,hrU⟩
  have hlr : l < r := hlx.trans hxr
  have hJ : Icc l r ⊆ I := R.ordConnected.out hl hr
  obtain ⟨χ,hχ,_hχK,hχS,hχB,V,hV,hxV,hVJ,hχV⟩ := InterlacingDiffusions.Analysis.exists_smooth_compact_plateau
    (U := Ioo l r) (K := {x}) isOpen_Ioo isCompact_singleton
    (singleton_subset_iff.mpr ⟨hlx,hxr⟩)
  have hxv : x ∈ V := hxV (mem_singleton x)
  let p := scalarRelativeScale a b c k l
  let m := scalarSpeedDensity a b c k
  let w (y : ℝ) := m y * χ y
  let M (f : ℝ → ℝ) := ∫ y in l..r, w y * f y
  have hw : ContinuousOn w (Icc l r) := ((R.speedDensity_continuousOn hc hk).mono hJ).mul hχ.continuous.continuousOn
  have hpc : ContinuousOn p (Icc l r) := (R.relativeScale_continuousOn hc).mono hJ
  have hHC : ContinuousOn H (Icc l r) := hH.mono hJ
  have hw0 (y : ℝ) (hy : y ∈ Icc l r) : 0 ≤ w y :=
    mul_nonneg (R.speedDensity_pos hk (hJ hy)).le (hχB (mem_range_self y)).1
  have hwPos (y : ℝ) (hy : y ∈ V) : 0 < w y := by
    change 0 < m y * χ y
    rw [hχV hy,mul_one]
    exact R.speedDensity_pos hk (hJ (Ioo_subset_Icc_self (hVJ hy)))
  have hMpos {f : ℝ → ℝ} (hf : ContinuousOn f (Icc l r))
      (hf0 : ∀ y ∈ Icc l r, 0 ≤ f y)
      {y : ℝ} (hy : y ∈ V) (hfy : 0 < f y) : 0 < M f := by
    exact intervalIntegral.integral_pos hlr (hw.mul hf)
      (fun z hz => mul_nonneg (hw0 z (Ioc_subset_Icc_self hz)) (hf0 z (Ioc_subset_Icc_self hz)))
      ⟨y, Ioo_subset_Icc_self (hVJ hy), mul_pos (hwPos y hy) hfy⟩
  have hMposOne : 0 < M (fun _ => 1) := hMpos continuousOn_const (fun _ _ => zero_le_one) hxv zero_lt_one
  have hMi {f : ℝ → ℝ} (hf : ContinuousOn f (Icc l r)) :
      IntervalIntegrable (fun y => w y * f y) volume l r := (hw.mul hf).intervalIntegrable_of_Icc hlr.le
  have hMadd {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc l r)) (hg : ContinuousOn g (Icc l r)) :
      M (fun y => f y+g y) = M f+M g := by
    unfold M
    simp only [mul_add]
    exact intervalIntegral.integral_add (hMi hf) (hMi hg)
  have hMsub {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc l r)) (hg : ContinuousOn g (Icc l r)) :
      M (fun y => f y-g y) = M f-M g := by
    unfold M
    simp only [mul_sub]
    exact intervalIntegral.integral_sub (hMi hf) (hMi hg)
  have hMsmul (d : ℝ) (f : ℝ → ℝ) : M (fun y => d*f y) = d*M f := by
    unfold M
    simp only [mul_left_comm (w _), intervalIntegral.integral_const_mul]
  have hMconst (d : ℝ) : M (fun _ => d) = d * M (fun _ => 1) := by
    simpa only [mul_one] using hMsmul d (fun _ => 1)
  let d := M p / M (fun _ => 1)
  let p₀ (y : ℝ) := p y-d
  have hp₀ : ContinuousOn p₀ (Icc l r) := hpc.sub continuousOn_const
  have hMp₀ : M p₀ = 0 := by
    change M (fun y => p y-d) = 0
    rw [hMsub hpc continuousOn_const,hMconst]
    simp only [div_mul_cancel₀ _ hMposOne.ne',sub_self]
  have hMvar : 0 < M (fun y => (p₀ y)^2) := by
    obtain ⟨l',u',hx',hV'⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hV.mem_nhds hxv)
    obtain ⟨y,hxy,hyu⟩ := exists_between hx'.2
    have hyv : y ∈ V := hV' ⟨hx'.1.trans hxy,hyu⟩
    have hyI := hJ (Ioo_subset_Icc_self (hVJ hyv))
    have hpy : p x < p y := R.relativeScale_strictMonoOn hc hk hx hyI hxy
    by_cases hpx : p₀ x = 0
    · have hpy0 : p₀ y ≠ 0 := by
        dsimp [p₀] at hpx ⊢
        linarith only [hpx,hpy]
      exact hMpos (hp₀.pow 2) (fun _ _ => sq_nonneg _) hyv (sq_pos_of_ne_zero hpy0)
    · exact hMpos (hp₀.pow 2) (fun _ _ => sq_nonneg _) hxv (sq_pos_of_ne_zero hpx)
  let A := M H / M (fun _ => 1)
  let B := M (fun y => p₀ y * H y) / M (fun y => (p₀ y)^2)
  let D (y : ℝ) := H y-A-B*p₀ y
  have hDc : ContinuousOn D (Icc l r) := (hHC.sub continuousOn_const).sub (hp₀.const_mul B)
  have hMc : M D = 0 := by
    change M (fun y => H y-A-B*p₀ y) = 0
    have h := hMsub (hHC.sub (continuousOn_const (c := A))) (hp₀.const_mul B)
    simp only [Pi.sub_apply] at h
    rw [h]
    change M (fun y => H y-A) - M (fun y => B*p₀ y) = 0
    rw [hMsub hHC continuousOn_const,hMconst,hMsmul,hMp₀,mul_zero,sub_zero]
    simp only [div_mul_cancel₀ _ hMposOne.ne',sub_self]
  have hMpc : M (fun y => p₀ y * D y) = 0 := by
    have he : (fun y => p₀ y * D y) =
        fun y => (p₀ y * H y - A * p₀ y) - B*(p₀ y)^2 := by funext y; dsimp [D]; ring
    have h₁ := hMsub ((hp₀.mul hHC).sub (hp₀.const_mul A)) ((hp₀.pow 2).const_mul B)
    have h₂ := hMsub (hp₀.mul hHC) (hp₀.const_mul A)
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply] at h₁ h₂
    rw [he,h₁]
    change M (fun y => p₀ y*H y-A*p₀ y) - M (fun y => B*(p₀ y)^2) = 0
    rw [h₂,hMsmul,hMsmul,hMp₀,mul_zero,sub_zero]
    rw [show B * M (fun y => (p₀ y)^2) = M (fun y => p₀ y*H y) from div_mul_cancel₀ _ hMvar.ne']
    exact sub_self _
  have hMpc' : M (fun y => p y * D y) = 0 := by
    have he : (fun y => p y * D y) = fun y => p₀ y * D y + d * D y := by funext y; dsimp [p₀]; ring
    have h := hMadd (hp₀.mul hDc) (hDc.const_mul d)
    simp only [Pi.mul_apply] at h
    rw [he,h]
    change M (fun y => p₀ y*D y) + M (fun y => d*D y) = 0
    rw [hMpc,hMsmul,hMc,mul_zero,add_zero]
  let q (y : ℝ) := χ y * D y
  have hqS : Function.support q ⊆ Ioo l r := by
    intro y hy
    apply hχS (subset_tsupport χ _)
    intro h
    exact hy (by simp [q,h])
  have hqC : ContinuousOn q I := hχ.continuous.continuousOn.mul
    ((hH.sub continuousOn_const).sub (((R.relativeScale_continuousOn (l := l) hc).sub
      continuousOn_const).const_mul B))
  have hMoment : scalarSpeedIntegral a b c k l q r = 0 := by
    convert hMc using 1
    unfold scalarSpeedIntegral M
    apply intervalIntegral.integral_congr
    intro y _
    dsimp only [m,w,q]
    ring
  have hMomentP : scalarSpeedIntegral a b c k l (fun y => p y * q y) r = 0 := by
    convert hMpc' using 1
    unfold scalarSpeedIntegral M
    apply intervalIntegral.integral_congr
    intro y _
    dsimp only [m,w,q]
    ring
  obtain ⟨f,hf,hfK,hfS,hL⟩ := exists_compactSupport_scalarPoisson_of_zero_moments R hc hk hl hr
    hqC hqS hMoment hMomentP
  have hZero := hWeak f hf hfK (hfS.trans hJ)
  have hTestSupport : Function.support (fun y => H y * scalarDiffusionGenerator a b f y) ⊆ Icc l r := by
    obtain ⟨_,_,hS⟩ := scalarGenerator_continuous_compactSupport R hf hfK (hfS.trans hJ)
    intro y hy
    apply hfS (hS (subset_tsupport _ _))
    intro h
    apply hy
    change H y * scalarDiffusionGenerator a b f y = 0
    rw [h,mul_zero]
  rw [integral_scalarSpeedMeasure_eq_interval R hc hk hl hr hlr.le hTestSupport] at hZero
  have hHD : M (fun y => H y * D y) = 0 := by
    rw [← hZero]
    unfold M
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hlr.le] at hy
    change w y * (H y * D y) = m y * (H y * scalarDiffusionGenerator a b f y)
    rw [hL y (hJ hy)]
    dsimp only [m,w,q]
    ring
  have hDzero : M (fun y => (D y)^2) = 0 := by
    have he : (fun y => H y * D y) = fun y => (D y)^2+A*D y+B*(p₀ y * D y) := by
      funext y
      dsimp [D]
      ring
    have h₁ := hMadd ((hDc.pow 2).add (hDc.const_mul A)) ((hp₀.mul hDc).const_mul B)
    have h₂ := hMadd (hDc.pow 2) (hDc.const_mul A)
    simp only [Pi.add_apply,Pi.mul_apply,Pi.pow_apply] at h₁ h₂
    rw [he,h₁] at hHD
    change M (fun y => (D y)^2+A*D y) + M (fun y => B*(p₀ y*D y)) = 0 at hHD
    rw [h₂,hMsmul,hMsmul,hMc,hMpc,mul_zero,mul_zero,add_zero,add_zero] at hHD
    exact hHD
  have hEq (y : ℝ) (hy : y ∈ V) : D y = 0 := by
    by_contra hDy
    have hP := hMpos (hDc.pow 2) (fun _ _ => sq_nonneg _) hy (sq_pos_of_ne_zero hDy)
    change 0 < M (fun z => (D z)^2) at hP
    rw [hDzero] at hP
    exact (lt_irrefl 0) hP
  refine ⟨A-B*(scalarScalePrimitive a b c k l+d),B,?_⟩
  filter_upwards [hV.mem_nhds hxv] with y hy
  have he := hEq y hy
  dsimp [D,p₀,p,scalarRelativeScale] at he
  linarith only [he, show B * (scalarScalePrimitive a b c k y - scalarScalePrimitive a b c k l - d) =
    B*scalarScalePrimitive a b c k y - B*(scalarScalePrimitive a b c k l+d) by ring]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
