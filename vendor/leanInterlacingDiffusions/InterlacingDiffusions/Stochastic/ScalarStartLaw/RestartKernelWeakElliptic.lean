module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelWeakHarmonic

/-! Local elliptic recovery of the classical generator of a time-averaged
actual lifetime-killed row. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped Topology Interval NNReal ENNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private theorem scalarGenerator_neg (a b f : ℝ → ℝ) (x : ℝ) :
    scalarDiffusionGenerator a b (fun y => -f y) x = -scalarDiffusionGenerator a b f x := by
  unfold scalarDiffusionGenerator
  rw [deriv.fun_neg',deriv.fun_neg]
  ring

private theorem scalarGenerator_add {a b : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    {u v : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u I) (hv : ContDiffOn ℝ 2 v I)
    {x : ℝ} (hx : x ∈ I) :
    scalarDiffusionGenerator a b (fun y => u y+v y) x =
      scalarDiffusionGenerator a b u x+scalarDiffusionGenerator a b v x := by
  have hD {y : ℝ} (hy : y ∈ I) (f : ℝ → ℝ) (hf : ContDiffOn ℝ 2 f I) : DifferentiableAt ℝ f y :=
    (hf.contDiffAt (hI.mem_nhds hy)).differentiableAt (by norm_num)
  have hDD (f : ℝ → ℝ) (hf : ContDiffOn ℝ 2 f I) : DifferentiableAt ℝ (deriv f) x := by
    have hd : ContDiffAt ℝ 1 (deriv f) x := (hf.contDiffAt (hI.mem_nhds hx)).derivWithin (by norm_num)
    exact hd.differentiableAt one_ne_zero
  have he : deriv (fun y => u y+v y) =ᶠ[𝓝 x] fun y => deriv u y+deriv v y := by
    filter_upwards [hI.mem_nhds hx] with y hy
    exact deriv_fun_add (hD hy u hu) (hD hy v hv)
  unfold scalarDiffusionGenerator
  rw [he.deriv_eq,deriv_fun_add (hDD u hu) (hDD v hv),he.self_of_nhds]
  ring

private theorem scalarGenerator_affine_scale {a b : ℝ → ℝ} {I : Set ℝ}
    (R : ScalarDiffusionRegularOn a b I) {c k : ℝ} (hc : c ∈ I) (hk : 0 < k)
    (A B : ℝ) {x : ℝ} (hx : x ∈ I) :
    scalarDiffusionGenerator a b (fun y => A+B*scalarScalePrimitive a b c k y) x = 0 := by
  let u (y : ℝ) := A+B*scalarScalePrimitive a b c k y
  have hu : ContDiffOn ℝ 2 u I := contDiffOn_const.add ((contDiffOn_const (c := B)).mul (R.scalePrimitive_contDiffOn hc k))
  have he : scalarScaleFlux a b c k u =ᶠ[𝓝 x] (fun _ => B) := by
    filter_upwards [R.isOpen.mem_nhds hx] with y hy
    have hd := ((R.hasDerivAt_scalePrimitive hc hy k).const_mul B).const_add A
    unfold scalarScaleFlux
    rw [show deriv u y = B*scalarScaleDensity a b c k y from hd.deriv]
    exact mul_div_cancel_right₀ _ (scalarScaleDensity_pos a b c hk y).ne'
  have h := (R.hasDerivAt_scaleFlux hu hc hk hx).deriv
  rw [he.deriv_eq,deriv_const] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (R.speedDensity_pos hk hx).ne'

set_option maxHeartbeats 1000000 in
/-- The weak scalar Poisson equation for continuous `u` and continuous
right-hand side recovers the classical `C²` solution in the source open
interval. The test support controls all uses of integration by parts. -/
theorem contDiffOn_of_weak_scalarGenerator
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k)
    {u w : ℝ → ℝ} (hu : ContinuousOn u I) (hw : ContinuousOn w I)
    (hWeak : ∀ f : ℝ → ℝ, ContDiff ℝ 2 f → HasCompactSupport f → tsupport f ⊆ I →
      (∫ x, u x * scalarDiffusionGenerator a b f x ∂scalarSpeedMeasure a b I c k) =
        ∫ x, w x * f x ∂scalarSpeedMeasure a b I c k) :
    ContDiffOn ℝ 2 u I ∧ EqOn (scalarDiffusionGenerator a b u) w I := by
  let G := scalarDirichletPotential a b c k c c w
  let v (x : ℝ) := -G x
  let H (x : ℝ) := u x-v x
  let m := scalarSpeedDensity a b c k
  let μ := scalarSpeedMeasure a b I c k
  have hv : ContDiffOn ℝ 2 v I := (R.dirichletPotential_contDiffOn hw hc hk hc).neg
  have hvW : EqOn (scalarDiffusionGenerator a b v) w I := by
    intro x hx
    dsimp only [v]
    rw [scalarGenerator_neg, R.dirichletPotential_generator hw hc hk hc hx,neg_neg]
  have hH : ContinuousOn H I := hu.sub hv.continuousOn
  obtain ⟨E⟩ := exists_scalarInteriorExhaustion R.isOpen R.ordConnected hc
  have hZero (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hK : HasCompactSupport f) (hKI : tsupport f ⊆ I) :
      (∫ x, H x * scalarDiffusionGenerator a b f x ∂μ) = 0 := by
    obtain ⟨n,hn⟩ := E.eventually_contains_compact hK hKI
    let l := E.lower n
    let r := E.upper n
    have hlr : l < r := (E.lower_initial n).trans (E.upper_initial n)
    have hJ : Icc l r ⊆ I := E.inside n
    have hl := hJ ⟨le_rfl,hlr.le⟩
    have hr := hJ ⟨hlr.le,le_rfl⟩
    have hS : tsupport f ⊆ Ioo l r := hn n le_rfl
    let Lf := scalarDiffusionGenerator a b f
    obtain ⟨hLf,_,hSup⟩ := scalarGenerator_continuous_compactSupport R hf hK hKI
    have hCont (q : ℝ → ℝ) (hq : ContinuousOn q I) :
        IntervalIntegrable (fun x => m x * (q x * Lf x)) volume l r :=
      (((R.speedDensity_continuousOn hc hk).mul (hq.mul hLf.continuousOn)).mono hJ).intervalIntegrable_of_Icc hlr.le
    have hFL (q : ℝ → ℝ) : (∫ x, q x * Lf x ∂μ) = ∫ x in l..r, m x * (q x * Lf x) := by
      apply integral_scalarSpeedMeasure_eq_interval R hc hk hl hr hlr.le
      intro x hx
      apply Ioo_subset_Icc_self
      apply hS (hSup (subset_tsupport _ _))
      intro h
      apply hx
      change q x * Lf x = 0
      rw [show Lf x = 0 from h,mul_zero]
    have hFR (q : ℝ → ℝ) : (∫ x, q x * f x ∂μ) = ∫ x in l..r, m x * (q x * f x) := by
      apply integral_scalarSpeedMeasure_eq_interval R hc hk hl hr hlr.le
      intro x hx
      apply Ioo_subset_Icc_self
      apply hS (subset_tsupport _ _)
      intro h
      apply hx
      change q x * f x = 0
      rw [h,mul_zero]
    have hzL : l ∉ tsupport f := fun h => (lt_irrefl l) (hS h).1
    have hzR : r ∉ tsupport f := fun h => (lt_irrefl r) (hS h).2
    have hPairing := R.integral_speed_poisson_symmetry hv hf.contDiffOn hc hk hl hr hlr.le
      (rate := 0) (f := fun y => -w y) (g := fun y => -Lf y)
      (fun y hy => by simpa using hvW (hJ hy))
      (fun y _ => by simp [Lf])
      (by rw [image_eq_zero_of_notMem_tsupport hzL,scalarScaleFlux,deriv_of_notMem_tsupport hzL,
        zero_div,mul_zero,zero_mul])
      (by rw [image_eq_zero_of_notMem_tsupport hzR,scalarScaleFlux,deriv_of_notMem_tsupport hzR,
        zero_div,mul_zero,zero_mul])
      (hw.neg.mono hJ) (hLf.neg.continuousOn)
    simp only [mul_neg, intervalIntegral.integral_neg, neg_inj] at hPairing
    have hPairing' : (∫ x in l..r, m x * (v x * Lf x)) = ∫ x in l..r, m x * (w x * f x) := by
      calc
        _ = ∫ x in l..r, m x * v x * Lf x := by simp only [mul_assoc]
        _ = ∫ x in l..r, m x * f x * w x := hPairing.symm
        _ = _ := by apply intervalIntegral.integral_congr; intro x _; ring
    have he := hWeak f hf hK hKI
    change (∫ x, u x * Lf x ∂μ) = (∫ x, w x * f x ∂μ) at he
    rw [hFL u,hFR w] at he
    rw [hFL H]
    calc
      _ = (∫ x in l..r, m x * (u x * Lf x)) - ∫ x in l..r, m x * (v x * Lf x) := by
        rw [← intervalIntegral.integral_sub (hCont u hu) (hCont v hv.continuousOn)]
        apply intervalIntegral.integral_congr
        intro x _
        dsimp [H]
        ring
      _ = 0 := by rw [he,hPairing',sub_self]
  have hLocal (x : ℝ) (hx : x ∈ I) : ∃ A B : ℝ,
      u =ᶠ[𝓝 x] (fun y => v y + (A+B*scalarScalePrimitive a b c k y)) := by
    obtain ⟨A,B,h⟩ := eventuallyEq_affine_scale_of_weak_harmonic R hc hk hH hZero hx
    refine ⟨A,B,?_⟩
    filter_upwards [h] with y hy
    change u y-v y = A+B*scalarScalePrimitive a b c k y at hy
    linarith only [hy]
  constructor
  · intro x hx
    obtain ⟨A,B,he⟩ := hLocal x hx
    have hg : ContDiffOn ℝ 2 (fun y => A+B*scalarScalePrimitive a b c k y) I :=
      contDiffOn_const.add ((contDiffOn_const (c := B)).mul (R.scalePrimitive_contDiffOn hc k))
    exact (((hv.add hg).contDiffAt (R.isOpen.mem_nhds hx)).congr_of_eventuallyEq he).contDiffWithinAt
  · intro x hx
    obtain ⟨A,B,he⟩ := hLocal x hx
    have hg : ContDiffOn ℝ 2 (fun y => A+B*scalarScalePrimitive a b c k y) I :=
      contDiffOn_const.add ((contDiffOn_const (c := B)).mul (R.scalePrimitive_contDiffOn hc k))
    have hEq : scalarDiffusionGenerator a b u x =
        scalarDiffusionGenerator a b (fun y => v y + (A+B*scalarScalePrimitive a b c k y)) x := by
      simp only [scalarDiffusionGenerator,he.deriv_eq,he.deriv.deriv_eq]
    rw [hEq,scalarGenerator_add R.isOpen hv hg hx, hvW hx, scalarGenerator_affine_scale R hc hk A B hx, add_zero]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
