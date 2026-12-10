module

public import LaguerrePolyaEvolutions.CauchyMartingale
public import Mathlib.Analysis.Complex.RemovableSingularity

/-! Mixed spectral derivatives of the bilinear martingale compensation in
Lemma 2.3 of arXiv:2611.08073v1. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Interval NNReal Topology

namespace LaguerrePolyaEvolutions

open GLNSpde GLNSpde.Draft

private noncomputable def restrictTwo (z w : ℂ) (B : C(ℂ × ℂ, ℂ)) : C(SpectralDisk z × SpectralDisk w, ℂ) :=
  B.comp ⟨fun p => (p.1.1, p.2.1), (continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)⟩

private noncomputable def cauchySecond (z w : ℂ) (l : ℕ) :
    C(SpectralDisk z × SpectralDisk w, ℂ) →L[ℝ] C(SpectralDisk z, ℂ) :=
  let L := cauchyDerivative w l
  let f : C(SpectralDisk z × SpectralDisk w, ℂ) →ₗ[ℝ] C(SpectralDisk z, ℂ) :=
    { toFun := fun B => (⟨L, L.continuous⟩ : C(C(SpectralDisk w, ℂ), ℂ)).comp B.curry
      map_add' := fun B C => by
        ext u
        exact L.map_add (B.curry u) (C.curry u)
      map_smul' := fun a B => by
        ext u
        exact L.map_smul a (B.curry u) }
  f.mkContinuous ‖L‖ (fun B => by
    apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
    intro u
    change ‖L (B.curry u)‖ ≤ ‖L‖ * ‖B‖
    apply (L.le_opNorm _).trans
    refine mul_le_mul_of_nonneg_left ((ContinuousMap.norm_le _ (norm_nonneg B)).2 ?_) (norm_nonneg _)
    exact fun v => B.norm_coe_le_norm (u, v))

/-- The iterated Cauchy contour functionals on two compact spectral disks. -/
@[no_expose] noncomputable def cauchyMixed (z w : ℂ) (k l : ℕ) :
    C(SpectralDisk z × SpectralDisk w, ℂ) →L[ℝ] ℂ :=
  (cauchyDerivative z k).comp (cauchySecond z w l)

private theorem cauchySecond_apply (z w : ℂ) (l : ℕ)
    (B : C(SpectralDisk z × SpectralDisk w, ℂ)) (u : SpectralDisk z) :
    cauchySecond z w l B u = cauchyDerivative w l (B.curry u) := rfl

/-- Taking a Cauchy coefficient in the second variable leaves an entire function
of the first variable. Continuity of the joint kernel gives a continuous path
of entire functions along the second contour. -/
private theorem differentiable_iteratedDeriv_second (B : C(ℂ × ℂ, ℂ))
    (hB₁ : ∀ v, Differentiable ℂ (fun u => B (u, v)))
    (hB₂ : ∀ u, Differentiable ℂ (fun v => B (u, v))) (w : ℂ) (l : ℕ) :
    Differentiable ℂ (fun u => iteratedDeriv l (fun v => B (u, v)) w) := by
  let G (s : ℝ) : ℂ := (circleMap 0 1 s * Complex.I) * (1 / (circleMap 0 1 s) ^ (l + 1))
  have hG : Continuous G := by
    have hn (s : ℝ) : circleMap 0 1 s ≠ 0 := by
      intro h
      simpa [h] using norm_circleMap_zero 1 s
    exact ((continuous_circleMap 0 1).mul_const Complex.I).mul
      (continuous_const.div ((continuous_circleMap 0 1).pow _) (fun s => pow_ne_zero _ (hn s)))
  let H (s : ℝ) : Entire :=
    let hd := (hB₁ (circleMap w 1 s)).const_mul (G s)
    ⟨⟨fun u => G s * B (u, circleMap w 1 s), hd.continuous⟩, hd⟩
  have hH : Continuous H := by
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (hG.comp continuous_fst).mul (B.continuous.comp
      (continuous_snd.prodMk ((continuous_circleMap w 1).comp continuous_fst)))
  let p : Path Entire := ⟨fun s => H (s : ℝ), hH.comp NNReal.continuous_coe⟩
  let T : Time := (2 * Real.pi).toNNReal
  have hT : (T : ℝ) = 2 * Real.pi := Real.coe_toNNReal _ (by positivity)
  let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I / l.factorial
  have hc : c ≠ 0 := by simp [c, Nat.factorial_ne_zero]
  have hId (u : ℂ) : (entireTimeIntegral p T).1 u =
      c * iteratedDeriv l (fun v => B (u, v)) w := by
    have hC := (hB₂ u).diffContOnCl.circleIntegral_one_div_sub_center_pow_smul (c := w) zero_lt_one l
    change (∫ s in (0 : ℝ)..(T : ℝ), G (s.toNNReal : ℝ) * B (u, circleMap w 1 (s.toNNReal : ℝ))) =
      (2 * (Real.pi : ℂ) * Complex.I / l.factorial) • iteratedDeriv l (fun v => B (u, v)) w
    unfold circleIntegral at hC
    rw [hT, ← hC]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le (show (0 : ℝ) ≤ 2 * Real.pi by positivity)] at hs
    simp only [Real.coe_toNNReal s hs.1, G, deriv_circleMap, circleMap_sub_center,
      smul_eq_mul, mul_assoc]
  have hd := (entireTimeIntegral p T).2.const_mul c⁻¹
  convert hd using 1
  funext u
  change iteratedDeriv l (fun v => B (u, v)) w = c⁻¹ * (entireTimeIntegral p T).1 u
  rw [hId, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- The two contour functionals recover the mixed complex derivative of a
jointly continuous, separately entire kernel. -/
private theorem cauchyMixed_restrict (z w : ℂ) (k l : ℕ) (B : C(ℂ × ℂ, ℂ))
    (hB₁ : ∀ v, Differentiable ℂ (fun u => B (u, v)))
    (hB₂ : ∀ u, Differentiable ℂ (fun v => B (u, v))) :
    cauchyMixed z w k l (restrictTwo z w B) =
      iteratedDeriv k (fun u => iteratedDeriv l (fun v => B (u, v)) w) z := by
  let h := differentiable_iteratedDeriv_second B hB₁ hB₂ w l
  let f : Entire := ⟨⟨_, h.continuous⟩, h⟩
  have he : cauchySecond z w l (restrictTwo z w B) = f.1.restrict (Metric.closedBall z 1) := by
    ext u
    let g : Entire := ⟨⟨_, (hB₂ u.1).continuous⟩, hB₂ u.1⟩
    rw [cauchySecond_apply]
    exact cauchyDerivative_restrict w l g
  change cauchyDerivative z k (cauchySecond z w l (restrictTwo z w B)) = _
  rw [he]
  exact cauchyDerivative_restrict z k f

private theorem covariationDensity_comm_entire (f : Entire) (z w : ℂ) :
    covariationDensity f.1 z w = covariationDensity f.1 w z := by
  by_cases h : z = w
  · simp [h]
  · rw [covariationDensity, covariationDensity, ite_eq_right h, ite_eq_right (Ne.symm h)]
    field_simp [sub_ne_zero.mpr h, sub_ne_zero.mpr (Ne.symm h)]
    ring

/-- The continuous extension of the divided difference is entire in its first variable. -/
theorem differentiable_covariationDensity_left (f : Entire) (w : ℂ) :
    Differentiable ℂ (fun z => covariationDensity f.1 z w) := by
  have hall : ∀ z : ℂ, z ≠ w → DifferentiableAt ℂ (fun u => covariationDensity f.1 u w) z := by
    intro z hz
    let G (u : ℂ) := u * w / (u - w) * (f.1 u * deriv f.1 w - f.1 w * deriv f.1 u)
    have hd : DifferentiableAt ℂ G z := by
      have hden : DifferentiableAt ℂ (fun u : ℂ => u - w) z :=
        differentiableAt_id.sub_const _
      exact (((differentiableAt_id.mul_const w).div hden (sub_ne_zero.mpr hz)).mul
        (((f.2 z).mul_const _).sub (((entireDeriv f).2 z).const_mul _)))
    apply hd.congr_of_eventuallyEq
    have hN : {u : ℂ | u ≠ w} ∈ 𝓝 z := isOpen_ne.mem_nhds hz
    filter_upwards [hN] with u hu
    exact ite_eq_right hu
  intro z
  by_cases hz : z = w
  · subst z
    have hc : ContinuousAt (fun u => covariationDensity f.1 u w) w :=
      (continuous_covariationDensity_entire.comp (continuous_const.prodMk
        (continuous_id.prodMk continuous_const))).continuousAt
    apply (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _ hc).differentiableAt
    apply eventually_nhdsWithin_iff.mpr
    exact Eventually.of_forall fun u hu => hall u hu
  · exact hall z hz

/-- The continuous extension is entire in the second variable as well. -/
theorem differentiable_covariationDensity_right (f : Entire) (z : ℂ) :
    Differentiable ℂ (fun w => covariationDensity f.1 z w) := by
  simp_rw [covariationDensity_comm_entire f z]
  exact differentiable_covariationDensity_left f z

private noncomputable def entireEvalProduct (f : Entire) : C(ℂ × ℂ, ℂ) :=
  ⟨fun p => f.1 p.1 * f.1 p.2,
    (f.1.continuous.comp continuous_fst).mul (f.1.continuous.comp continuous_snd)⟩

private theorem cauchyMixed_entireEvalProduct (z w : ℂ) (k l : ℕ) (f : Entire) :
    cauchyMixed z w k l (restrictTwo z w (entireEvalProduct f)) =
      iteratedDeriv k f.1 z * iteratedDeriv l f.1 w := by
  have h₁ (v : ℂ) : Differentiable ℂ (fun u => (entireEvalProduct f) (u, v)) :=
    f.2.mul_const (f.1 v)
  have h₂ (u : ℂ) : Differentiable ℂ (fun v => (entireEvalProduct f) (u, v)) :=
    f.2.const_mul (f.1 u)
  rw [cauchyMixed_restrict z w k l (entireEvalProduct f) h₁ h₂]
  change iteratedDeriv k (fun u => iteratedDeriv l (fun v => f.1 u * f.1 v) w) z = _
  simp_rw [iteratedDeriv_const_mul_field, iteratedDeriv_mul_const_field]

private theorem timeIntegral_comp_linear {V W : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (L : V →L[ℝ] W) {p : Time → V} (hp : Continuous p) (t : Time) :
    L (timeIntegral p t) = timeIntegral (fun r => L (p r)) t := by
  exact (L.intervalIntegral_comp_comm
    ((hp.comp continuous_real_toNNReal).intervalIntegrable 0 (t : ℝ))).symm

/-- Mixed derivatives preserve the weak bilinear compensation, with no change of
filtration. The two derivative orders may be chosen independently. -/
theorem weakSolution_isComplexLocalMartingale_mixedCovariation
    {S Ω : Type} [TopologicalSpace S] [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {X : Ω → Path S}
    {value : C(S, Entire)} {D : C(Entire, Entire)} {L : Drift} {K : Entire → ℂ → ℂ → ℂ}
    (hD : ∀ (f : Entire) (z : ℂ), (D f).1 z = L f.1 z)
    (hK : Continuous (fun p : Entire × ℂ × ℂ => K p.1 p.2.1 p.2.2))
    (hK₁ : ∀ f w, Differentiable ℂ (fun z => K f z w))
    (hK₂ : ∀ f z, Differentiable ℂ (fun w => K f z w))
    (hX : WeakSolution value L K P F X) (z w : ℂ) (k l : ℕ) :
    isComplexLocalMartingale (P : Measure Ω) F (fun t ω =>
      iteratedDeriv k (fun u => residual value L X u t ω) z *
        iteratedDeriv l (fun v => residual value L X v t ω) w -
      timeIntegral (fun r => iteratedDeriv k
        (fun u => iteratedDeriv l (K (value (X ω r)) u) w) z) t) := by
  let I := SpectralDisk z × SpectralDisk w
  let R (ω : Ω) := entireResidualPath value D (X ω)
  let B (f : Entire) : C(ℂ × ℂ, ℂ) :=
    ⟨fun p => K f p.1 p.2, hK.comp (continuous_const.prodMk continuous_id)⟩
  let G (s : S) : C(I, ℂ) := restrictTwo z w (B (value s))
  let H (f : Entire) : C(I, ℂ) := restrictTwo z w (entireEvalProduct f)
  have hG : Continuous G := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact hK.comp ((value.continuous.comp continuous_fst).prodMk
      ((continuous_subtype_val.comp continuous_snd.fst).prodMk
        (continuous_subtype_val.comp continuous_snd.snd)))
  have hH : Continuous H := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (continuous_entire_eval.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd.fst))).mul
      (continuous_entire_eval.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd.snd)))
  let Y (ω : Ω) : Path C(I, ℂ) :=
    ⟨fun t => H (R ω t) - timeIntegral (fun r => G (X ω r)) t,
      (hH.comp (R ω).continuous).sub ((continuous_path_timeIntegral hG).comp
        (continuous_const.prodMk continuous_id))⟩
  have hEval (u : I) (t : Time) (ω : Ω) :
      Y ω t u = (R ω t).1 u.1.1 * (R ω t).1 u.2.1 -
        timeIntegral (fun r => K (value (X ω r)) u.1.1 u.2.1) t := by
    change (R ω t).1 u.1.1 * (R ω t).1 u.2.1 -
        (ContinuousMap.evalCLM ℝ (M := ℂ) u) (timeIntegral (fun r => G (X ω r)) t) = _
    rw [timeIntegral_comp_linear (ContinuousMap.evalCLM ℝ (M := ℂ) u)
      (p := fun r => G (X ω r)) (hG.comp (X ω).continuous) t]
    rfl
  have hR (t : Time) (ω : Ω) (u : ℂ) : (R ω t).1 u = residual value L X u t ω := by
    simp only [R, entireResidualPath_eval, residual, hD]
  have hYa : StronglyAdapted F (fun t ω => Y ω t) := by
    intro t
    let : MeasurableSpace Ω := F t
    apply Measurable.stronglyMeasurable
    apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    simp only [hEval]
    have hM (v : ℂ) : Measurable (fun ω => (R ω t).1 v) :=
      measurable_entireResidualPath_eval (m := m) (F := F) X hX.2.2.1 value D v t
    let : MeasurableSpace S := borel S
    let : BorelSpace S := ⟨rfl⟩
    have hXP : @Measurable Ω (Path S) (F t) (pathFiltration t) X :=
      measurable_iff_comap_le.mpr (pathFiltration_comap_le F X hX.2.2.1 t)
    have hKc : Continuous (fun s : S => K (value s) u.1.1 u.2.1) :=
      hK.comp (value.continuous.prodMk (continuous_const (y := (u.1.1, u.2.1))))
    exact ((hM _).mul (hM _)).sub ((pathFiltration_measurable_timeIntegral hKc t).comp hXP)
  have hY0 (ω : Ω) : Y ω 0 = 0 := by
    ext u
    simp [hEval, R, timeIntegral]
  have hYL (u : I) : isComplexLocalMartingale (P : Measure Ω) F (fun t ω => Y ω t u) := by
    simp only [hEval, hR]
    exact hX.2.2.2.2 u.1.1 u.2.1
  have hm := isComplexLocalMartingale_compactMap_apply Y hYa hY0 hYL (cauchyMixed z w k l)
  have hOp (t : Time) (ω : Ω) : cauchyMixed z w k l (Y ω t) =
      iteratedDeriv k (fun u => residual value L X u t ω) z *
        iteratedDeriv l (fun v => residual value L X v t ω) w -
      timeIntegral (fun r => iteratedDeriv k
        (fun u => iteratedDeriv l (K (value (X ω r)) u) w) z) t := by
    change cauchyMixed z w k l (H (R ω t) - timeIntegral (fun r => G (X ω r)) t) = _
    rw [map_sub, timeIntegral_comp_linear (cauchyMixed z w k l)
      (p := fun r => G (X ω r)) (hG.comp (X ω).continuous) t]
    have hProd : cauchyMixed z w k l (H (R ω t)) =
        iteratedDeriv k (R ω t).1 z * iteratedDeriv l (R ω t).1 w :=
      cauchyMixed_entireEvalProduct z w k l (R ω t)
    have hCov (s : S) : cauchyMixed z w k l (G s) =
        iteratedDeriv k (fun u => iteratedDeriv l (K (value s) u) w) z :=
      cauchyMixed_restrict z w k l (B (value s)) (hK₁ _) (hK₂ _)
    have hRR : ((R ω t).1 : ℂ → ℂ) = fun u => residual value L X u t ω :=
      funext (hR t ω)
    rw [hProd, hRR]
    simp_rw [hCov]
  simpa only [hOp] using hm

private theorem signedResidual_eq_entireResidualPath {Ω : Type} {X : Ω → Path E}
    (a b : ℝ) (t : Time) (ω : Ω) :
    (fun z => residual Subtype.val (signedDrift a b) X z t ω) =
      ((entireResidualPath ⟨Subtype.val, continuous_subtype_val⟩ (signedEntireDrift a b)
        (X ω) t).1 : ℂ → ℂ) := by
  funext z
  simp [residual]

/-- The pathwise equality in (20), independently of the weak solution hypotheses. -/
theorem iteratedDeriv_signedResidual {Ω : Type} {X : Ω → Path E}
    (a b : ℝ) (z : ℂ) (k : ℕ) (t : Time) (ω : Ω) :
    iteratedDeriv k (fun u => residual Subtype.val (signedDrift a b) X u t ω) z =
      iteratedDeriv k (X ω t).1.1 z - iteratedDeriv k (X ω 0).1.1 z -
      timeIntegral (fun r => iteratedDeriv k (signedDrift a b (X ω r).1.1) z) t := by
  rw [signedResidual_eq_entireResidualPath, iteratedDeriv_entireResidualPath]
  have h (f : Entire) : ((signedEntireDrift a b f).1 : ℂ → ℂ) = signedDrift a b f.1 :=
    funext (signedEntireDrift_apply a b f)
  simp only [h, ContinuousMap.coe_mk]

/-- Every derivative residual in (20) has continuous time paths. -/
theorem continuous_iteratedDeriv_signedResidual {Ω : Type} {X : Ω → Path E}
    (a b : ℝ) (z : ℂ) (k : ℕ) (ω : Ω) :
    Continuous (fun t => iteratedDeriv k (fun u => residual Subtype.val (signedDrift a b) X u t ω) z) := by
  let M := entireResidualPath ⟨Subtype.val, continuous_subtype_val⟩ (signedEntireDrift a b) (X ω)
  have h : Continuous (fun t => cauchyDerivative z k ((M t).1.restrict (Metric.closedBall z 1))) :=
    (cauchyDerivative z k).continuous.comp ((ContinuousMap.continuous_restrict _).comp
      (continuous_subtype_val.comp M.continuous))
  simpa only [signedResidual_eq_entireResidualPath, cauchyDerivative_restrict, M] using h

/-- The signed bilinear bracket-density equation (21) of Lemma 2.3. -/
theorem signedWeakSolution_isComplexLocalMartingale_mixedCovariation
    {Ω : Type} [m : MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {F : Filtration Time m} {X : Ω → Path E} {a b : ℝ}
    (hX : WeakSolution Subtype.val (signedDrift a b) QHP P F X)
    (z w : ℂ) (k l : ℕ) :
    isComplexLocalMartingale (P : Measure Ω) F (fun t ω =>
      iteratedDeriv k (fun u => residual Subtype.val (signedDrift a b) X u t ω) z *
        iteratedDeriv l (fun v => residual Subtype.val (signedDrift a b) X v t ω) w -
      timeIntegral (fun r => iteratedDeriv k
        (fun u => iteratedDeriv l (QHP (X ω r).1 u) w) z) t) :=
  weakSolution_isComplexLocalMartingale_mixedCovariation
    (value := ⟨Subtype.val, continuous_subtype_val⟩) (signedEntireDrift_apply a b)
    (continuous_covariationDensity_entire.const_mul 2)
    (fun f w => (differentiable_covariationDensity_left f w).const_mul 2)
    (fun f z => (differentiable_covariationDensity_right f z).const_mul 2) hX z w k l

end LaguerrePolyaEvolutions
