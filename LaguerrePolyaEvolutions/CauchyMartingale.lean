module

public import LaguerrePolyaEvolutions.EvaluationCalculus
public import GLNSpde.Entire.GLResidual
public import GLNSpde.Stochastic.AmplitudeExit
public import GLNSpde.Stochastic.BoundedLocalMartingale
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Common compact spectral localisations and differentiation of the resulting
martingales, as used in Lemma 2.3 of arXiv:2611.08073v1. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Interval NNReal Topology

namespace LaguerrePolyaEvolutions

open GLNSpde GLNSpde.Draft

/-- A continuous, adapted compact-space process whose point evaluations are local
martingales has a common localising sequence of Banach-valued martingales. -/
theorem exists_compactMap_martingale_localization
    {K Ω : Type} [TopologicalSpace K] [CompactSpace K] [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration Time m}
    (Y : Ω → Path C(K, ℂ)) (hYa : StronglyAdapted F (fun t ω => Y ω t))
    (hY0 : ∀ ω, Y ω 0 = 0)
    (hY : ∀ z : K, isComplexLocalMartingale P F (fun t ω => Y ω t z)) :
    ∃ τ : ℕ → Ω → WithTop Time,
      (∀ n, IsStoppingTime F (τ n)) ∧
      (∀ ω, Monotone (fun n => τ n ω) ∧
        ∀ k : ℕ, ∀ᶠ n in atTop, ((k : Time) : WithTop Time) ≤ τ n ω) ∧
      ∀ n, Martingale (stoppedProcess (fun t ω => Y ω t) (τ n)) F P := by
  let A : Ω → Path ℝ := fun ω => ⟨fun t => ‖Y ω t‖, (Y ω).continuous.norm⟩
  let τ : ℕ → Ω → WithTop Time := fun n ω => (amplitudeExit (A ω) n : Time)
  have hτ (n : ℕ) : IsStoppingTime F (τ n) :=
    isStoppingTime_amplitudeExit A (fun t => by
      let : MeasurableSpace Ω := F t
      exact (hYa t).measurable.norm) n
  have hbound (n : ℕ) (ω : Ω) (s : Time) (hs : (s : WithTop Time) ≤ τ n ω) :
      ‖Y ω s‖ ≤ (n : ℝ) := by
    have hs' : s ≤ amplitudeExit (A ω) n := WithTop.coe_le_coe.mp hs
    by_cases hpos : 0 < amplitudeExit (A ω) n
    · simpa [A, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (Y ω s))] using
        amplitudeExit_through (A ω) n hpos hs'
    · have hz : s = 0 := eq_zero_of_nonpos (hs'.trans (le_of_not_gt hpos))
      simp [hz, hY0]
  refine ⟨τ, hτ, fun ω => ⟨fun n k hnk => WithTop.coe_le_coe.mpr
    (amplitudeExit_mono (A ω) hnk), fun k => (amplitudeExit_eventually_ge (A ω) k).mono
      (fun n hn => WithTop.coe_le_coe.mpr hn)⟩, ?_⟩
  intro n
  let Z := stoppedProcess (fun t ω => Y ω t) (τ n)
  have hZa : StronglyAdapted F Z := hYa.stoppedProcess (fun ω => (Y ω).continuous) (hτ n)
  have hZi (t : Time) : Integrable (Z t) P := by
    refine (integrable_const (n : ℝ)).mono' ((hZa t).mono (F.le t)).aestronglyMeasurable ?_
    refine ae_of_all _ fun ω => ?_
    have hfinite : min (t : WithTop Time) (τ n ω) ≠ ⊤ :=
      ((min_le_left _ _).trans_lt (WithTop.coe_lt_top t)).ne
    apply hbound n ω
    rw [WithTop.untopA_eq_untop hfinite, WithTop.coe_untop]
    exact min_le_right _ _
  have hre (z : K) : Martingale (fun t ω => (Z t ω z).re) F P :=
    martingale_stoppedLocal_of_uniformBound
      (fun t => (Complex.continuous_re.comp (continuous_eval_const z)).comp_stronglyMeasurable (hYa t))
      (fun ω => (Complex.continuous_re.comp (continuous_eval_const z)).comp (Y ω).continuous)
      (hY z).1 (hτ n) n (fun ω s hs => (Complex.abs_re_le_norm _).trans
        (((Y ω s).norm_coe_le_norm z).trans (hbound n ω s hs)))
  have him (z : K) : Martingale (fun t ω => (Z t ω z).im) F P :=
    martingale_stoppedLocal_of_uniformBound
      (fun t => (Complex.continuous_im.comp (continuous_eval_const z)).comp_stronglyMeasurable (hYa t))
      (fun ω => (Complex.continuous_im.comp (continuous_eval_const z)).comp (Y ω).continuous)
      (hY z).2 (hτ n) n (fun ω s hs => (Complex.abs_im_le_norm _).trans
        (((Y ω s).norm_coe_le_norm z).trans (hbound n ω s hs)))
  refine ⟨hZa, fun s t hst => (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hZi t)
    (fun _ _ _ => (hZi s).integrableOn) ?_ (hZa s).aestronglyMeasurable).symm⟩
  intro B hB _
  ext z
  rw [ContinuousMap.integral_apply (hZi s).integrableOn,
    ContinuousMap.integral_apply (hZi t).integrableOn]
  have hz (u : Time) : IntegrableOn (fun ω => Z u ω z) B P :=
    (ContinuousMap.evalCLM ℝ (M := ℂ) z).integrable_comp
      (show Integrable (Z u) (P.restrict B) from (hZi u).integrableOn)
  apply Complex.ext
  · exact (Complex.reCLM.integral_comp_comm (hz s)).symm.trans
      (((hre z).setIntegral_eq hst hB).trans (Complex.reCLM.integral_comp_comm (hz t)))
  · exact (Complex.imCLM.integral_comp_comm (hz s)).symm.trans
      (((him z).setIntegral_eq hst hB).trans (Complex.imCLM.integral_comp_comm (hz t)))

private theorem martingale_comp_linear
    {Ω V W : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {Z : Process Ω V} (hZ : Martingale Z F P) (L : V →L[ℝ] W) :
    Martingale (fun t ω => L (Z t ω)) F P := by
  have ha (t : Time) : StronglyMeasurable[F t] (fun ω => L (Z t ω)) :=
    L.continuous.comp_stronglyMeasurable (hZ.stronglyMeasurable t)
  have hi (t : Time) : Integrable (fun ω => L (Z t ω)) P :=
    L.integrable_comp (hZ.integrable t)
  refine ⟨ha, fun s t hst => (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hi t)
    (fun _ _ _ => (hi s).integrableOn) ?_ (ha s).aestronglyMeasurable).symm⟩
  intro B hB _
  exact (L.integral_comp_comm (hZ.integrable s).integrableOn).trans
    ((congrArg L (hZ.setIntegral_eq hst hB)).trans
      (L.integral_comp_comm (hZ.integrable t).integrableOn).symm)

/-- A continuous real-linear observation of the compact-map process is a complex
local martingale, with the common compact localizing sequence. -/
theorem isComplexLocalMartingale_compactMap_apply
    {K Ω : Type} [TopologicalSpace K] [CompactSpace K] [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration Time m}
    (Y : Ω → Path C(K, ℂ)) (hYa : StronglyAdapted F (fun t ω => Y ω t))
    (hY0 : ∀ ω, Y ω 0 = 0)
    (hY : ∀ z : K, isComplexLocalMartingale P F (fun t ω => Y ω t z))
    (L : C(K, ℂ) →L[ℝ] ℂ) :
    isComplexLocalMartingale P F (fun t ω => L (Y ω t)) := by
  obtain ⟨τ, hτ, hEx, hM⟩ := exists_compactMap_martingale_localization Y hYa hY0 hY
  have hLocal (J : ℂ →L[ℝ] ℝ) :
      isLocalMartingale P F (fun t ω => J (L (Y ω t))) := by
    refine ⟨τ, hτ, ae_of_all _ hEx, fun n => ?_⟩
    exact martingale_comp_linear (hM n) (J.comp L)
  exact ⟨hLocal Complex.reCLM, hLocal Complex.imCLM⟩

/-- The unit disk about the point of differentiation, with its compact topology. -/
abbrev SpectralDisk (z : ℂ) := ↥(Metric.closedBall z 1)

private noncomputable def spectralCircle (z : ℂ) (r : ℝ) : SpectralDisk z :=
  ⟨circleMap z 1 r, circleMap_mem_closedBall z zero_le_one r⟩

private theorem continuous_spectralCircle (z : ℂ) : Continuous (spectralCircle z) :=
  (continuous_circleMap z 1).subtype_mk _

private noncomputable def cauchyKernel (k : ℕ) (r : ℝ) : ℂ :=
  (circleMap 0 1 r * Complex.I) * (circleMap 0 1 r)⁻¹ ^ (k + 1)

private theorem continuous_cauchyKernel (k : ℕ) : Continuous (cauchyKernel k) := by
  have hn (r : ℝ) : circleMap 0 1 r ≠ 0 := by
    intro hz
    simpa [hz] using norm_circleMap_zero 1 r
  exact ((continuous_circleMap 0 1).mul_const Complex.I).mul
    (((continuous_circleMap 0 1).inv₀ hn).pow (k + 1))

private theorem norm_cauchyKernel (k : ℕ) (r : ℝ) : ‖cauchyKernel k r‖ = 1 := by
  simp [cauchyKernel, norm_pow, norm_inv, norm_circleMap_zero]

private theorem cauchyIntegrand_intervalIntegrable (z : ℂ) (k : ℕ)
    (f : C(SpectralDisk z, ℂ)) :
    IntervalIntegrable (fun r => cauchyKernel k r * f (spectralCircle z r)) volume
      0 (2 * Real.pi) :=
  ((continuous_cauchyKernel k).mul (f.continuous.comp (continuous_spectralCircle z))).intervalIntegrable _ _

private noncomputable def cauchyContour (z : ℂ) (k : ℕ) : C(SpectralDisk z, ℂ) →L[ℝ] ℂ :=
  let L : C(SpectralDisk z, ℂ) →ₗ[ℝ] ℂ :=
    { toFun := fun f => ∫ r in (0 : ℝ)..(2 * Real.pi), cauchyKernel k r * f (spectralCircle z r)
      map_add' := fun f g => by
        simp only [ContinuousMap.add_apply, mul_add]
        exact intervalIntegral.integral_add (cauchyIntegrand_intervalIntegrable z k f)
          (cauchyIntegrand_intervalIntegrable z k g)
      map_smul' := fun a f => by
        simp only [RingHom.id_apply, ContinuousMap.smul_apply, mul_smul_comm]
        exact intervalIntegral.integral_smul a _ }
  L.mkContinuous |2 * Real.pi - 0| (fun f => by
    change ‖∫ r in (0 : ℝ)..(2 * Real.pi), cauchyKernel k r * f (spectralCircle z r)‖ ≤ _
    rw [mul_comm |2 * Real.pi - 0| ‖f‖]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro r _
    rw [norm_mul, norm_cauchyKernel, one_mul]
    exact f.norm_coe_le_norm _)

/-- Cauchy's formula extends the spectral derivative to a bounded real-linear
functional on all continuous maps on the compact disk. -/
@[no_expose] noncomputable def cauchyDerivative (z : ℂ) (k : ℕ) : C(SpectralDisk z, ℂ) →L[ℝ] ℂ :=
  ((2 * (Real.pi : ℂ) * Complex.I / k.factorial) : ℂ)⁻¹ • cauchyContour z k

@[simp] theorem cauchyDerivative_restrict (z : ℂ) (k : ℕ) (f : Entire) :
    cauchyDerivative z k (f.1.restrict (Metric.closedBall z 1)) = iteratedDeriv k f.1 z := by
  have h := f.2.diffContOnCl.circleIntegral_one_div_sub_center_pow_smul (c := z) zero_lt_one k
  have hContour : cauchyContour z k (f.1.restrict (Metric.closedBall z 1)) =
      circleIntegral (fun w => (1 / (w - z) ^ (k + 1)) • f.1 w) z 1 := by
    unfold circleIntegral
    change (∫ r in (0 : ℝ)..(2 * Real.pi), cauchyKernel k r * f.1 (circleMap z 1 r)) = _
    apply intervalIntegral.integral_congr
    intro r _
    simp only [cauchyKernel, deriv_circleMap, circleMap_sub_center, one_div, inv_pow,
      smul_eq_mul, mul_assoc]
  have hne : (2 * (Real.pi : ℂ) * Complex.I / k.factorial : ℂ) ≠ 0 := by
    simp [Nat.factorial_ne_zero]
  rw [cauchyDerivative, smul_apply, hContour, h, inv_smul_smul₀ hne]

/-- Each spectral derivative of an adapted entire process is a complex local
martingale when its spectral evaluations are complex local martingales. -/
theorem isComplexLocalMartingale_iteratedDeriv_entire
    {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} (M : Ω → Path Entire)
    (hMa : ∀ (z : ℂ) (t : Time), Measurable[F t] (fun ω => (M ω t).1 z))
    (hM0 : ∀ ω z, (M ω 0).1 z = 0)
    (hM : ∀ z, isComplexLocalMartingale P F (fun t ω => (M ω t).1 z))
    (z : ℂ) (k : ℕ) :
    isComplexLocalMartingale P F (fun t ω => iteratedDeriv k (M ω t).1 z) := by
  let Y : Ω → Path C(SpectralDisk z, ℂ) := fun ω =>
    ⟨fun t => (M ω t).1.restrict (Metric.closedBall z 1),
      (ContinuousMap.continuous_restrict _).comp (continuous_subtype_val.comp (M ω).continuous)⟩
  have hYa : StronglyAdapted F (fun t ω => Y ω t) := by
    intro t
    let : MeasurableSpace Ω := F t
    apply Measurable.stronglyMeasurable
    apply ContinuousMap.measurable_iff_eval.mpr
    exact fun w => hMa w.1 t
  have hY0 (ω : Ω) : Y ω 0 = 0 := by
    ext w
    exact hM0 ω w.1
  obtain ⟨τ, hτ, hEx, hMart⟩ :=
    exists_compactMap_martingale_localization Y hYa hY0 (fun w => hM w.1)
  have hLocal (L : ℂ →L[ℝ] ℝ) :
      isLocalMartingale P F (fun t ω => L (iteratedDeriv k (M ω t).1 z)) := by
    refine ⟨τ, hτ, ae_of_all _ hEx, fun n => ?_⟩
    have heq : stoppedProcess (fun t ω => L (iteratedDeriv k (M ω t).1 z)) (τ n) =
        fun t ω => (L.comp (cauchyDerivative z k))
          (stoppedProcess (fun u ω' => Y ω' u) (τ n) t ω) := by
      funext t ω
      simp [stoppedProcess, Y]
    rw [heq]
    exact martingale_comp_linear (hMart n) (L.comp (cauchyDerivative z k))
  exact ⟨hLocal Complex.reCLM, hLocal Complex.imCLM⟩

/-- The evaluation residual packaged as a continuous path of entire functions. -/
noncomputable def entireResidualPath {S : Type} [TopologicalSpace S]
    (value : C(S, Entire)) (D : C(Entire, Entire)) (p : Path S) : Path Entire := by
  let q : Path Entire := (D.comp value).comp p
  refine ⟨fun t => ⟨(value (p t)).1 - (value (p 0)).1 - (entireTimeIntegral q t).1,
    (((value (p t)).2).sub (value (p 0)).2).sub (entireTimeIntegral q t).2⟩, ?_⟩
  apply Continuous.subtype_mk
  exact ((continuous_subtype_val.comp (value.continuous.comp p.continuous)).sub
    continuous_const).sub (continuous_subtype_val.comp
      (continuous_entireTimeIntegral.comp (continuous_const.prodMk continuous_id)))

@[simp] theorem entireResidualPath_eval {S : Type} [TopologicalSpace S]
    (value : C(S, Entire)) (D : C(Entire, Entire)) (p : Path S) (t : Time) (z : ℂ) :
    (entireResidualPath value D p t).1 z = (value (p t)).1 z - (value (p 0)).1 z -
      timeIntegral (fun r => (D (value (p r))).1 z) t := rfl

/-- The weak evaluation residual is adapted on the filtration of the realization. -/
theorem measurable_entireResidualPath_eval {S Ω : Type} [TopologicalSpace S]
    [m : MeasurableSpace Ω] {F : Filtration Time m} (X : Ω → Path S)
    (hXa : ∀ t, @Measurable Ω S (F t) (borel S) (fun ω => X ω t))
    (value : C(S, Entire)) (D : C(Entire, Entire)) (z : ℂ) (t : Time) :
    Measurable[F t] (fun ω => (entireResidualPath value D (X ω) t).1 z) := by
  let : MeasurableSpace S := borel S
  let : BorelSpace S := ⟨rfl⟩
  let g : S → ℂ := fun s => (D (value s)).1 z
  have hg : Continuous g := (continuous_eval_const z).comp
    (continuous_subtype_val.comp (D.continuous.comp value.continuous))
  have hv : Continuous (fun s => (value s).1 z) :=
    (continuous_eval_const z).comp (continuous_subtype_val.comp value.continuous)
  have hX : @Measurable Ω (Path S) (F t) (pathFiltration t) X :=
    measurable_iff_comap_le.mpr (pathFiltration_comap_le F X hXa t)
  have hI := (pathFiltration_measurable_timeIntegral hg t).comp hX
  have ht := hv.measurable.comp (hXa t)
  have h0 := hv.measurable.comp ((hXa 0).mono (F.mono (bot_le : (0 : Time) ≤ t)) le_rfl)
  simp only [entireResidualPath_eval]
  let : MeasurableSpace Ω := F t
  exact (ht.sub h0).sub hI

/-- The spatial derivative of the entire residual is given by differentiating
the two evaluations and the time-integrated drift. -/
theorem iteratedDeriv_entireResidualPath {S : Type} [TopologicalSpace S]
    (value : C(S, Entire)) (D : C(Entire, Entire)) (p : Path S)
    (t : Time) (z : ℂ) (k : ℕ) :
    iteratedDeriv k (entireResidualPath value D p t).1 z =
      iteratedDeriv k (value (p t)).1 z - iteratedDeriv k (value (p 0)).1 z -
      timeIntegral (fun r => iteratedDeriv k (D (value (p r))).1 z) t := by
  let q : Path Entire := (D.comp value).comp p
  have ht : ContDiffAt ℂ k (value (p t)).1 z := (value (p t)).2.contDiff.contDiffAt
  have h0 : ContDiffAt ℂ k (value (p 0)).1 z := (value (p 0)).2.contDiff.contDiffAt
  have hq : ContDiffAt ℂ k (entireTimeIntegral q t).1 z :=
    (entireTimeIntegral q t).2.contDiff.contDiffAt
  change iteratedDeriv k (((value (p t)).1 : ℂ → ℂ) - ((value (p 0)).1 : ℂ → ℂ) -
    ((entireTimeIntegral q t).1 : ℂ → ℂ)) z = _
  have hsub : ContDiffAt ℂ k (((value (p t)).1 : ℂ → ℂ) - ((value (p 0)).1 : ℂ → ℂ)) z :=
    ht.sub h0
  rw [iteratedDeriv_sub hsub hq, iteratedDeriv_sub ht h0]
  exact congrArg (fun c : ℂ => iteratedDeriv k (value (p t)).1 z -
    iteratedDeriv k (value (p 0)).1 z - c) (congrFun (iteratedDeriv_timeIntegral q t k) z)

/-- Differentiating the weak evaluation equations yields a complex local
martingale at every spectral point and derivative order. -/
theorem weakSolution_isComplexLocalMartingale_iteratedDeriv
    {S Ω : Type} [TopologicalSpace S] [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {X : Ω → Path S}
    {value : C(S, Entire)} {D : C(Entire, Entire)} {L : Drift} {K : Entire → ℂ → ℂ → ℂ}
    (hD : ∀ (f : Entire) (z : ℂ), (D f).1 z = L f.1 z)
    (hX : WeakSolution value L K P F X) (z : ℂ) (k : ℕ) :
    isComplexLocalMartingale (P : Measure Ω) F (fun t ω =>
      iteratedDeriv k (value (X ω t)).1 z - iteratedDeriv k (value (X ω 0)).1 z -
      timeIntegral (fun r => iteratedDeriv k (L (value (X ω r)).1) z) t) := by
  have hM (w : ℂ) : isComplexLocalMartingale (P : Measure Ω) F
      (fun t ω => (entireResidualPath value D (X ω) t).1 w) := by
    simp only [entireResidualPath_eval, hD]
    exact (hX.2.2.2.1 w).2
  have hR := isComplexLocalMartingale_iteratedDeriv_entire
    (fun ω => entireResidualPath value D (X ω))
    (measurable_entireResidualPath_eval X hX.2.2.1 value D)
    (fun ω w => by simp [timeIntegral]) hM z k
  have heq (f : Entire) : ((D f).1 : ℂ → ℂ) = L f.1 := funext (hD f)
  simpa only [iteratedDeriv_entireResidualPath, heq] using hR

/-- The signed spectral derivative equation (20) of Lemma 2.3. -/
theorem signedWeakSolution_isComplexLocalMartingale_iteratedDeriv
    {Ω : Type} [m : MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {F : Filtration Time m} {X : Ω → Path E} {a b : ℝ}
    (hX : WeakSolution Subtype.val (signedDrift a b) QHP P F X) (z : ℂ) (k : ℕ) :
    isComplexLocalMartingale (P : Measure Ω) F (fun t ω =>
      iteratedDeriv k (X ω t).1.1 z - iteratedDeriv k (X ω 0).1.1 z -
      timeIntegral (fun r => iteratedDeriv k (signedDrift a b (X ω r).1.1) z) t) :=
  weakSolution_isComplexLocalMartingale_iteratedDeriv
    (value := ⟨Subtype.val, continuous_subtype_val⟩) (signedEntireDrift_apply a b) hX z k

end LaguerrePolyaEvolutions
