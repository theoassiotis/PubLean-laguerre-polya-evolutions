import ISDE.Finite.StrictDoobPhaseProcesses
import ISDE.Finite.ClosedExitPhaseMartingale
import ISDE.Finite.StrictDoobTrigonometricIncrement
import MatrixBougerol.CharacteristicIncrementLaw

/-! The localized logarithmic martingale problem identifies the Gaussian
increments of the actual weighted paths, before Brownian extension. -/

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ProbabilityTheory Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal
open MatrixBougerol.CharacteristicIncrementLaw (martingale_continuousLinearMap)

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private noncomputable def gaussianRate (θ : Fin N → ℝ) : ℝ :=
  (∑ i, θ i ^ 2)/2

private theorem gaussianRate_nonneg (θ : Fin N → ℝ) : 0 ≤ gaussianRate θ :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)

private noncomputable def logPhaseTest (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) (T : ℝ≥0) (θ : Fin N → ℝ) (t : ℝ≥0)
    (w : Fin N → Ω) : ℂ :=
  Complex.exp (((gaussianRate θ * (t:ℝ):ℝ):ℂ) +
    ((∑ i, θ i * strictDoobLogNoise D η x T t w i : ℝ):ℂ)*Complex.I)

private theorem norm_logPhaseTest (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) (T : ℝ≥0) (θ : Fin N → ℝ)
    (t : ℝ≥0) (w : Fin N → Ω) :
    ‖logPhaseTest D η x T θ t w‖ = Real.exp (gaussianRate θ * (t:ℝ)) := by
  simp [logPhaseTest,Complex.norm_exp,Complex.mul_re]

private theorem stronglyAdapted_logPhaseTest (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) (T : ℝ≥0) (θ : Fin N → ℝ) :
    StronglyAdapted (independentAffineDriverFiltration D N) (logPhaseTest D η x T θ) := by
  intro t
  have hθ : StronglyMeasurable[independentAffineDriverFiltration D N t]
      (fun w => ∑ i, θ i * strictDoobLogNoise D η x T t w i) :=
    Finset.stronglyMeasurable_fun_sum _ fun i _ => stronglyMeasurable_const.mul
      ((continuous_apply i).comp_stronglyMeasurable (stronglyAdapted_strictDoobLogNoise D η x T t))
  exact Complex.continuous_exp.comp_stronglyMeasurable (stronglyMeasurable_const.add
    ((Complex.continuous_ofReal.comp_stronglyMeasurable hθ).mul_const _))

private theorem ae_continuous_logPhaseTest (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) (T : ℝ≥0) (θ : Fin N → ℝ) :
    ∀ᵐ w ∂strictDoobHorizonLaw D η x T, Continuous (fun t => logPhaseTest D η x T θ t w) := by
  filter_upwards [ae_continuous_strictDoobLogNoise D η x T] with w hw
  have hθ : Continuous (fun t => ∑ i, θ i * strictDoobLogNoise D η x T t w i) :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hw).const_mul _
  exact ((Complex.continuous_ofReal.comp (NNReal.continuous_coe.const_mul _)).add
    ((Complex.continuous_ofReal.comp hθ).mul_const _)).cexp

set_option maxHeartbeats 2600000 in
private theorem setIntegral_logPhaseTest_compactExit (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) (T : ℝ≥0) (hT : 0 < T)
    (θ : Fin N → ℝ) (n : ℕ) (hx : x.val ∈ strictInterior N n)
    {s t : ℝ≥0} (hst : s ≤ t) (ht : t ≤ T) (A : Set (Fin N → Ω))
    (hA : MeasurableSet[independentAffineDriverFiltration D N s] A) :
    let ρ := strictDoobCompactExit D η x T n
    let G := logPhaseTest D η x T θ
    (∫ w in A, G (min t (ρ w)) w ∂strictDoobHorizonLaw D η x T) =
      ∫ w in A, G (min s (ρ w)) w ∂strictDoobHorizonLaw D η x T := by
  dsimp only
  let Q := strictDoobHorizonLaw D η x T
  letI : IsProbabilityMeasure Q := isProbabilityMeasure_strictDoobHorizonLaw D η x T hT
  let ℱ := strictDoobCappedFiltration D N T
  let X := strictDoobCappedRow D η x T
  let g := particleLogPhase θ x.val
  let rate := gaussianRate θ
  let κ := strictDoobPhaseRate D η x T θ
  let U := strictDoobUncompensatedPhase D η x T θ
  let V := strictDoobPhaseMultiplier rate κ
  let b (u : ℝ≥0) (w : Fin N → Ω) : ℂ := (rate:ℂ) - (κ u w : ℂ) * Complex.I
  let q := strictDoobCompactSensor D η x T n
  let ρ := strictDoobCompactExit D η x T n
  let K := strictCompact N n
  have hQa : StronglyAdapted ℱ q := stronglyAdapted_strictDoobCompactSensor D η x T n
  have hQc : ∀ᵐ w ∂Q, Continuous (fun t => q t w) := ae_continuous_strictDoobCompactSensor D η x T n
  have hκa := stronglyAdapted_strictDoobPhaseRate D η x T θ
  have hκc := ae_continuous_strictDoobPhaseRate D η x T θ
  have hBa : StronglyAdapted ℱ b := fun u => stronglyMeasurable_const.sub
    ((Complex.continuous_ofReal.comp_stronglyMeasurable (hκa u)).mul_const _)
  have hBc : ∀ᵐ w ∂Q, Continuous (fun u => b u w) :=
    hκc.mono fun _ hc => continuous_const.sub ((Complex.continuous_ofReal.comp hc).mul_const _)
  have hUa := stronglyAdapted_strictDoobUncompensatedPhase D η x T θ
  have hUc := ae_continuous_strictDoobUncompensatedPhase D η x T θ
  have hVa := stronglyAdapted_strictDoobPhaseMultiplier ℱ rate κ hκa
  have hVc := ae_continuous_strictDoobPhaseMultiplier Q rate κ hκc
  have hVd : ∀ᵐ w ∂Q, ∀ r : ℝ, 0 < r →
      HasDerivAt (fun y : ℝ => V y.toNNReal w) (b r.toNNReal w * V r.toNNReal w) r :=
    hκc.mono fun w hc r hr => hasDerivAt_strictDoobPhaseMultiplier rate κ w hc r hr
  have hK := isCompact_strictCompact N n
  have hKU := strictCompact_subset N n
  have hPathK := ae_strictDoobCappedRow_mem_strictCompact_through_exit D η x T n hx
  obtain ⟨Kκ,hKκ⟩ := hK.exists_bound_of_continuousOn
    ((continuousOn_particleLogDirectionalDrift η θ).mono hKU)
  have hBbound : ∀ᵐ w ∂Q, ∀ u ≤ ρ w, ‖b u w‖ ≤ rate + Kκ := by
    filter_upwards [hPathK] with w hw u hu
    apply (norm_sub_le _ _).trans
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (gaussianRate_nonneg θ)]
    exact add_le_add le_rfl (hKκ _ (hw u hu))
  have hUbound : ∀ᵐ w ∂Q, ∀ u ≤ T, ‖U u w‖ ≤ 1 :=
    ae_of_all _ fun w u _ => (norm_strictDoobUncompensatedPhase D η x T θ u w).le
  have hVbound : ∀ᵐ w ∂Q, ∀ u ≤ T, ‖V u w‖ ≤ Real.exp (rate * (T:ℝ)) :=
    ae_of_all _ fun w u hu => by
      rw [show ‖V u w‖ = _ from norm_strictDoobPhaseMultiplier rate κ u w, Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left (show (u : ℝ) ≤ (T : ℝ) from hu) (gaussianRate_nonneg θ)
  obtain ⟨f,hf,hfK,hfU,hfKnear⟩ := exists_contDiff_strictParticleCutoff hK hKU
    (fun z => Real.cos (g z)) (fun z hz => (contDiffAt_particleLogPhase θ x.val hz).cos)
  obtain ⟨h,hh,hhK,hhU,hhKnear⟩ := exists_contDiff_strictParticleCutoff hK hKU
    (fun z => Real.sin (g z)) (fun z hz => (contDiffAt_particleLogPhase θ x.val hz).sin)
  let F := strictDoobCompactTestProcess D η x T f
  let H := strictDoobCompactTestProcess D η x T h
  let L : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ Complex.I).comp Complex.ofRealCLM
  let M (u : ℝ≥0) (w : Fin N → Ω) : ℂ := (F u w : ℂ) + Complex.I * (H u w : ℂ)
  have hF := strictDoob_compactTestMartingale D η x T hf hfK hfU
  have hH := strictDoob_compactTestMartingale D η x T hh hhK hhU
  have hM : Martingale M ℱ Q :=
    (martingale_continuousLinearMap ℱ F hF Complex.ofRealCLM).add
      (martingale_continuousLinearMap ℱ H hH L)
  have hFe := ae_strictDoobCompactTestProcess_spec D η x T (hf.of_le (by simp)) hfU
  have hHe := ae_strictDoobCompactTestProcess_spec D η x T (hh.of_le (by simp)) hhU
  have hMc : ∀ᵐ w ∂Q, Continuous (fun u => M u w) := by
    filter_upwards [hFe,hHe] with w hf hh
    exact (Complex.continuous_ofReal.comp hf.1).add ((Complex.continuous_ofReal.comp hh.1).const_mul _)
  obtain ⟨CF,hFb⟩ := ae_bounded_strictDoobCompactTestProcess D η x T (hf.of_le (by simp)) hfK hfU
  obtain ⟨CH,hHb⟩ := ae_bounded_strictDoobCompactTestProcess D η x T (hh.of_le (by simp)) hhK hhU
  have hMb : ∀ᵐ w ∂Q, ∀ u, ‖M u w‖ ≤ CF+CH := by
    filter_upwards [hFb,hHb] with w hf hh u
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real]
    exact add_le_add (hf _) (hh _)
  let R := closedExitStopped q T M
  have hR : Martingale R ℱ Q := martingale_closedExitStopped ℱ q hQa hQc T M hM hMc (CF+CH) hMb
  have hRe := ae_closedExitStopped_eq q T hQc M hMc
  have hRc : ∀ᵐ w ∂Q, Continuous (fun u => R u w) := by
    filter_upwards [hRe,hMc] with w he hc
    have hEq : (fun u => R u w) = fun u => M (min u (ρ w)) w := funext he
    rw [hEq]
    exact hc.comp (continuous_id.min continuous_const)
  have hRb : ∀ᵐ w ∂Q, ∀ u, ‖R u w‖ ≤ CF+CH := by
    filter_upwards [hRe,hMb] with w hEq hb u
    rw [show R u w = _ from hEq u]
    exact hb _
  have hTest (z : Fin N → ℝ) (hz : z ∈ K) :
      (f z : ℂ) + Complex.I * (h z : ℂ) = Complex.exp ((g z : ℂ)*Complex.I) := by
    rw [(hfKnear z hz).eq_of_nhds,(hhKnear z hz).eq_of_nhds,Complex.exp_ofReal_mul_I]
    ring
  have hGen (u : ℝ≥0) (w : Fin N → Ω) (hu : X u w ∈ K) :
      (unscaledInteractingGenerator η f (X u w) : ℂ) +
        Complex.I * (unscaledInteractingGenerator η h (X u w) : ℂ) = -(b u w * U u w) := by
    rw [unscaledInteractingGenerator_congr_of_eventuallyEq η (hfKnear _ hu),
      unscaledInteractingGenerator_congr_of_eventuallyEq η (hhKnear _ hu)]
    rw [unscaledInteractingGenerator_cos_particleLogPhase η θ x.val (hKU hu),
      unscaledInteractingGenerator_sin_particleLogPhase η θ x.val (hKU hu)]
    unfold b U strictDoobUncompensatedPhase
    rw [Complex.exp_ofReal_mul_I]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, rate, gaussianRate, κ,
      strictDoobPhaseRate,X,add_comm] <;> ring
  have hRspec : ∀ᵐ w ∂Q, ∀ u,
      R u w = U (min u (ρ w)) w -
        (∫ r in Ioc (0:ℝ) ((min u (ρ w)):ℝ), -(b r.toNNReal w * U r.toNNReal w)) := by
    filter_upwards [hRe,hFe,hHe,hPathK,ae_strictDoobCappedRow D η x T] with w he hfPath hhPath hKpath hX u
    let v := min u (ρ w)
    have hvρ : v ≤ ρ w := min_le_right _ _
    have hvT : v ≤ T := hvρ.trans (boundedClosedExitTime_le q T w)
    have hFv := hfPath.2 v
    have hHv := hhPath.2 v
    rw [min_eq_left hvT] at hFv hHv
    change F v w = _ at hFv
    change H v w = _ at hHv
    have hFv' : F v w = f (X v w) -
        ∫ r in Ioc (0:ℝ) (v:ℝ), unscaledInteractingGenerator η f (X r.toNNReal w) := by
      rw [hFv]
      congr 1
      · simp [X,strictDoobCappedRow,min_eq_left hvT]
      · apply setIntegral_congr_fun measurableSet_Ioc
        intro r hr
        simp [X,strictDoobCappedRow,min_eq_left ((Real.toNNReal_le_iff_le_coe.mpr hr.2).trans hvT)]
    have hHv' : H v w = h (X v w) -
        ∫ r in Ioc (0:ℝ) (v:ℝ), unscaledInteractingGenerator η h (X r.toNNReal w) := by
      rw [hHv]
      congr 1
      · simp [X,strictDoobCappedRow,min_eq_left hvT]
      · apply setIntegral_congr_fun measurableSet_Ioc
        intro r hr
        simp [X,strictDoobCappedRow,min_eq_left ((Real.toNNReal_le_iff_le_coe.mpr hr.2).trans hvT)]
    let Lf (r : ℝ) := unscaledInteractingGenerator η f (X r.toNNReal w)
    let Lh (r : ℝ) := unscaledInteractingGenerator η h (X r.toNNReal w)
    have hfc : Continuous Lf := (continuous_unscaledInteractingGenerator_of_tsupport_subset η (hf.of_le (by simp)) hfU).comp
      (hX.1.comp continuous_real_toNNReal)
    have hhc : Continuous Lh := (continuous_unscaledInteractingGenerator_of_tsupport_subset η (hh.of_le (by simp)) hhU).comp
      (hX.1.comp continuous_real_toNNReal)
    have hIof (F : ℝ → ℝ) (hF : Continuous F) :
        ((∫ r in Ioc (0:ℝ) (v:ℝ), F r : ℝ):ℂ) =
          ∫ r in Ioc (0:ℝ) (v:ℝ), (F r : ℂ) := by
      exact (Complex.ofRealCLM.integral_comp_comm ((hF.intervalIntegrable 0 v).1)).symm
    have hSum :
        ((∫ r in Ioc (0:ℝ) (v:ℝ), Lf r : ℝ):ℂ) +
          Complex.I * ((∫ r in Ioc (0:ℝ) (v:ℝ), Lh r : ℝ):ℂ) =
        ∫ r in Ioc (0:ℝ) (v:ℝ), -(b r.toNNReal w * U r.toNNReal w) := by
      rw [hIof Lf hfc,hIof Lh hhc,← integral_const_mul]
      have hiF : IntegrableOn (fun r : ℝ => (Lf r : ℂ)) (Ioc 0 (v:ℝ)) :=
        ((Complex.continuous_ofReal.comp hfc).intervalIntegrable 0 v).1
      have hiH : IntegrableOn (fun r : ℝ => Complex.I * (Lh r : ℂ)) (Ioc 0 (v:ℝ)) :=
        (((Complex.continuous_ofReal.comp hhc).const_mul _).intervalIntegrable 0 v).1
      rw [← integral_add hiF hiH]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      exact hGen r.toNNReal w (hKpath _ ((Real.toNNReal_le_iff_le_coe.mpr hr.2).trans hvρ))
    rw [show R u w = M v w from he u]
    change (F v w : ℂ) + Complex.I * (H v w : ℂ) = U v w -
      (∫ r in Ioc (0:ℝ) (v:ℝ), -(b r.toNNReal w * U r.toNNReal w))
    rw [hFv',hHv']
    simp only [Complex.ofReal_sub]
    have hUe : (f (X v w) : ℂ) + Complex.I * (h (X v w) : ℂ) = U v w := hTest _ (hKpath v hvρ)
    change (f (X v w) : ℂ) - _ + Complex.I * ((h (X v w) : ℂ) - _) = _
    linear_combination hUe - hSum
  have hAc : MeasurableSet[ℱ s] A := by
    change MeasurableSet[independentAffineDriverFiltration D N (min s T)] A
    rwa [min_eq_left (hst.trans ht)]
  have hphase := setIntegral_closedExit_phase_eq ℱ q hQa hQc T b U V R hBa hUa hVa
    hBc hUc hVc hVd hR hRc (rate+Kκ) 1 (Real.exp (rate*(T:ℝ))) (CF+CH)
    hBbound hUbound hVbound hRb hRspec hst A hAc
  dsimp only at hphase
  have hEq (u : ℝ≥0) :
      (∫ w in A, V (min u (ρ w)) w * U (min u (ρ w)) w ∂Q) =
        ∫ w in A, logPhaseTest D η x T θ (min u (ρ w)) w ∂Q := by
    apply integral_congr_ae
    exact ae_restrict_of_ae ((ae_strictDoobPhase_mul_eq_logNoise D η x T θ rate).mono fun w hw => hw _)
  exact (hEq t).symm.trans (hphase.trans (hEq s))


set_option maxHeartbeats 1400000 in
private theorem setIntegral_logPhaseTest_eq (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) (T : ℝ≥0) (hT : 0 < T)
    (θ : Fin N → ℝ) {s t : ℝ≥0} (hst : s ≤ t) (ht : t ≤ T)
    (A : Set (Fin N → Ω)) (hA : MeasurableSet[independentAffineDriverFiltration D N s] A) :
    (∫ w in A, logPhaseTest D η x T θ t w ∂strictDoobHorizonLaw D η x T) =
      ∫ w in A, logPhaseTest D η x T θ s w ∂strictDoobHorizonLaw D η x T := by
  let Q := strictDoobHorizonLaw D η x T
  letI : IsProbabilityMeasure Q := isProbabilityMeasure_strictDoobHorizonLaw D η x T hT
  let ℱ := independentAffineDriverFiltration D N
  let G := logPhaseTest D η x T θ
  let q (n : ℕ) := strictDoobCompactSensor D η x T n
  let ρ (n : ℕ) := strictDoobCompactExit D η x T n
  let F (n : ℕ) (u : ℝ≥0) (w : Fin N → Ω) := G (min u (ρ n w)) w
  have hGa : StronglyAdapted ℱ G := stronglyAdapted_logPhaseTest D η x T θ
  have hGc : ∀ᵐ w ∂Q, Continuous (fun t => G t w) := ae_continuous_logPhaseTest D η x T θ
  have hqa (n : ℕ) : StronglyAdapted ℱ (q n) := fun u =>
    (stronglyAdapted_strictDoobCompactSensor D η x T n u).mono (ℱ.mono (min_le_left _ _))
  have hqc (n : ℕ) : ∀ᵐ w ∂Q, Continuous (fun u => q n u w) :=
    ae_continuous_strictDoobCompactSensor D η x T n
  have hFm (n : ℕ) (u : ℝ≥0) : AEStronglyMeasurable (F n u) Q :=
    (((stronglyAdapted_closedExitStopped ℱ (q n) (hqa n) T G hGa u).mono
      (ℱ.le u)).aestronglyMeasurable).congr
      ((ae_closedExitStopped_eq (q n) T (hqc n) G hGc).mono fun _ h => h u)
  have hBound (n : ℕ) (u : ℝ≥0) (w : Fin N → Ω) :
      ‖F n u w‖ ≤ Real.exp (gaussianRate θ * (T:ℝ)) := by
    rw [show ‖F n u w‖ = _ from norm_logPhaseTest D η x T θ _ _, Real.exp_le_exp]
    apply mul_le_mul_of_nonneg_left _ (gaussianRate_nonneg θ)
    exact_mod_cast (min_le_right u (ρ n w)).trans (boundedClosedExitTime_le (q n) T w)
  have hLim (u : ℝ≥0) (hu : u ≤ T) :
      Tendsto (fun n => ∫ w in A, F n u w ∂Q) atTop (𝓝 (∫ w in A, G u w ∂Q)) := by
    apply tendsto_integral_of_dominated_convergence
      (fun _ => Real.exp (gaussianRate θ * (T:ℝ))) (fun n => (hFm n u).restrict)
      (integrable_const _) (fun n => ae_of_all _ (hBound n u))
    apply ae_restrict_of_ae
    filter_upwards [ae_eventually_strictDoobCompactExit_eq D η x T] with w hw
    apply tendsto_const_nhds.congr'
    filter_upwards [hw] with n hn
    simp only [F, show ρ n w = T from hn, min_eq_left hu]
  have hx : ∀ᶠ n : ℕ in atTop, x.val ∈ strictInterior N n := by
    have h : ({x.val} : Set (Fin N → ℝ)) ⊆ strictPositiveFiniteChamber N := by
      simpa using x.property
    filter_upwards [eventually_subset_strictInterior isCompact_singleton h] with n hn
    exact hn (mem_singleton _)
  have he : (fun n => ∫ w in A, F n t w ∂Q) =ᶠ[atTop] fun n => ∫ w in A, F n s w ∂Q :=
    hx.mono fun n hn => setIntegral_logPhaseTest_compactExit D η x T hT θ n hn hst ht A hA
  exact tendsto_nhds_unique (hLim t ht) ((hLim s (hst.trans ht)).congr' he.symm)

private theorem logPhaseTest_components (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) (T : ℝ≥0) (θ : Fin N → ℝ)
    (u : ℝ≥0) (w : Fin N → Ω) :
    let p := ∑ i, θ i * strictDoobLogNoise D η x T u w i
    let c := Real.exp ((∑ i, θ i ^ 2) * (u:ℝ) / 2)
    (logPhaseTest D η x T θ u w).re = c * Real.cos p ∧
      (logPhaseTest D η x T θ u w).im = c * Real.sin p := by
  dsimp only
  have he : gaussianRate θ * (u:ℝ) = (∑ i, θ i ^ 2) * (u:ℝ) / 2 := by
    unfold gaussianRate
    ring
  let a : ℝ := (∑ i, θ i ^ 2) * (u:ℝ) / 2
  let p : ℝ := ∑ i, θ i * strictDoobLogNoise D η x T u w i
  rw [logPhaseTest, he]
  change (Complex.exp ((a:ℂ)+(p:ℂ)*Complex.I)).re = Real.exp a * Real.cos p ∧
    (Complex.exp ((a:ℂ)+(p:ℂ)*Complex.I)).im = Real.exp a * Real.sin p
  rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_ofReal_mul_I]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero, mul_one, zero_add,
    add_zero, sub_zero]
  exact ⟨True.intro,True.intro⟩

/-- The normalized log residual has joint standard Gaussian increments up
to the deterministic horizon, independently of the original full past. -/
theorem strictDoobLogNoise_increment (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) (T : ℝ≥0) (hT : 0 < T)
    {s t : ℝ≥0} (hst : s ≤ t) (ht : t ≤ T) :
    let Q := strictDoobHorizonLaw D η x T
    let Y := strictDoobLogNoise D η x T
    HasLaw (fun w => Y t w - Y s w) (Measure.pi (fun _ : Fin N => gaussianReal 0 (t-s))) Q ∧
      Indep (MeasurableSpace.comap (fun w => Y t w - Y s w) inferInstance)
        (independentAffineDriverFiltration D N s) Q := by
  dsimp only
  let Q := strictDoobHorizonLaw D η x T
  letI : IsProbabilityMeasure Q := isProbabilityMeasure_strictDoobHorizonLaw D η x T hT
  let ℱ := independentAffineDriverFiltration D N
  apply gaussianIncrement_of_trig_setIntegral ℱ (strictDoobLogNoise D η x T)
    (stronglyAdapted_strictDoobLogNoise D η x T) hst
  · intro θ A hA
    let G := logPhaseTest D η x T θ
    have h (u : ℝ≥0) : Integrable (G u) (Q.restrict A) :=
      (integrable_const (Real.exp (gaussianRate θ * (u:ℝ)))).mono'
        (((stronglyAdapted_logPhaseTest D η x T θ u).mono (ℱ.le u)).aestronglyMeasurable.restrict)
        (ae_of_all _ fun w => (norm_logPhaseTest D η x T θ u w).le)
    have he := setIntegral_logPhaseTest_eq D η x T hT θ hst ht A hA
    have hR := congrArg Complex.reCLM he
    change Complex.reCLM (∫ w in A, G t w ∂Q) = Complex.reCLM (∫ w in A, G s w ∂Q) at hR
    rw [← Complex.reCLM.integral_comp_comm (h t), ← Complex.reCLM.integral_comp_comm (h s)] at hR
    have hr (u : ℝ≥0) (w : Fin N → Ω) := (logPhaseTest_components D η x T θ u w).1
    simpa only [Complex.reCLM_apply,Function.comp_def,G,hr] using hR
  · intro θ A hA
    let G := logPhaseTest D η x T θ
    have h (u : ℝ≥0) : Integrable (G u) (Q.restrict A) :=
      (integrable_const (Real.exp (gaussianRate θ * (u:ℝ)))).mono'
        (((stronglyAdapted_logPhaseTest D η x T θ u).mono (ℱ.le u)).aestronglyMeasurable.restrict)
        (ae_of_all _ fun w => (norm_logPhaseTest D η x T θ u w).le)
    have he := setIntegral_logPhaseTest_eq D η x T hT θ hst ht A hA
    have hI := congrArg Complex.imCLM he
    change Complex.imCLM (∫ w in A, G t w ∂Q) = Complex.imCLM (∫ w in A, G s w ∂Q) at hI
    rw [← Complex.imCLM.integral_comp_comm (h t), ← Complex.imCLM.integral_comp_comm (h s)] at hI
    have hi (u : ℝ≥0) (w : Fin N → Ω) := (logPhaseTest_components D η x T θ u w).2
    simpa only [Complex.imCLM_apply,Function.comp_def,G,hi] using hI

end ISDE.Finite
