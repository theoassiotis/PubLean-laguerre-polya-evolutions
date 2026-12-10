import GLNSpde.Entire.GLFiniteResidualMartingales
import GLNSpde.Entire.GLResidualLimitConvergence
import ISDE.Characteristic.LocalResidualMartingales

/-! The stopped positive GL particle martingales pass to the enhanced law
in its canonical filtration. The proof uses the ISDE route identified before
Proposition 2.20 of arXiv:2605.06429v1 and the checked Skorokhod and stopped
event tests from Section 4.2 of arXiv:2408.00717v2. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace GLNSpde

open ISDE
open LaguerreGeneral.Internal

private def stopGLResidual (τ : Path OmegaPlus → Time) (M : Time → Path OmegaPlus → ℝ)
    (t : Time) (p : Path OmegaPlus) : ℝ :=
  M (min t (τ p)) p

private def GLResidualPastTests (μ : Measure (Path OmegaPlus))
    (M : Time → Path OmegaPlus → ℝ) : Prop :=
  (∀ t, Integrable (M t) μ) ∧
    ∀ s t, s ≤ t → ∀ A : Set (Path OmegaPlus), MeasurableSet[pathFiltration s] A →
      (∫ p in A, M t p ∂μ) = ∫ p in A, M s p ∂μ

private theorem glResidualPastTests_of_limit {Ω : Type*} [MeasurableSpace Ω]
    (c : Measure Ω) [IsProbabilityMeasure c]
    (pN : ℕ → Ω → Path OmegaPlus) (p : Ω → Path OmegaPlus)
    (hmN : ∀ n, AEMeasurable (pN n) c) (hm : AEMeasurable p c)
    (hp : ∀ᵐ w ∂c, Tendsto (fun n => pN n w) atTop (𝓝 (p w)))
    (ν : ℕ → Measure (Path OmegaPlus)) (μ : Measure (Path OmegaPlus))
    (hν : ∀ n, c.map (pN n) = ν n) (hμ : c.map p = μ)
    (Mn : ℕ → Time → Path OmegaPlus → ℝ) (M : Time → Path OmegaPlus → ℝ)
    (hM : ∀ t, AEMeasurable (M t) μ)
    (hC : ∀ t, ∀ᵐ w ∂c, Tendsto (fun n => Mn n t (pN n w)) atTop (𝓝 (M t (p w))))
    (D : ℝ) (hB : ∀ᶠ n in atTop, ∀ᵐ w ∂c, ∀ t, ‖Mn n t (pN n w)‖ ≤ D)
    (hN : ∀ᶠ n in atTop, GLResidualPastTests (ν n) (Mn n)) :
    GLResidualPastTests μ M := by
  have hStep (s t : Time) (hst : s ≤ t) :=
    coupled_stoppedObservables_setIntegral_eq c s pN p hmN hm hp ν μ hν hμ
      (fun n => Mn n t) (fun n => Mn n s) (M t) (M s)
      (hN.mono fun n hn => (hn.1 t).aemeasurable) (hN.mono fun n hn => (hn.1 s).aemeasurable)
      (hM t) (hM s) (hC t) (hC s) (fun _ => D) (integrable_const D)
      (hB.mono fun _ hb => hb.mono fun _ hw => ⟨hw t,hw s⟩)
      (hN.mono fun _ hn => hn.2 s t hst)
  exact ⟨fun t => (hStep t t le_rfl).1.1, fun s t hst => (hStep s t hst).2⟩

set_option maxHeartbeats 1000000 in
private theorem stoppedGLResidualMartingales_of_good_trace_level (θ : ℝ)
    (v : Draft.UpsilonPlus) (hv : Draft.strictPositive v.val.1)
    (K : ℕ) (R : ℝ) (T : Time) (hR : (gamma (positiveISDEOmega v) : ℝ) ≤ R)
    (S : Path OmegaPlus → Path ℝ)
    (hS : ∀ᵐ p ∂(positiveISDEPathLaw (glBoundaryPathFamily θ v)).toMeasure, ∀ t,
      S p t = residualTraceSize K (enhancedParticleResidual (-θ)) t p)
    (hGood : ∀ᵐ p ∂(positiveISDEPathLaw (glBoundaryPathFamily θ v)).toMeasure,
      ContinuousAt (cappedUpwardHitTime T R) (S p)) :
    let μ := (positiveISDEPathLaw (glBoundaryPathFamily θ v)).toMeasure
    let Y := enhancedParticleResidual (-θ)
    let q := residualTraceSensor K Y R
    (∀ i < K, Martingale (Finite.closedExitStopped q T (Y i)) pathFiltration μ) ∧
      ∀ i j, i < K → j < K → Martingale
        (Finite.closedExitStopped q T (compensatedResidualProduct Y i j)) pathFiltration μ := by
  let _ := polishSpace_path OmegaPlus
  let a (n : ℕ) : StrictWPlus (n+1) :=
    ⟨positiveApproximation v n, positiveApproximation_strict v hv n⟩
  let ν (n : ℕ) := glFiniteEnhancedISDELaw θ (a n).val
  let μLaw := positiveISDEPathLaw (glBoundaryPathFamily θ v)
  let μ := μLaw.toMeasure
  let Y := enhancedParticleResidual (-θ)
  let Yn := glFiniteEmbeddedResidual θ
  let q := residualTraceSensor K Y R
  let qN (n : ℕ) := residualTraceSensor K (Yn n) R
  let τ := boundedClosedExitTime q T
  let τN (n : ℕ) := boundedClosedExitTime (qN n) T
  have hYa (i : ℕ) : StronglyAdapted pathFiltration (Y i) :=
    stronglyAdapted_enhancedParticleResidual (-θ) i
  have hYnA (n i : ℕ) : StronglyAdapted pathFiltration (Yn n i) :=
    stronglyAdapted_glFiniteEmbeddedResidual θ n i
  have hStrictL : ∀ᵐ p ∂μ, ∀ t, IsStrict (particles (p t)) := ae_glBoundaryISDELaw_strict θ v hv
  have hStrictN (n : ℕ) : ∀ᵐ p ∂(ν n).toMeasure,
      embedPath (takeFinitePath (n+1) p) = p ∧
        ∀ t, (takeFinitePath (n+1) p t).val ∈ Finite.strictPositiveFiniteChamber (n+1) :=
    ae_glFiniteEnhancedISDELaw_exactImage_strict θ (a n)
  have hYc : ∀ᵐ p ∂μ, ∀ i, Continuous (fun t => Y i t p) :=
    hStrictL.mono fun p hp i => continuous_enhancedParticleResidual_along_strict (-θ) i p hp
  have hYnC (n : ℕ) : ∀ᵐ p ∂(ν n).toMeasure, ∀ i, Continuous (fun t => Yn n i t p) :=
    (hStrictN n).mono fun p hp i =>
      continuous_glFiniteEmbeddedResidual_of_strict θ n i p (fun t => (hp.2 t).1)
  have hqC : ∀ᵐ p ∂μ, Continuous (fun t => q t p) :=
    hYc.mono fun p hp => continuous_residualTraceSensor K Y p (fun i _ => hp i) R
  have hqnC (n : ℕ) : ∀ᵐ p ∂(ν n).toMeasure, Continuous (fun t => qN n t p) :=
    (hYnC n).mono fun p hp => continuous_residualTraceSensor K (Yn n) p (fun i _ => hp i) R
  have hBnd (n : ℕ) : ∀ᵐ p ∂(ν n).toMeasure, ∀ r ≤ τN n p,
      (∀ i < K, ‖Yn n i r p‖ ≤ R) ∧ (gamma (p r) : ℝ) ≤ R := by
    filter_upwards [hYnC n, ae_glFiniteEnhancedISDELaw_approx_initial_trace θ v n] with p hc h0 r hr
    exact residualTraceSize_bounds K (Yn n) p (fun i _ => hc i)
      (fun i _ => glFiniteEmbeddedResidual_zero θ n i p) (h0.symm ▸ hR) T r hr
  have hR₀ : 0 ≤ R := (gamma (positiveISDEOmega v)).coe_nonneg.trans hR
  have hTests (i j : ℕ) :
      ∀ᶠ n in atTop, GLResidualPastTests (ν n).toMeasure (stopGLResidual (τN n) (Yn n i)) ∧
        GLResidualPastTests (ν n).toMeasure
          (stopGLResidual (τN n) (compensatedResidualProduct (Yn n) i j)) := by
    filter_upwards [eventually_ge_atTop i, eventually_ge_atTop j] with n hin hjn
    have hParticle : ∀ᵐ p ∂(ν n).toMeasure, ∀ r ≤ τN n p,
        ∀ k < n + 1, ‖(particles (p r)).val k‖ ≤ (R.toNNReal : ℝ) := by
      filter_upwards [hBnd n] with p hp r hr k _
      rw [Real.coe_toNNReal _ hR₀]
      exact (norm_particle_le_trace (p r) k).trans (hp r hr).2
    exact glFiniteEnhancedISDELaw_stoppedResiduals_setIntegral_eq θ n (a n) (qN n)
      (stronglyAdapted_residualTraceSensor K (Yn n) (hYnA n) R) (hqnC n) T R.toNNReal hParticle
      i j (Nat.lt_succ_of_le hin) (Nat.lt_succ_of_le hjn)
  have hWeak : Tendsto ν atTop (𝓝 μLaw) :=
    tendsto_glFiniteEnhancedISDELaw θ v (positiveApproximation v) (tendsto_positiveApproximation v)
  obtain ⟨c, hν, hc, hconv⟩ := Skorokhod.exists_coupling_of_weak_tendsto ν μLaw hWeak
  let W := (ℕ → Path OmegaPlus) × Path OmegaPlus
  let pN (n : ℕ) (w : W) := w.1 n
  let p (w : W) := w.2
  have hmN (n : ℕ) : Measurable (pN n) := (measurable_pi_apply n).comp measurable_fst
  have hm : Measurable p := measurable_snd
  have hνm (n : ℕ) : c.toMeasure.map (pN n) = (ν n).toMeasure := by
    rw [← ProbabilityMeasure.toMeasure_map, hν n]
  have hμm : c.toMeasure.map p = μ := by
    rw [← ProbabilityMeasure.toMeasure_map, hc]
  have hAll :
      ∀ᵐ w ∂c.toMeasure,
        (∀ n, embedPath (takeFinitePath (n+1) (pN n w)) = pN n w ∧
          ∀ t, (takeFinitePath (n+1) (pN n w) t).val ∈ Finite.strictPositiveFiniteChamber (n+1)) ∧
        (∀ t, IsStrict (particles (p w t))) ∧
        (∀ t, S (p w) t = residualTraceSize K Y t (p w)) ∧
        ContinuousAt (cappedUpwardHitTime T R) (S (p w)) := by
    refine (ae_all_iff.mpr (fun n => ae_of_ae_map (hmN n).aemeasurable ((hνm n).symm ▸ hStrictN n))).and ?_
    have h : ∀ᵐ x ∂μ, (∀ t, IsStrict (particles (x t))) ∧
        (∀ t, S x t = residualTraceSize K Y t x) ∧ ContinuousAt (cappedUpwardHitTime T R) (S x) :=
      hStrictL.and (hS.and hGood)
    rw [← hμm] at h
    exact ae_of_ae_map hm.aemeasurable h
  have hStop (i : ℕ) (t : Time) :
      ∀ᵐ w ∂c.toMeasure,
        Tendsto (fun n => stopGLResidual (τN n) (Yn n i) t (pN n w)) atTop
          (𝓝 (stopGLResidual τ (Y i) t (p w))) ∧
        ∀ j, Tendsto (fun n => stopGLResidual (τN n) (enhancedParticleBracket i j) t (pN n w))
          atTop (𝓝 (stopGLResidual τ (enhancedParticleBracket i j) t (p w))) := by
    filter_upwards [hconv,hAll] with w hw hData
    obtain ⟨hN,hL,hEqual,hGood⟩ := hData
    have hClock := tendsto_glFiniteResidualTraceClock θ K (p w) (fun n => pN n w) hw hL hN
      (S (p w)) hEqual T R hGood
    have hCap (n : ℕ) : τN n (pN n w) ≤ T := boundedClosedExitTime_le _ _ _
    refine ⟨?_,fun j => ?_⟩
    · exact tendsto_eval_min_of_uniformOn_prefix (Mn := fun n u => Yn n i u (pN n w))
        (M := fun u => Y i u (p w)) hCap hClock
        (continuous_enhancedParticleResidual_along_strict (-θ) i (p w) hL)
        (tendstoUniformlyOn_glFiniteEmbeddedResidual θ i (p w) (fun n => pN n w) hw T hL hN) t
    · exact tendsto_eval_min_of_uniformOn_prefix
        (Mn := fun n u => enhancedParticleBracket i j u (pN n w))
        (M := fun u => enhancedParticleBracket i j u (p w)) hCap hClock
        (continuous_enhancedParticleBracket_in_time i j (p w))
        (tendstoUniformlyOn_enhancedParticleBracket i j (p w) (fun n => pN n w) hw T) t
  have hTransfer (Mn : ℕ → Time → Path OmegaPlus → ℝ) (M : Time → Path OmegaPlus → ℝ)
      (hMa : StronglyAdapted pathFiltration M) (hMc : ∀ᵐ p ∂μ, Continuous (fun t => M t p))
      (hConv : ∀ t, ∀ᵐ w ∂c.toMeasure,
        Tendsto (fun n => stopGLResidual (τN n) (Mn n) t (pN n w)) atTop
          (𝓝 (stopGLResidual τ M t (p w))))
      (D : ℝ) (hB : ∀ n, ∀ᵐ p ∂(ν n).toMeasure, ∀ t, ‖stopGLResidual (τN n) (Mn n) t p‖ ≤ D)
      (hN : ∀ᶠ n in atTop, GLResidualPastTests (ν n).toMeasure (stopGLResidual (τN n) (Mn n))) :
      Martingale (Finite.closedExitStopped q T M) pathFiltration μ := by
    have hmStop := aemeasurable_stopped_residualTrace K Y hYa
      (hYc.mono fun _ hp i _ => hp i) R T M hMa hMc
    have hB' : ∀ᶠ n in atTop, ∀ᵐ w ∂c.toMeasure, ∀ t, ‖stopGLResidual (τN n) (Mn n) t (pN n w)‖ ≤ D :=
      Eventually.of_forall fun n => ae_of_ae_map (hmN n).aemeasurable ((hνm n).symm ▸ hB n)
    have h := glResidualPastTests_of_limit c.toMeasure pN p
      (fun n => (hmN n).aemeasurable) hm.aemeasurable hconv
      (fun n => (ν n).toMeasure) μ hνm hμm
      (fun n => stopGLResidual (τN n) (Mn n)) (stopGLResidual τ M) hmStop hConv D hB' hN
    exact martingale_closedExitStopped_of_raw q (stronglyAdapted_residualTraceSensor K Y hYa R)
      hqC T M hMa hMc h.1 h.2
  refine ⟨fun i hi => ?_, fun i j hi hj => ?_⟩
  · apply hTransfer (fun n => Yn n i) (Y i) (hYa i) (hYc.mono fun _ hp => hp i)
      (fun t => (hStop i t).mono fun _ h => h.1) R _ ((hTests i i).mono fun _ h => h.1)
    intro n
    filter_upwards [hBnd n] with p hp t
    exact (hp _ (min_le_right _ _)).1 i hi
  · let Vn (n : ℕ) := compensatedResidualProduct (Yn n) i j
    let V := compensatedResidualProduct Y i j
    have hVconv (t : Time) : ∀ᵐ w ∂c.toMeasure,
        Tendsto (fun n => stopGLResidual (τN n) (Vn n) t (pN n w)) atTop
          (𝓝 (stopGLResidual τ V t (p w))) := by
      filter_upwards [hStop i t,hStop j t] with w hI hJ
      exact (hI.1.mul hJ.1).sub (hI.2 j)
    apply hTransfer Vn V (stronglyAdapted_compensatedResidualProduct Y hYa i j)
      (hYc.mono fun p h => continuous_compensatedResidualProduct Y i j p (h i) (h j))
      hVconv (R^2+R^2*(T:ℝ)) _ ((hTests i j).mono fun _ h => h.2)
    intro n
    filter_upwards [hBnd n] with p hp t
    let r := min t (τN n p)
    have hr : r ≤ τN n p := min_le_right _ _
    have hrT : r ≤ T := hr.trans (boundedClosedExitTime_le _ _ _)
    have hProd : ‖Yn n i r p * Yn n j r p‖ ≤ R^2 := by
      rw [norm_mul, pow_two]
      exact mul_le_mul ((hp r hr).1 i hi) ((hp r hr).1 j hj) (norm_nonneg _) hR₀
    have hBracket := norm_enhancedParticleBracket_le_of_trace_bound i j p r
      (fun u hu => (hp u (hu.trans hr)).2)
    exact (norm_sub_le _ _).trans (add_le_add hProd
      (hBracket.trans (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hrT) (sq_nonneg R))))

/-- The stopped martingale and compensated product identities pass to the
actual GL boundary law, with a common exhausting localization for each
finite prefix. -/
theorem glBoundaryISDELaw_hasLocalResidualMartingales (θ : ℝ) (v : Draft.UpsilonPlus)
    (hv : Draft.strictPositive v.val.1) (K : ℕ) :
    HasLocalResidualMartingales (-θ) K (positiveISDEPathLaw (glBoundaryPathFamily θ v)).toMeasure := by
  let μ := (positiveISDEPathLaw (glBoundaryPathFamily θ v)).toMeasure
  let Y := enhancedParticleResidual (-θ)
  have hStrict := ae_glBoundaryISDELaw_strict θ v hv
  obtain ⟨S,hSm,hS⟩ := exists_residualTraceSizeVersion (μ := μ) K Y
    (stronglyAdapted_enhancedParticleResidual (-θ))
    (hStrict.mono fun p hp i _ => continuous_enhancedParticleResidual_along_strict (-θ) i p hp)
  obtain ⟨_, R₀, _, _, hMono₀, _, hInf₀, hGood₀⟩ :=
    exists_good_cappedHitTime_sequences μ S hSm.aemeasurable (fun m : ℕ => (m:Time))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hInf₀.eventually (eventually_ge_atTop (gamma (positiveISDEOmega v) : ℝ)))
  let R (m : ℕ) := R₀ (m+N)
  have hInf : Tendsto R atTop atTop :=
    hInf₀.comp (tendsto_atTop_mono (fun m => Nat.le_add_right m N) tendsto_id)
  have hGood (m : ℕ) := hGood₀.mono fun p hp => (hp (m+N) m).2
  have hMart (m : ℕ) := stoppedGLResidualMartingales_of_good_trace_level θ v hv K (R m)
    (m:Time) (hN _ (Nat.le_add_left N m)) S hS (hGood m)
  refine ⟨R, hMono₀.comp (fun _ _ h => Nat.add_lt_add_right h N), hInf, ?_,
    fun m => (hMart m).1, fun m => (hMart m).2⟩
  filter_upwards [hS, ae_glBoundaryISDELaw_initial θ v] with p hp hInit
  refine ⟨fun m => hInit.symm ▸ hN _ (Nat.le_add_left N m), ?_⟩
  have he (m : ℕ) := rawResidualClock_eq_cappedUpwardHitTime K Y p (S p) hp (m:Time) (R m)
  exact (tendsto_atTop_cappedUpwardHitTime (S p) hInf tendsto_natCast_atTop_atTop).congr
    (fun m => (he m).symm)

end GLNSpde
