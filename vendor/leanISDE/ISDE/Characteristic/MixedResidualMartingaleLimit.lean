import ISDE.Characteristic.LocalResidualMartingales
import ISDE.Characteristic.MixedFiniteResidualConvergence

/-! The stopped Skorokhod passage of §4.2 for the random initial laws
used in Theorem 1.9. The initial trace may be unbounded. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace ISDE

open LaguerreGeneral.Internal

/-- Exact integrability and event tests for a uniformly bounded stopped
observable on the natural path filtration. -/
def BoundedCanonicalMartingaleTests (μ : Measure (Path OmegaPlus))
    (M : Time → Path OmegaPlus → ℝ) (C : ℝ) : Prop :=
  (∀ t, Integrable (M t) μ) ∧
  (∀ s t, s ≤ t → ∀ A : Set (Path OmegaPlus), MeasurableSet[pathFiltration s] A →
    (∫ p in A, M t p ∂μ) = ∫ p in A, M s p ∂μ) ∧
  ∀ᵐ p ∂μ, ∀ t, ‖M t p‖ ≤ C

private def stopOn (τ : Path OmegaPlus → Time) (M : Time → Path OmegaPlus → ℝ)
    (t : Time) (p : Path OmegaPlus) : ℝ :=
  M (min t (τ p)) p

/-- Both finite observables satisfy the literal canonical path tests.
The bounds hold even on mass levels below the initial trace, where
the stop occurs at time zero. -/
def HasBoundedFiniteResidualTests (η : ℝ) (ν : ℕ → ProbabilityMeasure (Path OmegaPlus)) : Prop :=
  ∀ K R, 0 ≤ R → ∀ (T : Time) i j, i < K → j < K →
    ∀ᶠ n in atTop,
      let Y := finiteEmbeddedResidual η n
      let τ := boundedClosedExitTime (residualTraceSensor K Y R) T
      BoundedCanonicalMartingaleTests (ν n).toMeasure (stopOn τ (Y i)) R ∧
      BoundedCanonicalMartingaleTests (ν n).toMeasure
        (stopOn τ (compensatedResidualProduct Y i j)) (R^2*(1+(T:ℝ)))

/-- Local residual martingales for a strict initial law with possibly
unbounded initial trace. The continuous stopped versions use actual
canonical past events, and the raw clocks exhaust almost surely. -/
def HasExhaustingLocalResidualMartingales (η : ℝ) (K : ℕ) (μ : Measure (Path OmegaPlus)) : Prop :=
  let Y := enhancedParticleResidual η
  ∃ R : ℕ → ℝ, (∀ m, 0 < R m) ∧ StrictMono R ∧ Tendsto R atTop atTop ∧
    (∀ᵐ p ∂μ, Tendsto
      (fun m => boundedClosedExitTime (residualTraceSensor K Y (R m)) (m:Time) p) atTop atTop) ∧
    (∀ m i, i < K → Martingale (Finite.closedExitStopped
      (residualTraceSensor K Y (R m)) (m:Time) (Y i)) pathFiltration μ) ∧
    ∀ m i j, i < K → j < K →
      Martingale (Finite.closedExitStopped
        (residualTraceSensor K Y (R m)) (m:Time) (compensatedResidualProduct Y i j))
        pathFiltration μ

private theorem mixedStoppedResidualMartingales_of_good_trace_level {η : ℝ}
    (ν : ℕ → ProbabilityMeasure (Path OmegaPlus)) (μ : ProbabilityMeasure (Path OmegaPlus))
    (hWeak : Tendsto ν atTop (𝓝 μ))
    (hN : ∀ n, ∀ᵐ p ∂(ν n).toMeasure, embedPath (takeFinitePath (n+1) p) = p ∧
      ∀ i, Continuous (fun t => finiteEmbeddedResidual η n i t p))
    (hStrict : ∀ᵐ p ∂μ.toMeasure, ∀ t, IsStrict (particles (p t)))
    (hTests : HasBoundedFiniteResidualTests η ν) (K : ℕ) (R : ℝ) (T : Time)
    (hR : 0 ≤ R) (S : Path OmegaPlus → Path ℝ)
    (hS : ∀ᵐ p ∂μ.toMeasure, ∀ t, S p t = residualTraceSize K (enhancedParticleResidual η) t p)
    (hGood : ∀ᵐ p ∂μ.toMeasure, ContinuousAt (cappedUpwardHitTime T R) (S p)) :
    let Y := enhancedParticleResidual η
    let q := residualTraceSensor K Y R
    (∀ i < K, Martingale (Finite.closedExitStopped q T (Y i)) pathFiltration μ.toMeasure) ∧
    ∀ i j, i < K → j < K → Martingale (Finite.closedExitStopped q T (compensatedResidualProduct Y i j))
      pathFiltration μ.toMeasure := by
  let _ := polishSpace_path OmegaPlus
  let Y := enhancedParticleResidual η
  let Yn := finiteEmbeddedResidual η
  let q := residualTraceSensor K Y R
  let τ := boundedClosedExitTime q T
  let τN (n : ℕ) := boundedClosedExitTime (residualTraceSensor K (Yn n) R) T
  have hYa (i : ℕ) : StronglyAdapted pathFiltration (Y i) := stronglyAdapted_enhancedParticleResidual η i
  have hYc : ∀ᵐ p ∂μ.toMeasure, ∀ i, Continuous (fun t => Y i t p) :=
    hStrict.mono fun p hp i => continuous_enhancedParticleResidual_along_strict η i p hp
  have hqC : ∀ᵐ p ∂μ.toMeasure, Continuous (fun t => q t p) :=
    hYc.mono fun p hp => continuous_residualTraceSensor K Y p (fun i _ => hp i) R
  obtain ⟨c,hν,hμ,hConv⟩ := Skorokhod.exists_coupling_of_weak_tendsto ν μ hWeak
  let W := (ℕ → Path OmegaPlus) × Path OmegaPlus
  let pN (n : ℕ) (w : W) := w.1 n
  let p (w : W) := w.2
  have hmN (n : ℕ) : Measurable (pN n) := (measurable_pi_apply n).comp measurable_fst
  have hm : Measurable p := measurable_snd
  have hνm (n : ℕ) : c.toMeasure.map (pN n) = (ν n).toMeasure := by
    rw [← ProbabilityMeasure.toMeasure_map, hν n]
  have hμm : c.toMeasure.map p = μ.toMeasure := by
    rw [← ProbabilityMeasure.toMeasure_map, hμ]
  have hInput :
      ∀ᵐ w ∂c.toMeasure,
        (∀ n, embedPath (takeFinitePath (n+1) (pN n w)) = pN n w ∧
          ∀ i, Continuous (fun t => Yn n i t (pN n w))) ∧
        (∀ t, IsStrict (particles (p w t))) ∧
        (∀ t, S (p w) t = residualTraceSize K Y t (p w)) ∧
        ContinuousAt (cappedUpwardHitTime T R) (S (p w)) :=
    (ae_all_iff.mpr (fun n => ae_of_ae_map (hmN n).aemeasurable ((hνm n).symm ▸ hN n))).and
      (ae_of_ae_map hm.aemeasurable (hμm.symm ▸ hStrict.and (hS.and hGood)))
  have hStopped (i : ℕ) (t : Time) :
      ∀ᵐ w ∂c.toMeasure,
        Tendsto (fun n => stopOn (τN n) (Yn n i) t (pN n w)) atTop
          (𝓝 (stopOn τ (Y i) t (p w))) ∧
        ∀ j, Tendsto (fun n => stopOn (τN n) (enhancedParticleBracket i j) t (pN n w))
          atTop (𝓝 (stopOn τ (enhancedParticleBracket i j) t (p w))) := by
    filter_upwards [hConv,hInput] with w hw hData
    obtain ⟨hN,hL,hEq,hGood⟩ := hData
    have hClock := tendsto_finiteResidualTraceClock_of_exactImage η K (p w) (fun n => pN n w) hw hL
      (fun n => (hN n).1) (fun n => (hN n).2) (S (p w)) hEq T R hGood
    have hCap (n : ℕ) : τN n (pN n w) ≤ T := boundedClosedExitTime_le _ _ _
    refine ⟨?_,fun j => ?_⟩
    · exact tendsto_eval_min_of_uniformOn_prefix (Mn := fun n u => Yn n i u (pN n w))
        (M := fun u => Y i u (p w)) hCap hClock
        (continuous_enhancedParticleResidual_along_strict η i (p w) hL)
        (tendstoUniformlyOn_finiteEmbeddedResidual_of_exactImage η i (p w) (fun n => pN n w)
          hw T hL (fun n => (hN n).1)) t
    · exact tendsto_eval_min_of_uniformOn_prefix
        (Mn := fun n u => enhancedParticleBracket i j u (pN n w))
        (M := fun u => enhancedParticleBracket i j u (p w)) hCap hClock
        (continuous_enhancedParticleBracket_in_time i j (p w))
        (tendstoUniformlyOn_enhancedParticleBracket i j (p w) (fun n => pN n w) hw T) t
  have hTransfer (Mn : ℕ → Time → Path OmegaPlus → ℝ) (M : Time → Path OmegaPlus → ℝ)
      (hMa : StronglyAdapted pathFiltration M)
      (hMc : ∀ᵐ p ∂μ.toMeasure, Continuous (fun t => M t p))
      (hMconv : ∀ t, ∀ᵐ w ∂c.toMeasure,
        Tendsto (fun n => stopOn (τN n) (Mn n) t (pN n w)) atTop (𝓝 (stopOn τ M t (p w))))
      (D : ℝ) (hFinite : ∀ᶠ n in atTop,
        BoundedCanonicalMartingaleTests (ν n).toMeasure (stopOn (τN n) (Mn n)) D) :
      Martingale (Finite.closedExitStopped q T M) pathFiltration μ.toMeasure := by
    have hmStop := aemeasurable_stopped_residualTrace K Y hYa
      (hYc.mono fun _ hp i _ => hp i) R T M hMa hMc
    have hBound (s t : Time) : ∀ᶠ n in atTop, ∀ᵐ w ∂c.toMeasure,
        ‖stopOn (τN n) (Mn n) t (pN n w)‖ ≤ D ∧
          ‖stopOn (τN n) (Mn n) s (pN n w)‖ ≤ D := by
      filter_upwards [hFinite] with n hn
      have hb : ∀ᵐ z ∂(ν n).toMeasure,
          ‖stopOn (τN n) (Mn n) t z‖ ≤ D ∧ ‖stopOn (τN n) (Mn n) s z‖ ≤ D :=
        hn.2.2.mono fun _ h => ⟨h t,h s⟩
      rw [← hνm n] at hb
      exact ae_of_ae_map (hmN n).aemeasurable hb
    have hStep (s t : Time) (hst : s ≤ t) :=
      coupled_stoppedObservables_setIntegral_eq c.toMeasure s pN p (fun n => (hmN n).aemeasurable)
        hm.aemeasurable hConv (fun n => (ν n).toMeasure) μ.toMeasure hνm hμm
        (fun n => stopOn (τN n) (Mn n) t) (fun n => stopOn (τN n) (Mn n) s)
        (stopOn τ M t) (stopOn τ M s)
        (hFinite.mono fun n hn => (hn.1 t).aemeasurable) (hFinite.mono fun n hn => (hn.1 s).aemeasurable)
        (hmStop t) (hmStop s) (hMconv t) (hMconv s) (fun _ => D) (integrable_const D)
        (hBound s t)
        (hFinite.mono fun _ hn => hn.2.1 s t hst)
    exact martingale_closedExitStopped_of_raw q (stronglyAdapted_residualTraceSensor K Y hYa R)
      hqC T M hMa hMc (fun t => (hStep t t le_rfl).1.1) (fun s t hst => (hStep s t hst).2)
  refine ⟨fun i hi => ?_,fun i j hi hj => ?_⟩
  · exact hTransfer (fun n => Yn n i) (Y i) (hYa i) (hYc.mono fun _ hp => hp i)
      (fun t => (hStopped i t).mono fun _ h => h.1) R
      ((hTests K R hR T i i hi hi).mono fun _ h => h.1)
  · let Vn (n : ℕ) := compensatedResidualProduct (Yn n) i j
    let V := compensatedResidualProduct Y i j
    have hVconv (t : Time) : ∀ᵐ w ∂c.toMeasure,
        Tendsto (fun n => stopOn (τN n) (Vn n) t (pN n w)) atTop
          (𝓝 (stopOn τ V t (p w))) := by
      filter_upwards [hStopped i t,hStopped j t] with w hi hj
      exact (hi.1.mul hj.1).sub (hi.2 j)
    exact hTransfer Vn V (stronglyAdapted_compensatedResidualProduct Y hYa i j)
      (hYc.mono fun p h => continuous_compensatedResidualProduct Y i j p (h i) (h j))
      hVconv (R^2*(1+(T:ℝ))) ((hTests K R hR T i j hi hj).mono fun _ h => h.2)

/-- Weak finite path convergence and the actual uniformly bounded
stopped identities give the mixed local martingale problem. -/
theorem hasExhaustingLocalResidualMartingales_of_weak {η : ℝ}
    (ν : ℕ → ProbabilityMeasure (Path OmegaPlus)) (μ : ProbabilityMeasure (Path OmegaPlus))
    (hWeak : Tendsto ν atTop (𝓝 μ))
    (hN : ∀ n, ∀ᵐ p ∂(ν n).toMeasure, embedPath (takeFinitePath (n+1) p) = p ∧
      ∀ i, Continuous (fun t => finiteEmbeddedResidual η n i t p))
    (hStrict : ∀ᵐ p ∂μ.toMeasure, ∀ t, IsStrict (particles (p t)))
    (hTests : HasBoundedFiniteResidualTests η ν) (K : ℕ) :
    HasExhaustingLocalResidualMartingales η K μ.toMeasure := by
  let Y := enhancedParticleResidual η
  obtain ⟨S,hSm,hS⟩ := exists_residualTraceSizeVersion (μ := μ.toMeasure) K Y
    (stronglyAdapted_enhancedParticleResidual η)
    (hStrict.mono fun p hp i _ => continuous_enhancedParticleResidual_along_strict η i p hp)
  obtain ⟨_,R,hLevels,_,hMono,_,hInf,hGood⟩ :=
    exists_good_cappedHitTime_sequences μ.toMeasure S hSm.aemeasurable (fun m : ℕ => (m:Time))
  have hMart (m : ℕ) := mixedStoppedResidualMartingales_of_good_trace_level ν μ hWeak hN hStrict
    hTests K (R m) (m:Time) (hLevels m).2.2.le S hS (hGood.mono fun _ hp => (hp m m).2)
  refine ⟨R,fun m => (hLevels m).2.2,hMono,hInf,?_,fun m => (hMart m).1,fun m => (hMart m).2⟩
  filter_upwards [hS] with p hp
  exact (tendsto_atTop_cappedUpwardHitTime (S p) hInf tendsto_natCast_atTop_atTop).congr
    (fun m => (rawResidualClock_eq_cappedUpwardHitTime K Y p (S p) hp (m:Time) (R m)).symm)

end ISDE
