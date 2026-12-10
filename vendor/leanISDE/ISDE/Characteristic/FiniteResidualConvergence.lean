import ISDE.Characteristic.EmbeddedResidualMartingales
import ISDE.Characteristic.ResidualTraceStop
import ISDE.StateApprox

/-! Deterministic compact convergence in the stopped coupling of §4.2.
Every finite path is the exact embedding of a strictly positive simple row. -/

open Filter MeasureTheory Set
open scoped Interval NNReal Topology

namespace ISDE

open LaguerreGeneral.Internal

theorem tendstoUniformlyOn_finiteEmbeddedResidual (η : ℝ) (i : ℕ)
    (p : Path OmegaPlus) (pN : ℕ → Path OmegaPlus) (hp : Tendsto pN atTop (𝓝 p))
    (T : Time) (hs : ∀ t, IsStrict (particles (p t)))
    (hN : ∀ n, embedPath (takeFinitePath (n+1) (pN n)) = pN n ∧
      ∀ t, (takeFinitePath (n+1) (pN n) t).val ∈ Finite.strictPositiveFiniteChamber (n+1)) :
    TendstoUniformlyOn (fun n t => finiteEmbeddedResidual η n i t (pN n))
      (fun t => enhancedParticleResidual η i t p) atTop (Icc 0 T) := by
  have hIso : ∀ᶠ n in atTop, ∀ t ≤ T, 0 < (particles (pN n t)).val i ∧
      ∀ j ≠ i, (particles (pN n t)).val j ≠ (particles (pN n t)).val i := by
    filter_upwards [eventually_ge_atTop i] with n hn t _
    have h := (hN n).2 t
    rw [← (hN n).1]
    let k : Fin (n+1) := ⟨i,Nat.lt_succ_of_le hn⟩
    exact isolatedParticle_embedScaled (takeFinitePath (n+1) (pN n) t) k h.1 (h.2 k)
  have h := tendstoUniformlyOn_enhancedParticleResidual η i p pN hp T (fun t _ => hs t) hIso
  have hε : TendstoUniformlyOn (fun n (t : Time) => (t:ℝ)/(2*((n+1:ℕ):ℝ)))
      (fun _ => 0) atTop (Icc 0 T) := by
    have hsmall : Tendsto (fun n : ℕ => (T:ℝ)/2 * (1/((n:ℝ)+1))) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε he
    filter_upwards [(Metric.tendsto_nhds.mp hsmall ε he)] with n hn t ht
    rw [dist_comm, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hn
    apply lt_of_le_of_lt _ hn
    rw [Nat.cast_add, Nat.cast_one, div_mul_div_comm, mul_one]
    exact div_le_div_of_nonneg_right (by exact_mod_cast ht.2) (by positivity)
  have hSub := h.sub hε
  change TendstoUniformlyOn (fun n t => enhancedParticleResidual η i t (pN n) -
    (t:ℝ)/(2*((n+1:ℕ):ℝ))) (fun t => enhancedParticleResidual η i t p - 0) atTop (Icc 0 T) at hSub
  simp only [sub_zero] at hSub
  apply hSub.congr
  filter_upwards [eventually_ge_atTop i] with n hn t _
  let k : Fin (n+1) := ⟨i,Nat.lt_succ_of_le hn⟩
  let Z := takeFinitePath (n+1) (pN n)
  have hD := (Finite.continuous_finiteDriftRate_of_strict η k Z
    (fun s => ((hN n).2 s).1)).intervalIntegrable (μ := volume) 0 (t:ℝ)
  change enhancedParticleResidual η i t (pN n) - (t:ℝ)/(2*((n+1:ℕ):ℝ)) =
    finiteEmbeddedResidual η n i t (pN n)
  rw [← (hN n).1]
  exact (finiteEmbeddedResidual_embedPath η n k t Z).trans
    (finiteParticleResidual_eq_enhancedParticleResidual_embedPath η k Z t hD) |>.symm

/-- Compact-open convergence of the stopped residual sensors, followed
by continuity of the capped hitting clock at the chosen good level. -/
theorem tendsto_finiteResidualTraceClock (η : ℝ) (K : ℕ)
    (p : Path OmegaPlus) (pN : ℕ → Path OmegaPlus) (hp : Tendsto pN atTop (𝓝 p))
    (hs : ∀ t, IsStrict (particles (p t)))
    (hN : ∀ n, embedPath (takeFinitePath (n+1) (pN n)) = pN n ∧
      ∀ t, (takeFinitePath (n+1) (pN n) t).val ∈ Finite.strictPositiveFiniteChamber (n+1))
    (S : Path ℝ) (hS : ∀ t, S t = residualTraceSize K (enhancedParticleResidual η) t p)
    (T : Time) (R : ℝ) (hGood : ContinuousAt (cappedUpwardHitTime T R) S) :
    Tendsto (fun n => boundedClosedExitTime (residualTraceSensor K (finiteEmbeddedResidual η n) R) T (pN n))
      atTop (𝓝 (boundedClosedExitTime (residualTraceSensor K (enhancedParticleResidual η) R) T p)) := by
  let Sn (n : ℕ) : Path ℝ :=
    ⟨fun t => residualTraceSize K (finiteEmbeddedResidual η n) t (pN n),
      continuous_residualTraceSize K _ _ (fun i _ =>
        continuous_finiteEmbeddedResidual_of_strict η n i _ (fun t => ((hN n).2 t).1))⟩
  have hSc : Tendsto Sn atTop (𝓝 S) := by
    apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
    intro U hU
    obtain ⟨L,hL⟩ := hU.bddAbove
    have hsub : U ⊆ Icc 0 L := fun t ht => ⟨bot_le, hL ht⟩
    apply (tendstoUniformlyOn_residualTraceSize K _ _ hp hU
      (fun i _ => (tendstoUniformlyOn_finiteEmbeddedResidual η i p pN hp L hs hN).mono hsub)).congr_right
    intro t _
    exact (hS t).symm
  have hc := hGood.tendsto.comp hSc
  have hRaw (n : ℕ) : boundedClosedExitTime (residualTraceSensor K (finiteEmbeddedResidual η n) R) T (pN n) =
      cappedUpwardHitTime T R (Sn n) :=
    rawResidualClock_eq_cappedUpwardHitTime K _ _ _ (fun _ => rfl) T R
  rw [rawResidualClock_eq_cappedUpwardHitTime K _ _ S hS T R]
  exact hc.congr fun n => (hRaw n).symm

/-- Uniform convergence on the common compact prefix permits evaluation
of a continuous residual or bracket at convergent capped clocks. -/
theorem tendsto_eval_min_of_uniformOn_prefix {Mn : ℕ → Time → ℝ} {M : Time → ℝ}
    {τn : ℕ → Time} {τ T : Time} (hτn : ∀ n, τn n ≤ T)
    (hτnlim : Tendsto τn atTop (𝓝 τ))
    (hM : Continuous M) (h : TendstoUniformlyOn Mn M atTop (Icc 0 T)) (t : Time) :
    Tendsto (fun n => Mn n (min t (τn n))) atTop (𝓝 (M (min t τ))) := by
  apply h.tendsto_comp hM.continuousWithinAt
  exact tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.min hτnlim,
    Eventually.of_forall fun n => ⟨bot_le, (min_le_right _ _).trans (hτn n)⟩⟩

/-- Evaluating the embedded finite laws at time zero gives the exact
initial row and keeps the added mass coordinate of the approximation. -/
theorem ae_scaledPathLaw_initial_trace {η : ℝ} (F : FiniteSystem η) (n : ℕ) (a : OmegaPlus) :
    ∀ᵐ p ∂(scaledPathLaw F n (approximateScaled a n)).toMeasure, gamma (p 0) = gamma a := by
  rw [scaledPathLaw, ProbabilityMeasure.toMeasure_map]
  refine (ae_map_iff measurable_embedPath.aemeasurable ?_).mpr ?_
  · exact (isClosed_eq ((continuous_gamma.comp (continuous_eval_const 0))) continuous_const).measurableSet
  · filter_upwards [(F.spec n (approximateScaled a n)).1] with p hp
    change gamma (embedScaled (p 0)) = gamma a
    rw [hp.1, gamma_embedScaled_approximateScaled]

theorem ae_pointLaw_initial {P : MarkovSemigroup OmegaPlus} (Q : PathFamily P) (a : OmegaPlus) :
    ∀ᵐ p ∂(pointLaw Q a).toMeasure, p 0 = a := by
  change ∀ᵐ p ∂Q.kernel a, p 0 = a
  apply (ae_map_iff (ContinuousMap.measurable_eval 0).aemeasurable (measurableSet_singleton a)).mp
  rw [Q.starts a]
  exact ae_eq_dirac id

end ISDE
