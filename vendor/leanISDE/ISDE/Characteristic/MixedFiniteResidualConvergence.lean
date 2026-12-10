import ISDE.Characteristic.FiniteResidualConvergence

/-! On each compact prefix, strictness of the limit makes every fixed
marked finite particle eventually positive and isolated. Other finite
labels can coincide, including at the initial time. -/

open Filter MeasureTheory Set
open scoped Interval NNReal Topology

namespace ISDE

private theorem eventually_isolatedMarkedParticle_of_strictPathLimit (i : ℕ)
    {pN : ℕ → Path OmegaPlus} {p : Path OmegaPlus} (hp : Tendsto pN atTop (𝓝 p))
    {K : Set Time} (hK : IsCompact K) (hs : ∀ t ∈ K, IsStrict (particles (p t))) :
    ∀ᶠ n in atTop, ∀ t ∈ K, 0 < (particles (pN n t)).val i ∧
      ∀ j ≠ i, (particles (pN n t)).val j ≠ (particles (pN n t)).val i := by
  let x (j : ℕ) (z : OmegaPlus) := (particles z).val j
  let U := {z : OmegaPlus | 0 < x i z ∧ x (i+1) z < x i z ∧
    (i = 0 ∨ x i z < x (i-1) z)}
  have hc (j : ℕ) : Continuous (x j) :=
    (continuous_apply j).comp (continuous_subtype_val.comp continuous_particles)
  have hPrev : IsOpen {z : OmegaPlus | i = 0 ∨ x i z < x (i-1) z} := by
    by_cases he : i = 0
    · simp [he]
    · simpa only [he,false_or] using isOpen_lt (hc i) (hc (i-1))
  have hU : IsOpen U :=
    (isOpen_lt continuous_const (hc i)).inter ((isOpen_lt (hc (i+1)) (hc i)).inter hPrev)
  have hM : MapsTo p K U := by
    intro t ht
    have h := hs t ht
    change 0 < x i (p t) ∧ x (i+1) (p t) < x i (p t) ∧
      (i = 0 ∨ x i (p t) < x (i-1) (p t))
    refine ⟨h.2 i, h.1 (Nat.lt_succ_self i),?_⟩
    by_cases he : i = 0
    · exact Or.inl he
    · exact Or.inr (h.1 (by omega))
  have hOpen := ContinuousMap.isOpen_setOfPred_mapsTo hK hU
  filter_upwards [hp.eventually (hOpen.mem_nhds hM)] with n hn t ht
  have ht' := hn ht
  change 0 < x i (pN n t) ∧ x (i+1) (pN n t) < x i (pN n t) ∧
    (i = 0 ∨ x i (pN n t) < x (i-1) (pN n t)) at ht'
  refine ⟨ht'.1, fun j hj => ?_⟩
  rcases lt_or_gt_of_ne hj with hji | hij
  · rcases ht'.2.2 with h0 | hprev
    · omega
    · exact (hprev.trans_le ((particles (pN n t)).property.1 (by omega : j ≤ i-1))).ne.symm
  · exact (((particles (pN n t)).property.1 (Nat.succ_le_of_lt hij)).trans_lt ht'.2.1).ne

/-- The finite residual limit also applies when other finite coordinates
are tied. The observation concerns only one isolated marked coordinate. -/
theorem tendstoUniformlyOn_finiteEmbeddedResidual_of_exactImage (η : ℝ) (i : ℕ)
    (p : Path OmegaPlus) (pN : ℕ → Path OmegaPlus) (hp : Tendsto pN atTop (𝓝 p))
    (T : Time) (hs : ∀ t, IsStrict (particles (p t)))
    (hN : ∀ n, embedPath (takeFinitePath (n+1) (pN n)) = pN n) :
    TendstoUniformlyOn (fun n t => finiteEmbeddedResidual η n i t (pN n))
      (fun t => enhancedParticleResidual η i t p) atTop (Icc 0 T) := by
  have hIso := eventually_isolatedMarkedParticle_of_strictPathLimit i hp
    (isCompact_Icc : IsCompact (Icc (0:Time) T)) (fun t _ => hs t)
  have h := tendstoUniformlyOn_enhancedParticleResidual η i p pN hp T (fun t _ => hs t)
    (hIso.mono fun _ hn t ht => hn t ⟨bot_le,ht⟩)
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
  filter_upwards [eventually_ge_atTop i,hIso] with n hn hi t ht
  let k : Fin (n+1) := ⟨i,Nat.lt_succ_of_le hn⟩
  let Z := takeFinitePath (n+1) (pN n)
  let b (r : ℝ) := enhancedParticleDrift η i (pN n r.toNNReal)
  have hb : ContinuousOn b (uIcc (0:ℝ) (t:ℝ)) := by
    apply (continuousOn_enhancedParticleDrift η i).comp
      ((pN n).continuous.comp continuous_real_toNNReal).continuousOn
    intro r hr
    rw [uIcc_of_le t.coe_nonneg] at hr
    have hrT := (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht.2
    exact hi r.toNNReal ⟨bot_le,hrT⟩
  have hEq : Finite.finiteDriftRate η k Z = fun r => b r + 1/(2*((n+1:ℕ):ℝ)) := by
    funext r
    have he := finiteDrift_eq_enhancedParticleDrift_embedScaled η k (Z r.toNNReal)
    change finiteDrift η k (Z r.toNNReal) =
      enhancedParticleDrift η i (embedPath Z r.toNNReal) + 1/(2*((n+1:ℕ):ℝ)) at he
    rw [show embedPath Z = pN n from hN n] at he
    exact he
  have hI : IntervalIntegrable (Finite.finiteDriftRate η k Z) volume 0 (t:ℝ) := by
    rw [hEq]
    exact hb.intervalIntegrable.add intervalIntegrable_const
  change enhancedParticleResidual η i t (pN n) - (t:ℝ)/(2*((n+1:ℕ):ℝ)) =
    finiteEmbeddedResidual η n i t (pN n)
  rw [← hN n]
  exact (finiteEmbeddedResidual_embedPath η n k t Z).trans
    (finiteParticleResidual_eq_enhancedParticleResidual_embedPath η k Z t hI) |>.symm

open LaguerreGeneral.Internal in
/-- Compact convergence of the finite residual signals yields convergence
of a good capped trace-residual exit, including closed finite starts. -/
theorem tendsto_finiteResidualTraceClock_of_exactImage (η : ℝ) (K : ℕ)
    (p : Path OmegaPlus) (pN : ℕ → Path OmegaPlus) (hp : Tendsto pN atTop (𝓝 p))
    (hs : ∀ t, IsStrict (particles (p t)))
    (hN : ∀ n, embedPath (takeFinitePath (n+1) (pN n)) = pN n)
    (hNc : ∀ n i, Continuous (fun t => finiteEmbeddedResidual η n i t (pN n)))
    (S : Path ℝ) (hS : ∀ t, S t = residualTraceSize K (enhancedParticleResidual η) t p)
    (T : Time) (R : ℝ) (hGood : ContinuousAt (cappedUpwardHitTime T R) S) :
    Tendsto (fun n => boundedClosedExitTime (residualTraceSensor K (finiteEmbeddedResidual η n) R) T (pN n))
      atTop (𝓝 (boundedClosedExitTime (residualTraceSensor K (enhancedParticleResidual η) R) T p)) := by
  let Sn (n : ℕ) : Path ℝ :=
    ⟨fun t => residualTraceSize K (finiteEmbeddedResidual η n) t (pN n),
      continuous_residualTraceSize K _ _ (fun i _ => hNc n i)⟩
  have hSc : Tendsto Sn atTop (𝓝 S) := by
    apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
    intro U hU
    obtain ⟨L,hL⟩ := hU.bddAbove
    have hsub : U ⊆ Icc 0 L := fun t ht => ⟨bot_le, hL ht⟩
    apply (tendstoUniformlyOn_residualTraceSize K _ _ hp hU
      (fun i _ => (tendstoUniformlyOn_finiteEmbeddedResidual_of_exactImage η i p pN hp L hs hN).mono hsub)).congr_right
    intro t _
    exact (hS t).symm
  have hc := hGood.tendsto.comp hSc
  have hRaw (n : ℕ) : boundedClosedExitTime (residualTraceSensor K (finiteEmbeddedResidual η n) R) T (pN n) =
      cappedUpwardHitTime T R (Sn n) :=
    rawResidualClock_eq_cappedUpwardHitTime K _ _ _ (fun _ => rfl) T R
  rw [rawResidualClock_eq_cappedUpwardHitTime K _ _ S hS T R]
  exact hc.congr fun n => (hRaw n).symm

end ISDE
