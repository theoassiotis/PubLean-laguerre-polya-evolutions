module

public import InterlacingDiffusions.Analysis.ScalarDiffusionAEContinuousLocality

/-! Actual finite-horizon prefix locality with terminal characterizations
required only on that horizon. This matches a genuine lifetime-cutoff integral
constructed through a prescribed deterministic time. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

set_option backward.isDefEq.respectTransparency false in
theorem scalar_aeContinuous_versions_prefix_locality_on_horizon
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (K L : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K) (hLa : StronglyAdapted ℱ L)
    (hKc : ∀ᵐ z : ℝ × Ω ∂volume.prod P, ContinuousAt (fun t => K t z.2) z.1.toNNReal)
    (hLc : ∀ᵐ z : ℝ × Ω ∂volume.prod P, ContinuousAt (fun t => L t z.2) z.1.toNNReal)
    (C D : ℝ≥0) (hKb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ))
    (hLb : ∀ᵐ ω ∂P, ∀ t, ‖L t ω‖ ≤ (D : ℝ))
    (M N : ℝ≥0 → Ω → ℝ)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (hNc : ∀ᵐ ω ∂P, Continuous (fun t => N t ω)) (T : ℝ≥0)
    (hMI : ∀ t, t ≤ T → ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand K t ∧
      M t =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind H)
    (hNI : ∀ t, t ≤ T → ∃ G : predictableL2Closure ℱ P,
      (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand L t ∧
      N t =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind G) :
    ∀ᵐ ω ∂P, ∀ r, r ≤ T → (∀ s ≤ r, K s ω=L s ω) →
      ∀ t ≤ r, M t ω=N t ω := by
  have hfixed (q : ℝ≥0) (hq : q ≤ T) : ∀ᵐ ω ∂P,
      (∀ s ≤ q,K s ω=L s ω) → M q ω=N q ω := by
    obtain ⟨H,hH,hm⟩ := hMI q hq
    obtain ⟨G,hG,hn⟩ := hNI q hq
    filter_upwards [hm,hn,scalar_aeContinuous_terminal_prefix_locality hB ℱ hBa hind
      K L hKa hLa hKc hLc C D q hKb hLb H G hH hG] with ω hm hn hl hp
    exact hm.trans ((hl hp).trans hn.symm)
  have hg (n i : ℕ) : ∀ᵐ ω ∂P, uniformItoTime T n i ≤ T →
      (∀ s ≤ uniformItoTime T n i,K s ω=L s ω) →
      M (uniformItoTime T n i) ω=N (uniformItoTime T n i) ω := by
    by_cases hq : uniformItoTime T n i ≤ T
    · exact (hfixed _ hq).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => False.elim (hq h)
  filter_upwards [ae_all_iff.mpr fun n => ae_all_iff.mpr fun i => hg n i,hMc,hNc]
    with ω hg hm hn r hr hp t ht
  have htT := ht.trans hr
  by_cases ht0 : t=0
  · subst t
    have h := hg 0 0 (by simpa only [uniformItoTime_zero] using (show (0 : ℝ≥0) ≤ T from zero_le))
      (fun s hs => hp s (hs.trans (by simpa only [uniformItoTime_zero] using ht)))
    simpa only [uniformItoTime_zero] using h
  · have hrt : (t : ℝ) ∈ Ioc (0 : ℝ) (T : ℝ) :=
      ⟨by exact_mod_cast (pos_iff_ne_zero.mpr ht0),htT⟩
    have hstep (n) : predictableStepFunction M T n (t,ω)=predictableStepFunction N T n (t,ω) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : (t : ℝ) ∈ Ioc (uniformItoTime T n i : ℝ) (uniformItoTime T n (i+1) : ℝ)
      · rw [indicator_of_mem hi,indicator_of_mem hi]
        have hqi : uniformItoTime T n i ≤ t := hi.1.le
        exact hg n i (hqi.trans htT) (fun s hs => hp s (hs.trans (hqi.trans ht)))
      · simp only [indicator_of_notMem hi]
    have hM := predictableStepFunction_tendsto M T (t,ω) hm
    have hN := predictableStepFunction_tendsto N T (t,ω) hn
    simp only [horizonIntegrand,indicator_of_mem (show ((t : ℝ),ω) ∈ itoTimeWindow T from hrt),
      Real.toNNReal_coe] at hM hN
    exact tendsto_nhds_unique (hM.congr' (Eventually.of_forall hstep)) hN

end InterlacingDiffusions.Stochastic
