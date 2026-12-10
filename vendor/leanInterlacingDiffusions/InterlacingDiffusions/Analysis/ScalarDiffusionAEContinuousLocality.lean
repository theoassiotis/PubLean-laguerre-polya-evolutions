module

public import InterlacingDiffusions.Analysis.ScalarDiffusionAEContinuousIto
public import LaguerreEvolution.Internal.UniformItoSumLimit
public import LaguerreEvolution.Internal.ContinuousScalarItoFormula
import Mathlib.Tactic

/-! Actual pathwise prefix locality of bounded stochastic integrals whose
integrands are continuous at product-almost-every time/sample point. Genuine
left-sum convergence extends the pinned continuous-integrand proof; the
integral versions themselves retain actual sample-path continuity. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable {B : ℝ≥0 → Ω → ℝ}

theorem scalar_aeContinuousInput_steps_tendsto (ℱ : Filtration ℝ≥0 mΩ)
    (K : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted ℱ K)
    (hc : ∀ᵐ z : ℝ × Ω ∂volume.prod P, ContinuousAt (fun t => K t z.2) z.1.toNNReal)
    (C T : ℝ≥0) (hb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ)) :
    Tendsto (fun n => intervalInputInClosure ℱ P
      (predictableStepCombination ℱ K ha (boundedAdapted_memLp_two ℱ K ha C hb) T n))
      atTop (𝓝 (scalarAEContinuousInput ℱ K ha hc C T hb)) := by
  apply tendsto_subtype_rng.mpr
  obtain ⟨hK,hconv⟩ := scalar_aeContinuous_L2_approximation ℱ K ha hc C T hb
  exact hconv

theorem scalar_aeContinuous_uniformItoSum_tendsto
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (K : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted ℱ K)
    (hc : ∀ᵐ z : ℝ × Ω ∂volume.prod P, ContinuousAt (fun t => K t z.2) z.1.toNNReal)
    (C T : ℝ≥0) (hb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ)) :
    Tendsto (fun n => uniformItoSumLp hB ℱ hind K ha
      (boundedAdapted_memLp_two ℱ K ha C hb) T n) atTop
      (𝓝 (itoTerminalIsometry hB ℱ hBa hind (scalarAEContinuousInput ℱ K ha hc C T hb))) := by
  simp only [uniformItoSumLp_eq_terminal hB ℱ hBa hind]
  exact itoTerminalIsometry_tendsto hB ℱ hBa hind atTop _ _
    (scalar_aeContinuousInput_steps_tendsto ℱ K ha hc C T hb)

set_option backward.isDefEq.respectTransparency false in
lemma scalar_aeContinuous_terminal_prefix_locality
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (K L : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K) (hLa : StronglyAdapted ℱ L)
    (hKc : ∀ᵐ z : ℝ × Ω ∂volume.prod P, ContinuousAt (fun t => K t z.2) z.1.toNNReal)
    (hLc : ∀ᵐ z : ℝ × Ω ∂volume.prod P, ContinuousAt (fun t => L t z.2) z.1.toNNReal) (C D T : ℝ≥0)
    (hKb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ))
    (hLb : ∀ᵐ ω ∂P, ∀ t, ‖L t ω‖ ≤ (D : ℝ))
    (H G : predictableL2Closure ℱ P)
    (hH : (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand K T)
    (hG : (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand L T) :
    ∀ᵐ ω ∂P, (∀ s ≤ T, K s ω = L s ω) →
      itoTerminalIsometry hB ℱ hBa hind H ω = itoTerminalIsometry hB ℱ hBa hind G ω := by
  let HK := scalarAEContinuousInput ℱ K hKa hKc C T hKb
  let HL := scalarAEContinuousInput ℱ L hLa hLc D T hLb
  have hHK : H = HK := Subtype.ext (Lp.ext (hH.trans
    (scalarAEContinuousInput_coeFn ℱ K hKa hKc C T hKb).symm))
  have hGL : G = HL := Subtype.ext (Lp.ext (hG.trans
    (scalarAEContinuousInput_coeFn ℱ L hLa hLc D T hLb).symm))
  rw [hHK, hGL]
  let SK := fun n => simpleItoSum B (uniformItoTime T n) (fun i => K (uniformItoTime T n i)) (n + 1)
  let SL := fun n => simpleItoSum B (uniformItoTime T n) (fun i => L (uniformItoTime T n i)) (n + 1)
  have hSK : TendstoInMeasure P SK atTop (itoTerminalIsometry hB ℱ hBa hind HK) := by
    apply TendstoInMeasure.congr (fun n => uniformItoSumLp_coeFn hB ℱ hind K hKa
      (boundedAdapted_memLp_two ℱ K hKa C hKb) T n) ae_eq_rfl
    exact tendstoInMeasure_of_tendsto_Lp (scalar_aeContinuous_uniformItoSum_tendsto hB ℱ hBa hind
      K hKa hKc C T hKb)
  have hSL : TendstoInMeasure P SL atTop (itoTerminalIsometry hB ℱ hBa hind HL) := by
    apply TendstoInMeasure.congr (fun n => uniformItoSumLp_coeFn hB ℱ hind L hLa
      (boundedAdapted_memLp_two ℱ L hLa D hLb) T n) ae_eq_rfl
    exact tendstoInMeasure_of_tendsto_Lp (scalar_aeContinuous_uniformItoSum_tendsto hB ℱ hBa hind
      L hLa hLc D T hLb)
  obtain ⟨φ, hφ, hK⟩ := hSK.exists_seq_tendsto_ae
  obtain ⟨ψ, hψ, hL⟩ := (hSL.comp hφ.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [hK, hL] with ω hKω hLω
  intro hprefix
  have heq (n) : SK (φ (ψ n)) ω = SL (φ (ψ n)) ω := by
    apply Finset.sum_congr rfl
    intro i hi
    dsimp only
    rw [hprefix (uniformItoTime T (φ (ψ n)) i)
      (uniformItoTime_le T (φ (ψ n)) i (Finset.mem_range.mp hi).le)]
  have h := (hKω.comp hψ.tendsto_atTop).congr' (Filter.Eventually.of_forall heq)
  exact tendsto_nhds_unique h hLω

set_option backward.isDefEq.respectTransparency false in
lemma scalar_aeContinuous_versions_prefix_locality_fixedTime
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (K L : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K) (hLa : StronglyAdapted ℱ L)
    (hKc : ∀ᵐ z : ℝ × Ω ∂volume.prod P, ContinuousAt (fun t => K t z.2) z.1.toNNReal)
    (hLc : ∀ᵐ z : ℝ × Ω ∂volume.prod P, ContinuousAt (fun t => L t z.2) z.1.toNNReal) (C D : ℝ≥0)
    (hKb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ))
    (hLb : ∀ᵐ ω ∂P, ∀ t, ‖L t ω‖ ≤ (D : ℝ))
    (M N : ℝ≥0 → Ω → ℝ)
    (hMI : ∀ T, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand K T ∧
        M T =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind H)
    (hNI : ∀ T, ∃ G : predictableL2Closure ℱ P,
      (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand L T ∧
        N T =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind G) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, (∀ s ≤ T, K s ω = L s ω) → M T ω = N T ω := by
  obtain ⟨H, hH, hM⟩ := hMI T
  obtain ⟨G, hG, hN⟩ := hNI T
  filter_upwards [hM, hN, scalar_aeContinuous_terminal_prefix_locality hB ℱ hBa hind
    K L hKa hLa hKc hLc C D T hKb hLb H G hH hG] with ω hMω hNω hloc
  intro hprefix
  exact hMω.trans ((hloc hprefix).trans hNω.symm)

set_option backward.isDefEq.respectTransparency false in
lemma scalar_aeContinuous_versions_prefix_locality_continuous
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (K L : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K) (hLa : StronglyAdapted ℱ L)
    (hKc : ∀ᵐ z : ℝ × Ω ∂volume.prod P, ContinuousAt (fun t => K t z.2) z.1.toNNReal)
    (hLc : ∀ᵐ z : ℝ × Ω ∂volume.prod P, ContinuousAt (fun t => L t z.2) z.1.toNNReal) (C D : ℝ≥0)
    (hKb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ))
    (hLb : ∀ᵐ ω ∂P, ∀ t, ‖L t ω‖ ≤ (D : ℝ))
    (M N : ℝ≥0 → Ω → ℝ)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (hNc : ∀ᵐ ω ∂P, Continuous (fun t => N t ω))
    (hMI : ∀ T, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand K T ∧
        M T =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind H)
    (hNI : ∀ T, ∃ G : predictableL2Closure ℱ P,
      (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand L T ∧
        N T =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind G) :
    ∀ᵐ ω ∂P, ∀ T, (∀ s ≤ T, K s ω = L s ω) → ∀ t ≤ T, M t ω = N t ω := by
  have hg (m n i : ℕ) := scalar_aeContinuous_versions_prefix_locality_fixedTime hB ℱ hBa hind
    K L hKa hLa hKc hLc C D hKb hLb M N hMI hNI (uniformItoTime (m : ℝ≥0) n i)
  have hgrid := ae_all_iff.mpr (fun m : ℕ => ae_all_iff.mpr
    (fun n : ℕ => ae_all_iff.mpr (fun i : ℕ => hg m n i)))
  filter_upwards [hgrid, hMc, hNc] with ω hgridω hMω hNω
  intro T hprefix t ht
  by_cases ht0 : t = 0
  · subst t
    have h0 : uniformItoTime ((0 : ℕ) : ℝ≥0) 0 0 ≤ T := by simpa only [uniformItoTime_zero] using ht
    have h := hgridω 0 0 0 (fun s hs => hprefix s (hs.trans h0))
    simpa only [uniformItoTime_zero] using h
  · let m : ℕ := ⌈t⌉₊
    have htm : t ≤ (m : ℝ≥0) := Nat.le_ceil t
    have hrt : (t : ℝ) ∈ Ioc (0 : ℝ) ((m : ℝ≥0) : ℝ) :=
      ⟨by exact_mod_cast (pos_iff_ne_zero.mpr ht0), htm⟩
    have hstep (n) : predictableStepFunction M (m : ℝ≥0) n (t, ω) =
        predictableStepFunction N (m : ℝ≥0) n (t, ω) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : (t : ℝ) ∈ Ioc (uniformItoTime (m : ℝ≥0) n i : ℝ)
          (uniformItoTime (m : ℝ≥0) n (i + 1) : ℝ)
      · rw [indicator_of_mem hi, indicator_of_mem hi]
        apply hgridω m n i
        intro s hs
        have hqi : uniformItoTime (m : ℝ≥0) n i ≤ t := hi.1.le
        exact hprefix s (hs.trans (hqi.trans ht))
      · simp only [indicator_of_notMem hi]
    have hM := predictableStepFunction_tendsto M (m : ℝ≥0) (t, ω) hMω
    have hN := predictableStepFunction_tendsto N (m : ℝ≥0) (t, ω) hNω
    simp only [horizonIntegrand, indicator_of_mem (show ((t : ℝ), ω) ∈ itoTimeWindow (m : ℝ≥0) from hrt),
      Real.toNNReal_coe] at hM hN
    exact tendsto_nhds_unique (hM.congr' (Filter.Eventually.of_forall hstep)) hN

end InterlacingDiffusions.Stochastic
