module

public import LaguerreEvolution.Internal.ContinuousIntegralProperties
import Mathlib.Tactic

/-! Finite-horizon bounds and deterministic stopping consistency. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace LaguerreGeneral.Internal

def deterministicStop {Ω : Type*} (K : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) : ℝ≥0 → Ω → ℝ :=
  fun t => K (min t T)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
lemma deterministicStop_stronglyAdapted (ℱ : Filtration ℝ≥0 mΩ) (K : ℝ≥0 → Ω → ℝ)
    (hadp : StronglyAdapted ℱ K) (T : ℝ≥0) : StronglyAdapted ℱ (deterministicStop K T) :=
  fun t => (hadp (min t T)).mono (ℱ.mono (min_le_left t T))

omit [IsProbabilityMeasure P] in
lemma deterministicStop_continuous (K : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) :
    ∀ᵐ ω ∂P, Continuous (fun t => deterministicStop K T t ω) := by
  filter_upwards [hc] with ω hω
  exact hω.comp (continuous_id.min continuous_const)

omit [IsProbabilityMeasure P] in
lemma deterministicStop_bound (K : ℝ≥0 → Ω → ℝ) (C T : ℝ≥0)
    (hb : ∀ᵐ ω ∂P, ∀ t ≤ T, ‖K t ω‖ ≤ (C : ℝ)) :
    ∀ᵐ ω ∂P, ∀ t, ‖deterministicStop K T t ω‖ ≤ (C : ℝ) :=
  hb.mono fun _ h t => h (min t T) (min_le_right t T)

omit [IsProbabilityMeasure P] in
lemma horizonIntegrand_stop (K : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) :
    horizonIntegrand (deterministicStop K T) T = horizonIntegrand K T := by
  funext z
  by_cases hz : z ∈ itoTimeWindow T
  · have hle : z.1.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hz.2
    simp only [horizonIntegrand, indicator_of_mem hz, deterministicStop, min_eq_left hle]
  · simp only [horizonIntegrand, indicator_of_notMem hz]

noncomputable def horizonAdaptedInput (ℱ : Filtration ℝ≥0 mΩ) (K : ℝ≥0 → Ω → ℝ)
    (hadp : StronglyAdapted ℱ K) (hc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (C T : ℝ≥0) (hb : ∀ᵐ ω ∂P, ∀ t ≤ T, ‖K t ω‖ ≤ (C : ℝ)) : predictableL2Closure ℱ P :=
  continuousAdaptedInput ℱ (deterministicStop K T) (deterministicStop_stronglyAdapted ℱ K hadp T)
    (deterministicStop_continuous K T hc) C T (deterministicStop_bound K C T hb)

lemma horizonAdaptedInput_coeFn (ℱ : Filtration ℝ≥0 mΩ) (K : ℝ≥0 → Ω → ℝ)
    (hadp : StronglyAdapted ℱ K) (hc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (C T : ℝ≥0) (hb : ∀ᵐ ω ∂P, ∀ t ≤ T, ‖K t ω‖ ≤ (C : ℝ)) :
    ((horizonAdaptedInput ℱ K hadp hc C T hb).val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
      horizonIntegrand K T := by
  have h := continuousAdaptedInput_coeFn ℱ (deterministicStop K T)
    (deterministicStop_stronglyAdapted ℱ K hadp T) (deterministicStop_continuous K T hc)
    C T (deterministicStop_bound K C T hb)
  rw [horizonIntegrand_stop] at h
  exact h

lemma predictableL2Truncate_eq_of_cutoff {ℱ : Filtration ℝ≥0 mΩ}
    {H G : predictableL2Closure ℱ P} (T : ℝ≥0)
    (heq : (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] (itoTimeWindow T).indicator H.val) :
    G = predictableL2Truncate ℱ P T H := by
  apply Subtype.ext
  exact Lp.ext (heq.trans (predictableL2Truncate_coeFn ℱ P T H).symm)

lemma horizonAdaptedInput_truncate (ℱ : Filtration ℝ≥0 mΩ) (K : ℝ≥0 → Ω → ℝ)
    (hadp : StronglyAdapted ℱ K) (hc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (C D T S : ℝ≥0) (hTS : T ≤ S)
    (hbT : ∀ᵐ ω ∂P, ∀ t ≤ T, ‖K t ω‖ ≤ (C : ℝ))
    (hbS : ∀ᵐ ω ∂P, ∀ t ≤ S, ‖K t ω‖ ≤ (D : ℝ)) :
    predictableL2Truncate ℱ P T (horizonAdaptedInput ℱ K hadp hc D S hbS) =
      horizonAdaptedInput ℱ K hadp hc C T hbT := by
  symm
  apply predictableL2Truncate_eq_of_cutoff
  filter_upwards [horizonAdaptedInput_coeFn ℱ K hadp hc C T hbT,
    horizonAdaptedInput_coeFn ℱ K hadp hc D S hbS] with z hT hS
  rw [hT]
  by_cases hz : z ∈ itoTimeWindow T
  · have hzS : z ∈ itoTimeWindow S := ⟨hz.1, hz.2.trans hTS⟩
    simp only [indicator_of_mem hz, hS, horizonIntegrand, indicator_of_mem hzS]
  · simp only [horizonIntegrand, indicator_of_notMem hz]

variable {B : ℝ≥0 → Ω → ℝ}
variable (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBadp : StronglyAdapted ℱ B)
variable (hind : ∀ s t, s ≤ t →
  Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)

lemma exists_horizon_ito_version (K : ℝ≥0 → Ω → ℝ) (hadp : StronglyAdapted ℱ K)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (C T : ℝ≥0)
    (hb : ∀ᵐ ω ∂P, ∀ t ≤ T, ‖K t ω‖ ≤ (C : ℝ)) :
    ∃ M : ℝ≥0 → Ω → ℝ, StronglyAdapted ℱ M ∧ Martingale M ℱ P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => M t ω)) ∧ (∀ t, MemLp (M t) 2 P) ∧
        ∀ t, M t =ᵐ[P] itoL2Value hB.toIsPreBrownianReal ℱ hBadp hind t
          (horizonAdaptedInput ℱ K hadp hc C T hb) :=
  exists_continuous_ito_version hB ℱ hBadp hind _

lemma continuous_ito_version_stopping (H : predictableL2Closure ℱ P) (T : ℝ≥0)
    (M N : ℝ≥0 → Ω → ℝ)
    (hcM : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (hcN : ∀ᵐ ω ∂P, Continuous (fun t => N t ω))
    (hM : ∀ t, M t =ᵐ[P] itoL2Value hB.toIsPreBrownianReal ℱ hBadp hind t H)
    (hN : ∀ t, N t =ᵐ[P] itoL2Value hB.toIsPreBrownianReal ℱ hBadp hind t
      (predictableL2Truncate ℱ P T H)) :
    N ≡ᵐ[P] deterministicStop M T := by
  apply continuous_process_indistinguishable N (deterministicStop M T) hcN
    (deterministicStop_continuous M T hcM)
  intro t
  have h := hN t
  rw [itoL2Value_retruncate] at h
  exact h.trans (hM (min t T)).symm

lemma horizon_ito_versions_compatible (K : ℝ≥0 → Ω → ℝ) (hadp : StronglyAdapted ℱ K)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (C D T S : ℝ≥0) (hTS : T ≤ S)
    (hbT : ∀ᵐ ω ∂P, ∀ t ≤ T, ‖K t ω‖ ≤ (C : ℝ))
    (hbS : ∀ᵐ ω ∂P, ∀ t ≤ S, ‖K t ω‖ ≤ (D : ℝ))
    (M N : ℝ≥0 → Ω → ℝ)
    (hcM : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (hcN : ∀ᵐ ω ∂P, Continuous (fun t => N t ω))
    (hM : ∀ t, M t =ᵐ[P] itoL2Value hB.toIsPreBrownianReal ℱ hBadp hind t
      (horizonAdaptedInput ℱ K hadp hc D S hbS))
    (hN : ∀ t, N t =ᵐ[P] itoL2Value hB.toIsPreBrownianReal ℱ hBadp hind t
      (horizonAdaptedInput ℱ K hadp hc C T hbT)) :
    N ≡ᵐ[P] deterministicStop M T := by
  apply continuous_ito_version_stopping hB ℱ hBadp hind _ T M N hcM hcN hM
  intro t
  rw [horizonAdaptedInput_truncate ℱ K hadp hc C D T S hTS hbT hbS]
  exact hN t

lemma exists_compatible_horizon_ito_family (K : ℝ≥0 → Ω → ℝ) (hadp : StronglyAdapted ℱ K)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (C : ℕ → ℝ≥0)
    (hb : ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ t ≤ (n : ℝ≥0), ‖K t ω‖ ≤ (C n : ℝ)) :
    ∃ M : ℕ → ℝ≥0 → Ω → ℝ,
      (∀ n, StronglyAdapted ℱ (M n) ∧ Martingale (M n) ℱ P ∧
        (∀ᵐ ω ∂P, Continuous (fun t => M n t ω)) ∧ (∀ t, MemLp (M n t) 2 P) ∧
          ∀ t, M n t =ᵐ[P] itoL2Value hB.toIsPreBrownianReal ℱ hBadp hind t
            (horizonAdaptedInput ℱ K hadp hc (C n) n (hb n))) ∧
        ∀ᵐ ω ∂P, ∀ n t, M n t ω = M (n + 1) (min t (n : ℝ≥0)) ω := by
  have hex (n : ℕ) := exists_horizon_ito_version hB ℱ hBadp hind K hadp hc (C n) n (hb n)
  choose M hMadp hMmart hMcont hM2 hMI using hex
  refine ⟨M, fun n => ⟨hMadp n, hMmart n, hMcont n, hM2 n, hMI n⟩, ?_⟩
  apply ae_all_iff.mpr
  intro n
  exact horizon_ito_versions_compatible hB ℱ hBadp hind K hadp hc (C n) (C (n + 1)) n ((n + 1 : ℕ) : ℝ≥0)
    (by exact_mod_cast n.le_succ) (hb n) (hb (n + 1))
    (M (n + 1)) (M n) (hMcont (n + 1)) (hMcont n) (hMI (n + 1)) (hMI n)

end LaguerreGeneral.Internal
