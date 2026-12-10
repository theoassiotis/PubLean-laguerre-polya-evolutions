module

public import LaguerreEvolution.Internal.NaturalHorizonGluing
import Mathlib.Tactic

/-! A global integral for continuous adapted integrands with deterministic
essential bounds on each finite natural horizon. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace LaguerreGeneral.Internal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

lemma horizonAdaptedInput_bound_independent (ℱ : Filtration ℝ≥0 mΩ) (K : ℝ≥0 → Ω → ℝ)
    (ha : StronglyAdapted ℱ K) (hp : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (C D T : ℝ≥0)
    (hC : ∀ᵐ ω ∂P, ∀ t ≤ T, ‖K t ω‖ ≤ (C : ℝ))
    (hD : ∀ᵐ ω ∂P, ∀ t ≤ T, ‖K t ω‖ ≤ (D : ℝ)) :
    horizonAdaptedInput ℱ K ha hp C T hC = horizonAdaptedInput ℱ K ha hp D T hD := by
  apply Subtype.ext
  exact Lp.ext ((horizonAdaptedInput_coeFn ℱ K ha hp C T hC).trans
    (horizonAdaptedInput_coeFn ℱ K ha hp D T hD).symm)

variable {B : ℝ≥0 → Ω → ℝ}
variable (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBadp : StronglyAdapted ℱ B)
variable (hind : ∀ s t, s ≤ t →
  Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)

lemma exists_global_locally_bounded_ito (K : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted ℱ K)
    (hp : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (C : ℕ → ℝ≥0)
    (hb : ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ t ≤ (n : ℝ≥0), ‖K t ω‖ ≤ (C n : ℝ)) :
    ∃ I : ℝ≥0 → Ω → ℝ, StronglyAdapted ℱ I ∧ Martingale I ℱ P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => I t ω)) ∧ (∀ t, MemLp (I t) 2 P) ∧
        (∀ T, AEStronglyMeasurable (horizonIntegrand I T) (volume.prod P)) ∧
          ∀ (n : ℕ) (t : ℝ≥0), t ≤ (n : ℝ≥0) → I t =ᵐ[P]
            itoL2Value hB.toIsPreBrownianReal ℱ hBadp hind t
              (horizonAdaptedInput ℱ K ha hp (C n) n (hb n)) := by
  obtain ⟨M, hM, hc⟩ := exists_compatible_horizon_ito_family hB ℱ hBadp hind K ha hp C hb
  have haI := naturalHorizonGlue_stronglyAdapted ℱ M (fun n => (hM n).1)
  have hpI := naturalHorizonGlue_continuous M (fun n => (hM n).2.2.1) hc
  have h2I := naturalHorizonGlue_memLp_two M (fun n => (hM n).2.2.2.1)
  refine ⟨naturalHorizonGlue M, haI, naturalHorizonGlue_martingale ℱ M (fun n => (hM n).2.1) hc,
    hpI, h2I, horizonIntegrand_aestronglyMeasurable ℱ _ haI h2I hpI, ?_⟩
  intro n t ht
  exact (naturalHorizonGlue_ae_agree M hc n t ht).trans ((hM n).2.2.2.2 t)

lemma global_locally_bounded_ito_unique (K : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted ℱ K)
    (hp : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (C D : ℕ → ℝ≥0)
    (hC : ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ t ≤ (n : ℝ≥0), ‖K t ω‖ ≤ (C n : ℝ))
    (hD : ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ t ≤ (n : ℝ≥0), ‖K t ω‖ ≤ (D n : ℝ))
    (I J : ℝ≥0 → Ω → ℝ)
    (hpI : ∀ᵐ ω ∂P, Continuous (fun t => I t ω))
    (hpJ : ∀ᵐ ω ∂P, Continuous (fun t => J t ω))
    (hI : ∀ (n : ℕ) (t : ℝ≥0), t ≤ (n : ℝ≥0) → I t =ᵐ[P] itoL2Value hB.toIsPreBrownianReal ℱ hBadp hind t
      (horizonAdaptedInput ℱ K ha hp (C n) n (hC n)))
    (hJ : ∀ (n : ℕ) (t : ℝ≥0), t ≤ (n : ℝ≥0) → J t =ᵐ[P] itoL2Value hB.toIsPreBrownianReal ℱ hBadp hind t
      (horizonAdaptedInput ℱ K ha hp (D n) n (hD n))) : I ≡ᵐ[P] J := by
  apply continuous_process_indistinguishable I J hpI hpJ
  intro t
  have h := hI ⌈t⌉₊ t (Nat.le_ceil t)
  rw [horizonAdaptedInput_bound_independent ℱ K ha hp (C ⌈t⌉₊) (D ⌈t⌉₊) ⌈t⌉₊ (hC _) (hD _)] at h
  exact h.trans (hJ ⌈t⌉₊ t (Nat.le_ceil t)).symm

lemma global_locally_bounded_ito_moments (K : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted ℱ K)
    (hp : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (C : ℕ → ℝ≥0)
    (hb : ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ t ≤ (n : ℝ≥0), ‖K t ω‖ ≤ (C n : ℝ))
    (I : ℝ≥0 → Ω → ℝ)
    (hI : ∀ (n : ℕ) (t : ℝ≥0), t ≤ (n : ℝ≥0) → I t =ᵐ[P] itoL2Value hB.toIsPreBrownianReal ℱ hBadp hind t
      (horizonAdaptedInput ℱ K ha hp (C n) n (hb n))) (t : ℝ≥0) :
    (∫ ω, I t ω ∂P) = 0 ∧
      (∫ ω, I t ω ^ 2 ∂P) = ∫ z in itoTimeWindow t, K z.1.toNNReal z.2 ^ 2 ∂volume.prod P := by
  let n := ⌈t⌉₊
  let H := horizonAdaptedInput ℱ K ha hp (C n) n (hb n)
  have heq : I t =ᵐ[P] itoL2Process hB.toIsPreBrownianReal ℱ hBadp hind H t :=
    (hI n t (Nat.le_ceil t)).trans (itoL2Process_ae_eq_value hB.toIsPreBrownianReal ℱ hBadp hind H t).symm
  constructor
  · exact (integral_congr_ae heq).trans (itoL2Process_integral_zero hB.toIsPreBrownianReal ℱ hBadp hind H t)
  · calc
      _ = ∫ ω, itoL2Process hB.toIsPreBrownianReal ℱ hBadp hind H t ω ^ 2 ∂P := by
        apply integral_congr_ae
        filter_upwards [heq] with ω hω
        exact congrArg (fun r : ℝ => r ^ 2) hω
      _ = ∫ z in itoTimeWindow t, H.val z ^ 2 ∂volume.prod P :=
        itoL2Process_energy hB.toIsPreBrownianReal ℱ hBadp hind H t
      _ = _ := by
        apply setIntegral_congr_ae (itoTimeWindow_measurable t)
        filter_upwards [horizonAdaptedInput_coeFn ℱ K ha hp (C n) n (hb n)] with z hz hzt
        have hzn : z ∈ itoTimeWindow (n : ℝ≥0) := ⟨hzt.1, hzt.2.trans (by exact_mod_cast Nat.le_ceil t)⟩
        rw [hz, horizonIntegrand, indicator_of_mem hzn]

end LaguerreGeneral.Internal
