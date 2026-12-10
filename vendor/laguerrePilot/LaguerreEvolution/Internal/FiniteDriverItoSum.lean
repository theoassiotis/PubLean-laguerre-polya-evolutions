module

public import LaguerreEvolution.Internal.LocallyBoundedItoIntegral
import Mathlib.Tactic

/-! Finite sums of the actually constructed scalar integrals. No cross-driver
orthogonality or vector energy identity is asserted here. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory BigOperators

namespace LaguerreGeneral.Internal

noncomputable def finiteItoDriverSum {ι Ω : Type*} (I : ι → ℝ≥0 → Ω → ℝ) (s : Finset ι) :
    ℝ≥0 → Ω → ℝ := ∑ i ∈ s, I i

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

lemma finiteItoDriverSum_martingale (ℱ : Filtration ℝ≥0 mΩ) (I : ι → ℝ≥0 → Ω → ℝ)
    (hm : ∀ i, Martingale (I i) ℱ P) (s : Finset ι) : Martingale (finiteItoDriverSum I s) ℱ P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [finiteItoDriverSum, Finset.sum_empty]; exact martingale_zero ℝ ℱ P
  | @insert i s hi ih =>
    simpa only [finiteItoDriverSum, Finset.sum_insert hi] using (hm i).add ih

lemma finiteItoDriverSum_continuous (I : ι → ℝ≥0 → Ω → ℝ)
    (hp : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => I i t ω)) (s : Finset ι) :
    ∀ᵐ ω ∂P, Continuous (fun t => finiteItoDriverSum I s t ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [finiteItoDriverSum, Finset.sum_empty, Pi.zero_apply]; exact Filter.Eventually.of_forall fun _ => continuous_const
  | @insert i s hi ih =>
    filter_upwards [hp i, ih] with ω hpi hs
    simpa only [finiteItoDriverSum, Finset.sum_insert hi, Pi.add_apply, Pi.add_def] using hpi.add hs

lemma finiteItoDriverSum_memLp_two (I : ι → ℝ≥0 → Ω → ℝ)
    (h2 : ∀ i t, MemLp (I i t) 2 P) (s : Finset ι) (t : ℝ≥0) :
    MemLp (finiteItoDriverSum I s t) 2 P := by
  have heq : finiteItoDriverSum I s t = fun ω => ∑ i ∈ s, I i t ω := by
    funext ω
    simp only [finiteItoDriverSum, Finset.sum_apply]
  rw [heq]
  exact memLp_finsetSum s (fun i _ => h2 i t)

lemma exists_finite_driver_ito_sum [IsProbabilityMeasure P] [Fintype ι]
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (K : ι → ℝ≥0 → Ω → ℝ) (ha : ∀ i, StronglyAdapted ℱ (K i))
    (hp : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => K i t ω)) (C : ι → ℕ → ℝ≥0)
    (hb : ∀ i (n : ℕ), ∀ᵐ ω ∂P, ∀ t ≤ (n : ℝ≥0), ‖K i t ω‖ ≤ (C i n : ℝ)) :
    ∃ I : ι → ℝ≥0 → Ω → ℝ,
      (∀ i, StronglyAdapted ℱ (I i) ∧ Martingale (I i) ℱ P ∧
        (∀ᵐ ω ∂P, Continuous (fun t => I i t ω)) ∧ (∀ t, MemLp (I i t) 2 P) ∧
          ∀ (n : ℕ) (t : ℝ≥0), t ≤ (n : ℝ≥0) → I i t =ᵐ[P]
            itoL2Value (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) t
              (horizonAdaptedInput ℱ (K i) (ha i) (hp i) (C i n) n (hb i n))) ∧
        Martingale (finiteItoDriverSum I Finset.univ) ℱ P ∧
          (∀ᵐ ω ∂P, Continuous (fun t => finiteItoDriverSum I Finset.univ t ω)) ∧
            ∀ t, MemLp (finiteItoDriverSum I Finset.univ t) 2 P := by
  have hex (i) := exists_global_locally_bounded_ito (hB i) ℱ (hBa i) (hind i) (K i) (ha i) (hp i) (C i) (hb i)
  choose I hIa hIm hIp hI2 _ hIv using hex
  exact ⟨I, fun i => ⟨hIa i, hIm i, hIp i, hI2 i, hIv i⟩,
    finiteItoDriverSum_martingale ℱ I hIm _, finiteItoDriverSum_continuous I hIp _,
    finiteItoDriverSum_memLp_two I hI2 _⟩

end LaguerreGeneral.Internal
