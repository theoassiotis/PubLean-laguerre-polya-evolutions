module

public import MatrixBougerol.PicardLawTransportStep
public import MatrixBougerol.ContinuousPredictableL2

/-! Actual predictable-horizon integral classes agree with the canonical
continuous local integral. This supplies the source Picard iterates' literal
canonical recursion without imposing additional energy hypotheses. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators ProbabilityTheory
open LaguerreGeneral.Internal MatrixBougerol.ContinuousPredictableL2

namespace MatrixBougerol.PicardLawTransportCanonical

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ}

theorem own_terminal_classes_eq_canonical
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (J : ℝ≥0 → Ω → ℝ) (hJc : ∀ᵐ ω ∂P, Continuous (fun t => J t ω))
    (hJt : ∀ T, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand K T ∧
      J T =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H) :
    ∀ᵐ ω ∂P, ∀ T, J T ω = continuousLocalIto hB ℱ hBa hind K hKa hKc T ω := by
  have heq (T) : J T =ᵐ[P] continuousLocalIto hB ℱ hBa hind K hKa hKc T := by
    obtain ⟨H, hH, hI⟩ := hJt T
    have hp : MemLp (horizonIntegrand K T) 2 (volume.prod P) := (Lp.memLp H.val).ae_eq hH
    let G := continuousPredictableL2Input ℱ K hKa hKc T hp
    have hG := continuousPredictableL2Input_coeFn ℱ K hKa hKc T hp
    have hHG : H = G := Subtype.ext (Lp.ext (hH.trans hG.symm))
    rw [hHG] at hI
    exact hI.trans (continuousLocalIto_terminal_of_memLp hB ℱ hBa hind K hKa hKc T hp).symm
  exact continuous_process_indistinguishable J _ hJc
    (continuousLocalIto_spec hB ℱ hBa hind K hKa hKc).2.1 heq

/-- A source Picard sequence with its actual own terminal Itô classes has
one all-time canonical recurrence. The supplied classes are verified
integrals, not a stochastic recurrence axiom. -/
theorem picard_recursion_canonical
    (n m : ℕ) (B : Fin m → ℝ≥0 → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P)
    (b : (Fin n → ℝ) → Fin n → ℝ) (σ : (Fin n → ℝ) → Fin n → Fin m → ℝ)
    (hσ : ∀ i a, Continuous (fun z => σ z i a)) (x₀ : Fin n → ℝ)
    (X : ℕ → ℝ≥0 → Ω → Fin n → ℝ) (I : ℕ → Fin n → Fin m → ℝ≥0 → Ω → ℝ)
    (hXa : ∀ k, StronglyAdapted ℱ (X k))
    (hXc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t => X k t ω))
    (hIc : ∀ k i a, ∀ᵐ ω ∂P, Continuous (fun t => I k i a t ω))
    (hIt : ∀ k i a T, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => σ (X k t ω) i a) T ∧
      I k i a T =ᵐ[P] itoTerminalIsometry (hB a).toIsPreBrownianReal ℱ (hBa a) (hind a) H)
    (hrec : ∀ᵐ ω ∂P, ∀ k T i, X (k + 1) T ω i = x₀ i +
      (∫ r in Ioc (0 : ℝ) (T : ℝ), b (X k r.toNNReal ω) i) + ∑ a, I k i a T ω) :
    ∀ᵐ ω ∂P, ∀ k T i, X (k + 1) T ω i = x₀ i +
      (∫ r in Ioc (0 : ℝ) (T : ℝ), b (X k r.toNNReal ω) i) +
      ∑ a, continuousLocalIto (hB a) ℱ (hBa a) (hind a)
        (fun t ω => σ (X k t ω) i a)
        (fun t => (hσ i a).comp_stronglyMeasurable (hXa k t))
        ((hXc k).mono fun _ h => (hσ i a).comp h) T ω := by
  have hc (k i a) := own_terminal_classes_eq_canonical (hB a) ℱ (hBa a) (hind a)
    (fun t ω => σ (X k t ω) i a)
    (fun t => (hσ i a).comp_stronglyMeasurable (hXa k t))
    ((hXc k).mono fun _ h => (hσ i a).comp h) (I k i a) (hIc k i a) (hIt k i a)
  filter_upwards [hrec, ae_all_iff.mpr fun k => ae_all_iff.mpr fun i => ae_all_iff.mpr fun a => hc k i a]
    with ω hr hi
  intro k T i
  rw [hr k T i]
  congr 1
  exact Finset.sum_congr rfl fun a _ => hi k i a T

end MatrixBougerol.PicardLawTransportCanonical
