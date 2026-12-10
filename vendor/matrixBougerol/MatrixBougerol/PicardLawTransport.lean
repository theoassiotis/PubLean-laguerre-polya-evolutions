module

public import MatrixBougerol.PicardLawTransportLimit





@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators ProbabilityTheory
open LaguerreGeneral.Internal MatrixBougerol.PicardLawTransportInduction
open MatrixBougerol.PicardLawTransportLimit

namespace MatrixBougerol.PicardLawTransport

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {n m : ℕ} {B : Fin m → ℝ≥0 → Ω → ℝ} {C : Fin m → ℝ≥0 → Ω' → ℝ}

/-- Actual canonical Picard limits and their complete drivers have equal
joint laws. No convergence or energy assumption occurs in this transport
lemma; the separate source producer proves these limits are SDE solutions. -/
theorem canonical_picard_limits_joint_identDistrib
    (hB : ∀ a, IsBrownianReal (B a) P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P)
    (hBi : iIndepFun (fun a ω t => B a t ω) P)
    (hC : ∀ a, IsBrownianReal (C a) Q) (𝒢 : Filtration ℝ≥0 mΩ')
    (hCa : ∀ a, StronglyAdapted 𝒢 (C a))
    (hinc : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => C a t ω - C a s ω) inferInstance) (𝒢 s) Q)
    (hCi : iIndepFun (fun a ω t => C a t ω) Q)
    (b : (Fin n → ℝ) → Fin n → ℝ) (σ : (Fin n → ℝ) → Fin n → Fin m → ℝ)
    (hb : ∀ i, Continuous (fun z => b z i))
    (hσ : ∀ i a, Continuous (fun z => σ z i a))
    (x₀ : Fin n → ℝ) (X : ℕ → ℝ≥0 → Ω → Fin n → ℝ)
    (Y : ℕ → ℝ≥0 → Ω' → Fin n → ℝ)
    (hX0 : X 0 = fun _ _ => x₀) (hY0 : Y 0 = fun _ _ => x₀)
    (hXa : ∀ k, StronglyAdapted ℱ (X k)) (hYa : ∀ k, StronglyAdapted 𝒢 (Y k))
    (hXc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t => X k t ω))
    (hYc : ∀ k, ∀ᵐ ω ∂Q, Continuous (fun t => Y k t ω))
    (hXrec : ∀ᵐ ω ∂P, ∀ k T i, X (k + 1) T ω i = x₀ i +
      (∫ r in Ioc (0 : ℝ) (T : ℝ), b (X k r.toNNReal ω) i) +
      ∑ a, continuousLocalIto (hB a) ℱ (hBa a) (hind a)
        (fun t ω => σ (X k t ω) i a)
        (fun t => (hσ i a).comp_stronglyMeasurable (hXa k t))
        ((hXc k).mono fun _ h => (hσ i a).comp h) T ω)
    (hYrec : ∀ᵐ ω ∂Q, ∀ k T i, Y (k + 1) T ω i = x₀ i +
      (∫ r in Ioc (0 : ℝ) (T : ℝ), b (Y k r.toNNReal ω) i) +
      ∑ a, continuousLocalIto (hC a) 𝒢 (hCa a) (hinc a)
        (fun t ω => σ (Y k t ω) i a)
        (fun t => (hσ i a).comp_stronglyMeasurable (hYa k t))
        ((hYc k).mono fun _ h => (hσ i a).comp h) T ω) :
    IdentDistrib
      (fun ω => ((fun t => vectorPicardGlobalLimit X t ω), (fun p : Fin m × ℝ≥0 => B p.1 p.2 ω)))
      (fun ω => ((fun t => vectorPicardGlobalLimit Y t ω), (fun p : Fin m × ℝ≥0 => C p.1 p.2 ω))) P Q := by
  exact picard_globalLimit_joint_identDistrib B C X Y
    (fun a t => ((hBa a t).mono (ℱ.le t)).measurable)
    (fun a t => ((hCa a t).mono (𝒢.le t)).measurable)
    (fun k t => ((hXa k t).mono (ℱ.le t)).measurable)
    (fun k t => ((hYa k t).mono (𝒢.le t)).measurable)
    (picard_history_identDistrib hB ℱ hBa hind hBi hC 𝒢 hCa hinc hCi
      b σ hb hσ x₀ X Y hX0 hY0 hXa hYa hXc hYc hXrec hYrec)

end MatrixBougerol.PicardLawTransport
