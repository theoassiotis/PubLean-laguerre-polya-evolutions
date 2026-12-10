module

public import LaguerreEvolution.Internal.BoundedVectorPicardStep
import Mathlib.Tactic

/-! Produce an entire coupled finite-dimensional Picard family from initial
data, retaining actual coordinate integrals and all-index/all-time recursion. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma exists_bounded_vector_picard_sequence {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ) (B : Fin n → ℝ≥0 → Ω → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (b σ : (Fin n → ℝ) → Fin n → ℝ) (hbc : Continuous b) (hσc : Continuous σ)
    (Cb Cσ : ℝ≥0) (hb : ∀ z i, ‖b z i‖ ≤ (Cb : ℝ)) (hσ : ∀ z i, ‖σ z i‖ ≤ (Cσ : ℝ))
    (ξ : Ω → Fin n → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ)
    (hξ2 : ∀ i, MemLp (fun ω => ξ ω i) 2 P) :
    ∃ X I : ℕ → ℝ≥0 → Ω → Fin n → ℝ,
      X 0 = (fun _ => ξ) ∧
      (∀ k, StronglyAdapted ℱ (X k) ∧ (∀ᵐ ω ∂P, Continuous (fun t => X k t ω)) ∧
        (∀ i t, MemLp (fun ω => X k t ω i) 2 P) ∧ (X k 0 =ᵐ[P] ξ)) ∧
      (∀ k, StronglyAdapted ℱ (I k) ∧ (∀ᵐ ω ∂P, Continuous (fun t => I k t ω)) ∧
        ∀ i, Martingale (fun t ω => I k t ω i) ℱ P ∧
          (∀ t, MemLp (fun ω => I k t ω i) 2 P) ∧
          (∀ T, ∃ H : predictableL2Closure ℱ P,
            (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => σ (X k t ω) i) T ∧
              (fun ω => I k T ω i) =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
          (∀ T, (∫ ω, I k T ω i ∂P) = 0) ∧
          ∀ T, (∫ ω, I k T ω i ^ 2 ∂P) ≤ (Cσ : ℝ) ^ 2 * T) ∧
      (∀ᵐ ω ∂P, ∀ k T i, X (k + 1) T ω i = ξ ω i +
        (∫ r in Ioc (0 : ℝ) (T : ℝ), b (X k r.toNNReal ω) i) + I k T ω i) ∧
      (∀ k i T, ∃ H : predictableL2Closure ℱ P,
        (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => σ (X k t ω) i) T ∧
          (fun ω => X (k + 1) T ω i - X (k + 1) 0 ω i -
            ∫ r in Ioc (0 : ℝ) (T : ℝ), b (X k r.toNNReal ω) i) =ᵐ[P]
              itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
      ∀ k i T, (∫ ω, (X (k + 1) T ω i - ξ ω i) ^ 2 ∂P) ≤
        2 * (Cb : ℝ) ^ 2 * (T : ℝ) ^ 2 + 2 * (Cσ : ℝ) ^ 2 * T := by
  let S := {Y : ℝ≥0 → Ω → Fin n → ℝ // StronglyAdapted ℱ Y ∧
    (∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) ∧
    (∀ i t, MemLp (fun ω => Y t ω i) 2 P) ∧ (Y 0 =ᵐ[P] ξ)}
  let y0 : S := ⟨fun _ => ξ,
    (fun t => hξa.mono (ℱ.mono (show (0 : ℝ≥0) ≤ t from bot_le))),
    Eventually.of_forall (fun _ => continuous_const), (fun i _ => hξ2 i), Filter.EventuallyEq.rfl⟩
  have hex (Y : S) : ∃ Z : S, ∃ I : ℝ≥0 → Ω → Fin n → ℝ,
      StronglyAdapted ℱ I ∧ (∀ᵐ ω ∂P, Continuous (fun t => I t ω)) ∧
      (∀ i, Martingale (fun t ω => I t ω i) ℱ P ∧
        (∀ t, MemLp (fun ω => I t ω i) 2 P) ∧
        (∀ T, ∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => σ (Y.val t ω) i) T ∧
            (fun ω => I T ω i) =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
        (∀ T, (∫ ω, I T ω i ∂P) = 0) ∧
        ∀ T, (∫ ω, I T ω i ^ 2 ∂P) ≤ (Cσ : ℝ) ^ 2 * T) ∧
      (∀ᵐ ω ∂P, ∀ T i, Z.val T ω i = ξ ω i +
        (∫ r in Ioc (0 : ℝ) (T : ℝ), b (Y.val r.toNNReal ω) i) + I T ω i) ∧
      ∀ i T, (∫ ω, (Z.val T ω i - ξ ω i) ^ 2 ∂P) ≤
        2 * (Cb : ℝ) ^ 2 * (T : ℝ) ^ 2 + 2 * (Cσ : ℝ) ^ 2 * T := by
    obtain ⟨Z, I, hZa, hZc, hZ2, hZ0, hIa, hIc, hIcoord, hrec, hcap⟩ :=
      exists_bounded_vector_picard_step n B hB ℱ hBa hind b σ hbc hσc Cb Cσ hb hσ
        ξ hξa hξ2 Y.val Y.property.1 Y.property.2.1
    exact ⟨⟨Z, hZa, hZc, hZ2, hZ0⟩, I, hIa, hIc, hIcoord, hrec, hcap⟩
  choose f J hJa hJc hJcoord hStep hCap using hex
  let seq : ℕ → S := fun k => f^[k] y0
  let X := fun k => (seq k).val
  let I := fun k => J (seq k)
  have hnext (k : ℕ) : X (k + 1) = (f (seq k)).val := by
    simp only [X, seq, Function.iterate_succ_apply']
  have hstep (k) : ∀ᵐ ω ∂P, ∀ T i, X (k + 1) T ω i = ξ ω i +
      (∫ r in Ioc (0 : ℝ) (T : ℝ), b (X k r.toNNReal ω) i) + I k T ω i := by
    simpa only [hnext, X, I] using hStep (seq k)
  refine ⟨X, I, rfl, (fun k => (seq k).property),
    (fun k => ⟨hJa (seq k), hJc (seq k), hJcoord (seq k)⟩), ae_all_iff.mpr hstep, ?_, ?_⟩
  · intro k i T
    obtain ⟨H, hH, hIH⟩ := (hJcoord (seq k) i).2.2.1 T
    refine ⟨H, hH, ?_⟩
    filter_upwards [hIH, hstep k, (seq (k + 1)).property.2.2.2] with ω hi hr hzero
    have heq := hr T i
    have hz := congrFun hzero i
    change X (k + 1) 0 ω i = ξ ω i at hz
    change I k T ω i = _ at hi
    linarith only [heq, hz, hi]
  · intro k i T
    simpa only [hnext, X] using hCap (seq k) i T

end LaguerreGeneral.Internal
