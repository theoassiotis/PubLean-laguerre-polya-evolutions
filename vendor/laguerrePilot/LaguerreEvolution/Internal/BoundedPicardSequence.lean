module

public import LaguerreEvolution.Internal.BoundedPicardStep
import Mathlib.Tactic

/-! Construct the complete stochastic Picard sequence from initial data and
bounded continuous coefficients. Every successor and actual integral is
produced. This theorem does not assert convergence or source SDE existence. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma exists_bounded_picard_sequence {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (b σ : ℝ → ℝ) (hbc : Continuous b) (hσc : Continuous σ) (Cb Cσ : ℝ≥0)
    (hb : ∀ z, ‖b z‖ ≤ (Cb : ℝ)) (hσ : ∀ z, ‖σ z‖ ≤ (Cσ : ℝ))
    (ξ : Ω → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ) (hξ2 : MemLp ξ 2 P) :
    ∃ X I : ℕ → ℝ≥0 → Ω → ℝ,
      X 0 = (fun _ => ξ) ∧
      (∀ n, StronglyAdapted ℱ (X n) ∧
        (∀ᵐ ω ∂P, Continuous (fun t => X n t ω)) ∧
        (∀ t, MemLp (X n t) 2 P) ∧ (X n 0 =ᵐ[P] ξ)) ∧
      (∀ n, StronglyAdapted ℱ (I n) ∧ Martingale (I n) ℱ P ∧
        (∀ᵐ ω ∂P, Continuous (fun t => I n t ω)) ∧ (∀ t, MemLp (I n t) 2 P) ∧
        (∀ T, ∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => σ (X n t ω)) T ∧
            I n T =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H) ∧
        (∀ T, (∫ ω, I n T ω ∂P) = 0) ∧
        ∀ T, (∫ ω, I n T ω ^ 2 ∂P) ≤ (Cσ : ℝ) ^ 2 * T) ∧
      (∀ᵐ ω ∂P, ∀ n T, X (n + 1) T ω = ξ ω +
        (∫ r in Ioc (0 : ℝ) (T : ℝ), b (X n r.toNNReal ω)) + I n T ω) ∧
      (∀ n T, ∃ H : predictableL2Closure ℱ P,
        (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => σ (X n t ω)) T ∧
          (fun ω => X (n + 1) T ω - X (n + 1) 0 ω -
            ∫ r in Ioc (0 : ℝ) (T : ℝ), b (X n r.toNNReal ω)) =ᵐ[P]
              itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H) ∧
      ∀ n T, (∫ ω, (X (n + 1) T ω - ξ ω) ^ 2 ∂P) ≤
        2 * (Cb : ℝ) ^ 2 * (T : ℝ) ^ 2 + 2 * (Cσ : ℝ) ^ 2 * T := by
  let S := {Y : ℝ≥0 → Ω → ℝ // StronglyAdapted ℱ Y ∧
    (∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) ∧ (∀ t, MemLp (Y t) 2 P) ∧ (Y 0 =ᵐ[P] ξ)}
  let y0 : S := ⟨fun _ => ξ,
    (fun t => hξa.mono (ℱ.mono (show (0 : ℝ≥0) ≤ t from bot_le))),
    Eventually.of_forall (fun _ => continuous_const), (fun _ => hξ2), Filter.EventuallyEq.rfl⟩
  have hex (Y : S) : ∃ Z : S, ∃ I : ℝ≥0 → Ω → ℝ,
      StronglyAdapted ℱ I ∧ Martingale I ℱ P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => I t ω)) ∧ (∀ t, MemLp (I t) 2 P) ∧
      (∀ T, ∃ H : predictableL2Closure ℱ P,
        (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => σ (Y.val t ω)) T ∧
          I T =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H) ∧
      (∀ T, (∫ ω, I T ω ∂P) = 0) ∧
      (∀ T, (∫ ω, I T ω ^ 2 ∂P) ≤ (Cσ : ℝ) ^ 2 * T) ∧
      (∀ᵐ ω ∂P, ∀ T, Z.val T ω = ξ ω +
        (∫ r in Ioc (0 : ℝ) (T : ℝ), b (Y.val r.toNNReal ω)) + I T ω) ∧
      ∀ T, (∫ ω, (Z.val T ω - ξ ω) ^ 2 ∂P) ≤
        2 * (Cb : ℝ) ^ 2 * (T : ℝ) ^ 2 + 2 * (Cσ : ℝ) ^ 2 * T := by
    obtain ⟨Z, I, hZa, hZc, hZ2, hZ0, hIa, hIm, hIc, hI2, hIH, hm, he, hEq, hcap⟩ :=
      exists_bounded_picard_step hB ℱ hBa hind b σ hbc hσc Cb Cσ hb hσ ξ hξa hξ2
        Y.val Y.property.1 Y.property.2.1
    exact ⟨⟨Z, hZa, hZc, hZ2, hZ0⟩, I, hIa, hIm, hIc, hI2, hIH, hm, he, hEq, hcap⟩
  choose f J hJa hJm hJc hJ2 hJH hJmean hJenergy hStep hCap using hex
  let seq : ℕ → S := fun n => f^[n] y0
  let X := fun n => (seq n).val
  let I := fun n => J (seq n)
  have hnext (n : ℕ) : X (n + 1) = (f (seq n)).val := by
    simp only [X, seq, Function.iterate_succ_apply']
  have hstep (n : ℕ) : ∀ᵐ ω ∂P, ∀ T, X (n + 1) T ω = ξ ω +
      (∫ r in Ioc (0 : ℝ) (T : ℝ), b (X n r.toNNReal ω)) + I n T ω := by
    simpa only [hnext, X, I] using hStep (seq n)
  refine ⟨X, I, rfl, (fun n => (seq n).property), ?_, ae_all_iff.mpr hstep, ?_, ?_⟩
  · exact fun n => ⟨hJa (seq n), hJm (seq n), hJc (seq n), hJ2 (seq n), hJH (seq n),
      hJmean (seq n), hJenergy (seq n)⟩
  · intro n T
    obtain ⟨H, hH, hIH⟩ := hJH (seq n) T
    refine ⟨H, hH, ?_⟩
    filter_upwards [hIH, hstep n, (seq (n + 1)).property.2.2.2] with ω hIω hstepω hzero
    have heq := hstepω T
    change X (n + 1) 0 ω = ξ ω at hzero
    change I n T ω = _ at hIω
    linarith only [heq, hzero, hIω]
  · intro n T
    simpa only [hnext, X] using hCap (seq n) T

end LaguerreGeneral.Internal
