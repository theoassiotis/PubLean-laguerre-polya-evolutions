module

public import LaguerreEvolution.Internal.BoundedCoupledPicardStep
import Mathlib.Tactic

/-! A full coupled finite-dimensional stochastic Picard step. Each coordinate
uses its own actual driver; both coefficients may depend on the entire input.
Cross-driver independence is unnecessary for this construction. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma exists_bounded_vector_picard_step {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ) (B : Fin n → ℝ≥0 → Ω → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (b σ : (Fin n → ℝ) → Fin n → ℝ) (hbc : Continuous b) (hσc : Continuous σ)
    (Cb Cσ : ℝ≥0) (hb : ∀ z i, ‖b z i‖ ≤ (Cb : ℝ)) (hσ : ∀ z i, ‖σ z i‖ ≤ (Cσ : ℝ))
    (ξ : Ω → Fin n → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ)
    (hξ2 : ∀ i, MemLp (fun ω => ξ ω i) 2 P)
    (Y : ℝ≥0 → Ω → Fin n → ℝ) (hYa : StronglyAdapted ℱ Y)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) :
    ∃ X I : ℝ≥0 → Ω → Fin n → ℝ,
      StronglyAdapted ℱ X ∧ (∀ᵐ ω ∂P, Continuous (fun t => X t ω)) ∧
      (∀ i t, MemLp (fun ω => X t ω i) 2 P) ∧ (X 0 =ᵐ[P] ξ) ∧
      StronglyAdapted ℱ I ∧ (∀ᵐ ω ∂P, Continuous (fun t => I t ω)) ∧
      (∀ i, Martingale (fun t ω => I t ω i) ℱ P ∧
        (∀ t, MemLp (fun ω => I t ω i) 2 P) ∧
        (∀ T, ∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => σ (Y t ω) i) T ∧
            (fun ω => I T ω i) =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
        (∀ T, (∫ ω, I T ω i ∂P) = 0) ∧
        ∀ T, (∫ ω, I T ω i ^ 2 ∂P) ≤ (Cσ : ℝ) ^ 2 * T) ∧
      (∀ᵐ ω ∂P, ∀ T i, X T ω i = ξ ω i +
        (∫ r in Ioc (0 : ℝ) (T : ℝ), b (Y r.toNNReal ω) i) + I T ω i) ∧
      ∀ i T, (∫ ω, (X T ω i - ξ ω i) ^ 2 ∂P) ≤
        2 * (Cb : ℝ) ^ 2 * (T : ℝ) ^ 2 + 2 * (Cσ : ℝ) ^ 2 * T := by
  choose X I hXa hXc hX2 hX0 hIa hIm hIc hI2 hIH hm he hrec hcap using fun i =>
    exists_bounded_coupled_picard_step (hB i) ℱ (hBa i) (hind i) n
      (fun z => b z i) (fun z => σ z i) ((continuous_apply i).comp hbc) ((continuous_apply i).comp hσc)
      Cb Cσ (fun z => hb z i) (fun z => hσ z i) (fun ω => ξ ω i)
      ((continuous_apply i).comp_stronglyMeasurable hξa) (hξ2 i) Y hYa hYc
  let Z := fun t ω i => X i t ω
  let J := fun t ω i => I i t ω
  have hZa : StronglyAdapted ℱ Z := by
    intro t
    let : MeasurableSpace Ω := ℱ t
    have hm : Measurable[ℱ t] (Z t) := Measurable.of_eval fun i => (hXa i t).measurable
    exact hm.stronglyMeasurable
  have hJa : StronglyAdapted ℱ J := by
    intro t
    let : MeasurableSpace Ω := ℱ t
    have hm : Measurable[ℱ t] (J t) := Measurable.of_eval fun i => (hIa i t).measurable
    exact hm.stronglyMeasurable
  have hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω) := by
    filter_upwards [ae_all_iff.mpr hXc] with ω hω
    exact continuous_pi fun i => hω i
  have hJc : ∀ᵐ ω ∂P, Continuous (fun t => J t ω) := by
    filter_upwards [ae_all_iff.mpr hIc] with ω hω
    exact continuous_pi fun i => hω i
  have hZ0 : Z 0 =ᵐ[P] ξ := by
    filter_upwards [ae_all_iff.mpr hX0] with ω hω
    exact funext hω
  refine ⟨Z, J, hZa, hZc, hX2, hZ0, hJa, hJc,
    (fun i => ⟨hIm i, hI2 i, hIH i, hm i, he i⟩), ?_, hcap⟩
  filter_upwards [ae_all_iff.mpr hrec] with ω hω T i
  exact hω i T

end LaguerreGeneral.Internal
