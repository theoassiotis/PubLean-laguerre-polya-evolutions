module

public import LaguerreEvolution.Internal.AdaptedTimePrimitive
public import LaguerreEvolution.Internal.BoundedItoMomentBounds
import Mathlib.Tactic

/-! Produce an actual scalar stochastic Picard output with bounded continuous
coefficients depending on an ENTIRE finite-dimensional adapted input. This is an iteration
producer, not a fixed point or singular Jacobi solution theorem. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma exists_bounded_coupled_picard_step {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (n : ℕ) (b σ : (Fin n → ℝ) → ℝ) (hbc : Continuous b) (hσc : Continuous σ) (Cb Cσ : ℝ≥0)
    (hb : ∀ z, ‖b z‖ ≤ (Cb : ℝ)) (hσ : ∀ z, ‖σ z‖ ≤ (Cσ : ℝ))
    (ξ : Ω → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ) (hξ2 : MemLp ξ 2 P)
    (Y : ℝ≥0 → Ω → Fin n → ℝ) (hYa : StronglyAdapted ℱ Y)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) :
    ∃ X I : ℝ≥0 → Ω → ℝ,
      StronglyAdapted ℱ X ∧ (∀ᵐ ω ∂P, Continuous (fun t => X t ω)) ∧
      (∀ t, MemLp (X t) 2 P) ∧ (X 0 =ᵐ[P] ξ) ∧
      StronglyAdapted ℱ I ∧ Martingale I ℱ P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => I t ω)) ∧ (∀ t, MemLp (I t) 2 P) ∧
      (∀ T, ∃ H : predictableL2Closure ℱ P,
        (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => σ (Y t ω)) T ∧
          I T =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H) ∧
      (∀ T, (∫ ω, I T ω ∂P) = 0) ∧
      (∀ T, (∫ ω, I T ω ^ 2 ∂P) ≤ (Cσ : ℝ) ^ 2 * T) ∧
      (∀ᵐ ω ∂P, ∀ T, X T ω = ξ ω +
        (∫ r in Ioc (0 : ℝ) (T : ℝ), b (Y r.toNNReal ω)) + I T ω) ∧
      ∀ T, (∫ ω, (X T ω - ξ ω) ^ 2 ∂P) ≤
        2 * (Cb : ℝ) ^ 2 * (T : ℝ) ^ 2 + 2 * (Cσ : ℝ) ^ 2 * T := by
  let D := fun t ω => b (Y t ω)
  let K := fun t ω => σ (Y t ω)
  have hDa : StronglyAdapted ℱ D := fun t => hbc.comp_stronglyMeasurable (hYa t)
  have hKa : StronglyAdapted ℱ K := fun t => hσc.comp_stronglyMeasurable (hYa t)
  have hDc : ∀ᵐ ω ∂P, Continuous (fun t => D t ω) := hYc.mono fun _ h => hbc.comp h
  have hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω) := hYc.mono fun _ h => hσc.comp h
  have hDb : ∀ᵐ ω ∂P, ∀ t, ‖D t ω‖ ≤ (Cb : ℝ) := Eventually.of_forall fun ω t => hb (Y t ω)
  have hKb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (Cσ : ℝ) := Eventually.of_forall fun ω t => hσ (Y t ω)
  obtain ⟨I, hIa, hIm, hIc, hI2, hIH⟩ := exists_global_bounded_ito_terminal hB ℱ hBa hind K hKa hKc Cσ hKb
  let A := adaptedTimePrimitive D
  have hAa := adaptedTimePrimitive_stronglyAdapted ℱ D hDa
  obtain ⟨hAI, hAc⟩ := adaptedTimePrimitive_spec P D hDc
  have hA2 (t) : MemLp (A t) 2 P := adaptedTimePrimitive_memLp_two P ℱ D hDa hDc Cb hDb t
  let X := fun t ω => ξ ω + A t ω + I t ω
  have hXa : StronglyAdapted ℱ X := fun t =>
    ((hξa.mono (ℱ.mono (show (0 : ℝ≥0) ≤ t from bot_le))).add (hAa t)).add (hIa t)
  have hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) := by
    filter_upwards [hAc, hIc] with ω hac hic
    exact (continuous_const.add hac).add hic
  have hX2 (t) : MemLp (X t) 2 P := (hξ2.add (hA2 t)).add (hI2 t)
  have hX0 : X 0 =ᵐ[P] ξ := by
    obtain ⟨H, hH, hI⟩ := hIH 0
    have hz := hI.trans (ito_terminal_cutoff_zero hB.toIsPreBrownianReal ℱ hBa hind K H hH)
    filter_upwards [hz] with ω hω
    simp only [X, A, adaptedTimePrimitive_zero, Pi.zero_apply, add_zero, hω]
  have hm := ito_terminal_characterization_zero_mean hB.toIsPreBrownianReal ℱ hBa hind K I hIm hIH
  have he := ito_terminal_characterization_energy_le hB.toIsPreBrownianReal ℱ hBa hind K I Cσ hKb hIH
  refine ⟨X, I, hXa, hXc, hX2, hX0, hIa, hIm, hIc, hI2, hIH, hm, he, ?_, ?_⟩
  · filter_upwards [hAI] with ω hω
    intro T
    exact congrArg (fun z : ℝ => ξ ω + z + I T ω) (hω T)
  · intro T
    have hAb := (adaptedTimePrimitive_bound P D hDc Cb hDb).mono fun _ h => h T
    have hAe := integral_sq_le_of_ae_bound (hA2 T) ((Cb : ℝ) * T) (by positivity) hAb
    have hi : Integrable (fun ω => 2 * A T ω ^ 2 + 2 * I T ω ^ 2) P :=
      ((hA2 T).integrable_sq.const_mul 2).add ((hI2 T).integrable_sq.const_mul 2)
    have hle : ∀ ω, (X T ω - ξ ω) ^ 2 ≤ 2 * A T ω ^ 2 + 2 * I T ω ^ 2 := by
      intro ω
      dsimp only [X]
      nlinarith only [sq_nonneg (A T ω - I T ω)]
    calc
      _ ≤ ∫ ω, 2 * A T ω ^ 2 + 2 * I T ω ^ 2 ∂P :=
        integral_mono ((hX2 T).sub hξ2).integrable_sq hi hle
      _ = 2 * (∫ ω, A T ω ^ 2 ∂P) + 2 * (∫ ω, I T ω ^ 2 ∂P) := by
        rw [integral_add ((hA2 T).integrable_sq.const_mul 2) ((hI2 T).integrable_sq.const_mul 2),
          integral_const_mul, integral_const_mul]
      _ ≤ 2 * ((Cb : ℝ) * T) ^ 2 + 2 * ((Cσ : ℝ) ^ 2 * T) := by linarith only [hAe, he T]
      _ = _ := by ring

end LaguerreGeneral.Internal
