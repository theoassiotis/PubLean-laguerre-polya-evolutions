module

public import LaguerreEvolution.Internal.BoundedLipschitzVectorLocalSDE
import Mathlib.Tactic

/-! Centered moment control produced for any actual bounded-coefficient local
SDE, not just for the particular constructed Picard solution. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma bounded_coupled_local_sde_centered_cap {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (d : ℕ) (b σ : (Fin d → ℝ) → ℝ) (hbc : Continuous b) (Cb Cσ : ℝ≥0)
    (hb : ∀ z, ‖b z‖ ≤ (Cb : ℝ)) (hσ : ∀ z, ‖σ z‖ ≤ (Cσ : ℝ))
    (i : Fin d) (X : ℝ≥0 → Ω → Fin d → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (hX2 : ∀ j t, MemLp (fun ω => X t ω j) 2 P)
    (S : ℝ≥0) (H : predictableL2Closure ℱ P)
    (hH : (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => σ (X t ω)) S)
    (hXI : (fun ω => X S ω i - X 0 ω i - ∫ r in Ioc (0 : ℝ) (S : ℝ), b (X r.toNNReal ω)) =ᵐ[P]
      itoTerminalIsometry hB ℱ hBa hind H) :
    (∫ ω, (X S ω i - X 0 ω i) ^ 2 ∂P) ≤
      2 * (Cb : ℝ) ^ 2 * (S : ℝ) ^ 2 + 2 * (Cσ : ℝ) ^ 2 * S := by
  let D := fun t ω => b (X t ω)
  let A := fun ω => ∫ r in Ioc (0 : ℝ) (S : ℝ), D r.toNNReal ω
  let M := fun ω => X S ω i - X 0 ω i - A ω
  have hDa : StronglyAdapted ℱ D := fun t => hbc.comp_stronglyMeasurable (hXa t)
  have hDc : ∀ᵐ ω ∂P, Continuous (fun t => D t ω) := hXc.mono fun _ h => hbc.comp h
  have hDb : ∀ᵐ ω ∂P, ∀ t, ‖D t ω‖ ≤ (Cb : ℝ) := Eventually.of_forall fun ω t => hb (X t ω)
  have hAeq := (adaptedTimePrimitive_spec P D hDc).1.mono fun _ h => h S
  have hA2 : MemLp A 2 P := (memLp_congr_ae hAeq).mp
    (adaptedTimePrimitive_memLp_two P ℱ D hDa hDc Cb hDb S)
  have hAb : ∀ᵐ ω ∂P, ‖A ω‖ ≤ (Cb : ℝ) * S := by
    filter_upwards [hAeq, adaptedTimePrimitive_bound P D hDc Cb hDb] with ω he hbω
    change ‖∫ r in Ioc (0 : ℝ) (S : ℝ), D r.toNNReal ω‖ ≤ _
    rw [← he]
    exact hbω S
  have hAe := integral_sq_le_of_ae_bound hA2 ((Cb : ℝ) * S) (by positivity) hAb
  have hM2 : MemLp M 2 P := (memLp_congr_ae hXI).mpr (Lp.memLp _)
  have hMe : (∫ ω, M ω ^ 2 ∂P) ≤ (Cσ : ℝ) ^ 2 * S := by
    calc
      _ = ∫ ω, itoTerminalIsometry hB ℱ hBa hind H ω ^ 2 ∂P :=
        integral_congr_ae (hXI.mono fun _ h => congrArg (fun z : ℝ => z ^ 2) h)
      _ ≤ _ := bounded_cutoff_terminal_energy_le hB ℱ hBa hind (fun t ω => σ (X t ω)) Cσ S
        (Eventually.of_forall fun ω t => hσ (X t ω)) H hH
  have hi : Integrable (fun ω => 2 * A ω ^ 2 + 2 * M ω ^ 2) P :=
    (hA2.integrable_sq.const_mul 2).add (hM2.integrable_sq.const_mul 2)
  calc
    _ ≤ ∫ ω, 2 * A ω ^ 2 + 2 * M ω ^ 2 ∂P := by
      apply integral_mono ((hX2 i S).sub (hX2 i 0)).integrable_sq hi
      intro ω
      change (X S ω i - X 0 ω i) ^ 2 ≤ _
      dsimp only [M]
      nlinarith only [sq_nonneg (A ω - (X S ω i - X 0 ω i - A ω))]
    _ = 2 * (∫ ω, A ω ^ 2 ∂P) + 2 * (∫ ω, M ω ^ 2 ∂P) := by
      rw [integral_add (hA2.integrable_sq.const_mul 2) (hM2.integrable_sq.const_mul 2),
        integral_const_mul, integral_const_mul]
    _ ≤ 2 * ((Cb : ℝ) * S) ^ 2 + 2 * ((Cσ : ℝ) ^ 2 * S) := by linarith only [hAe, hMe]
    _ = _ := by ring

end LaguerreGeneral.Internal
