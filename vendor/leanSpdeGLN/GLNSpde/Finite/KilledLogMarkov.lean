module

public import GLNSpde.Finite.KilledLogGaussian
import Mathlib.Probability.Independence.Integration

/-! The deterministic-time Markov identity for actual independent log
Brownian coordinates, derived from their vector increment independence. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal Topology

namespace GLNSpde

theorem map_pair_restrict_of_indep {Ω E D : Type*}
    [MeasurableSpace E] [MeasurableSpace D] {m₀ m : MeasurableSpace Ω}
    {P : @Measure Ω m} [IsProbabilityMeasure P] (hm : m₀ ≤ m)
    {Z : Ω → E} {W : Ω → D} (hZ : Measurable[m₀] Z) (hW : Measurable W)
    (hind : Indep (MeasurableSpace.comap W inferInstance) m₀ P)
    {A : Set Ω} (hA : MeasurableSet[m₀] A) :
    (P.restrict A).map (fun ω => (Z ω, W ω)) =
      ((P.restrict A).map Z).prod (P.map W) := by
  have hZm : Measurable Z := hZ.mono hm le_rfl
  have hAm : MeasurableSet A := hm _ hA
  apply Measure.ext_prod
  intro U V hU hV
  rw [Measure.map_apply (hZm.prodMk hW) (hU.prod hV), Measure.restrict_apply ((hZm.prodMk hW) (hU.prod hV)),
    Measure.prod_prod, Measure.map_apply hZm hU, Measure.map_apply hW hV, Measure.restrict_apply (hZm hU)]
  have he : (fun ω => (Z ω, W ω)) ⁻¹' (U ×ˢ V) ∩ A = W ⁻¹' V ∩ (Z ⁻¹' U ∩ A) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod]
    tauto
  rw [he, (Indep_iff _ _ _).mp hind _ _ ⟨V, hV, rfl⟩ ((hZ hU).inter hA)]
  exact mul_comm _ _

/-- Conditional integration for a measurable past vector and an independent
future vector, with a bounded continuous terminal test. -/
theorem condExp_add_of_indep {Ω : Type*} {m₀ m : MeasurableSpace Ω}
    {P : @Measure Ω m} [IsProbabilityMeasure P] (hm : m₀ ≤ m)
    {n : ℕ} {Z W : Ω → Fin n → ℝ} (hZ : Measurable[m₀] Z) (hW : Measurable W)
    (hind : Indep (MeasurableSpace.comap W inferInstance) m₀ P)
    (F : (Fin n → ℝ) → ℝ) (hF : Continuous F) (C : ℝ) (hC : ∀ y, ‖F y‖ ≤ C) :
    P[fun ω => F (Z ω + W ω) | m₀] =ᵐ[P]
      fun ω => ∫ w, F (Z ω + w) ∂P.map W := by
  have hZm : Measurable Z := hZ.mono hm le_rfl
  have hFn : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F (p.1 + p.2)) :=
    hF.measurable.comp (measurable_fst.add measurable_snd)
  have hi : Integrable (fun ω => F (Z ω + W ω)) P :=
    (integrable_const C).mono' (hF.measurable.comp (hZm.add hW)).aestronglyMeasurable
      (ae_of_all _ fun _ => hC _)
  have hJc : Continuous (fun z : Fin n → ℝ => ∫ w, F (z + w) ∂P.map W) := by
    apply continuous_of_dominated (bound := fun _ => C)
    · intro z
      exact (hF.measurable.comp (measurable_const.add measurable_id)).aestronglyMeasurable
    · exact fun _ => ae_of_all _ fun _ => hC _
    · exact integrable_const _
    · exact ae_of_all _ fun _ => hF.comp (continuous_id.add continuous_const)
  have hJa : StronglyMeasurable[m₀] (fun ω => ∫ w, F (Z ω + w) ∂P.map W) :=
    (hJc.measurable.comp hZ).stronglyMeasurable
  have hJbound (ω : Ω) : ‖∫ w, F (Z ω + w) ∂P.map W‖ ≤ C := by
    simpa only [probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := P.map W) (ae_of_all _ fun w => hC (Z ω + w))
  have hJi : Integrable (fun ω => ∫ w, F (Z ω + w) ∂P.map W) P :=
    (integrable_const C).mono' (hJa.mono hm).aestronglyMeasurable (ae_of_all _ hJbound)
  apply (ae_eq_condExp_of_forall_setIntegral_eq hm hi
    (fun _ _ _ => hJi.integrableOn) _ hJa.aestronglyMeasurable).symm
  intro A hA _
  have hpair := map_pair_restrict_of_indep hm hZ hW hind hA
  have hAm : MeasurableSet A := hm _ hA
  calc
    (∫ ω in A, ∫ w, F (Z ω + w) ∂P.map W ∂P) =
        ∫ z, ∫ w, F (z + w) ∂P.map W ∂(P.restrict A).map Z := by
      rw [integral_map (hZm.aemeasurable) hJc.measurable.aestronglyMeasurable]
    _ = ∫ q, F (q.1 + q.2) ∂((P.restrict A).map Z).prod (P.map W) := by
      symm
      apply integral_prod
      exact (integrable_const C).mono' hFn.aestronglyMeasurable (ae_of_all _ fun _ => hC _)
    _ = ∫ ω in A, F (Z ω + W ω) ∂P := by
      rw [← hpair, integral_map (hZm.prodMk hW).aemeasurable hFn.aestronglyMeasurable]

end GLNSpde
