module

public import LaguerreEvolution.Internal.WeightedItoSumLimit
public import LaguerreEvolution.Internal.BoundedItoWeightedQuadratic
public import LaguerreEvolution.Internal.QuadraticDriftPerturbation
import Mathlib.Tactic

/-! The actual scalar Itô-process formula with locally time-integrable drift,
bounded continuous adapted diffusion and derivative bounds along the state path.
All stochastic, drift, quadratic and Taylor limits are produced internally. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma scalar_ito_C2_bounded_fixedTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (X a K : ℝ≥0 → Ω → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (ha : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => a r.toNNReal ω) volume s t)
    (hKa : StronglyAdapted ℱ K) (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (C : ℝ≥0)
    (hKb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ))
    (hXI : ∀ S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand K S ∧
        (fun ω => X S ω - X 0 ω - ∫ r in Ioc (0 : ℝ) (S : ℝ), a r.toNNReal ω) =ᵐ[P]
          itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (C₁ C₂ : ℝ≥0)
    (h₁ : ∀ᵐ ω ∂P, ∀ t, ‖deriv f (X t ω)‖ ≤ (C₁ : ℝ))
    (h₂ : ∀ᵐ ω ∂P, ∀ t, ‖iteratedDeriv 2 f (X t ω)‖ ≤ (C₂ : ℝ)) (T : ℝ≥0) :
    ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => deriv f (X t ω) * K t ω) T ∧
      (fun ω => f (X T ω) - f (X 0 ω)) =ᵐ[P] fun ω =>
        itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H ω +
          (∫ r in Ioc (0 : ℝ) (T : ℝ), deriv f (X r.toNNReal ω) * a r.toNNReal ω) +
          (1 / 2 : ℝ) * ∫ r in Ioc (0 : ℝ) (T : ℝ), iteratedDeriv 2 f (X r.toNNReal ω) * K r.toNNReal ω ^ 2 := by
  let A := fun t ω => timeIntegralPrimitive (fun r : ℝ => a r.toNNReal ω) t
  let M := fun t ω => X t ω - X 0 ω - A t ω
  have hMI : ∀ S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand K S ∧
        M S =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H := hXI
  let L₁ := fun t ω => deriv f (X t ω)
  let L₂ := fun t ω => iteratedDeriv 2 f (X t ω)
  have hg₁ : Continuous (deriv f) := by
    simpa only [iteratedDeriv_one] using hf.continuous_iteratedDeriv 1 (by norm_num)
  have hg₂ : Continuous (iteratedDeriv 2 f) := hf.continuous_iteratedDeriv' 2
  have hL₁a : StronglyAdapted ℱ L₁ := fun t => hg₁.comp_stronglyMeasurable (hXa t)
  have hL₂a : StronglyAdapted ℱ L₂ := fun t => hg₂.comp_stronglyMeasurable (hXa t)
  have hL₁c : ∀ᵐ ω ∂P, Continuous (fun t => L₁ t ω) := hXc.mono fun _ h => hg₁.comp h
  have hL₂c : ∀ᵐ ω ∂P, Continuous (fun t => L₂ t ω) := hXc.mono fun _ h => hg₂.comp h
  obtain ⟨H, hH, hS⟩ := weightedItoSum_tendstoInMeasure hB.toIsPreBrownianReal ℱ hBa hind
    L₁ K hL₁a hKa hL₁c hKc C₁ C T h₁ hKb M hMI
  let I := itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H
  let S := fun n ω => ∑ i ∈ Finset.range (n + 1), L₁ (uniformItoTime T n i) ω *
    (M (uniformItoTime T n (i + 1)) ω - M (uniformItoTime T n i) ω)
  let V := fun n ω => ∑ i ∈ Finset.range (n + 1), L₁ (uniformItoTime T n i) ω *
    (A (uniformItoTime T n (i + 1)) ω - A (uniformItoTime T n i) ω)
  let Q := fun n ω => ∑ i ∈ Finset.range (n + 1), L₂ (uniformItoTime T n i) ω *
    (M (uniformItoTime T n (i + 1)) ω - M (uniformItoTime T n i) ω) ^ 2
  let QM := fun n ω => ∑ i ∈ Finset.range (n + 1),
    (M (uniformItoTime T n (i + 1)) ω - M (uniformItoTime T n i) ω) ^ 2
  let QA := fun n ω => ∑ i ∈ Finset.range (n + 1),
    (A (uniformItoTime T n (i + 1)) ω - A (uniformItoTime T n i) ω) ^ 2
  let D := fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ), L₁ r.toNNReal ω * a r.toNNReal ω
  let J := fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ), L₂ r.toNNReal ω * K r.toNNReal ω ^ 2
  let Z := fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ), K r.toNNReal ω ^ 2
  have hQ : TendstoInMeasure P Q atTop J := bounded_ito_weighted_quadratic_tendsto hB ℱ hBa hind
    L₂ K hL₂a hKa hL₂c hKc C₂ C T h₂ hKb M hMI
  have hQM : TendstoInMeasure P QM atTop Z := bounded_ito_quadratic_variation_of_terminal
    hB ℱ hBa hind K hKa hKc C hKb M hMI T
  have hQA : ∀ᵐ ω ∂P, Tendsto (fun n => QA n ω) atTop (nhds 0) := ha.mono fun ω h =>
    timeIntegralPrimitive_uniform_quadratic_tendsto (fun r : ℝ => a r.toNNReal ω) h T
  have hV : ∀ᵐ ω ∂P, Tendsto (fun n => V n ω) atTop (nhds (D ω)) := by
    filter_upwards [ha, hL₁c] with ω haω hLω
    exact timeIntegralPrimitive_weightedSum_tendsto (fun r : ℝ => a r.toNNReal ω) haω
      (fun t => L₁ t ω) hLω T
  obtain ⟨φ, hφ, hSae⟩ := hS.exists_seq_tendsto_ae
  obtain ⟨ψ, hψ, hQae⟩ := (hQ.comp hφ.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨χ, hχ, hQMₐ⟩ := (hQM.comp (hφ.comp hψ).tendsto_atTop).exists_seq_tendsto_ae
  let ns := (φ ∘ ψ) ∘ χ
  have hns : StrictMono ns := (hφ.comp hψ).comp hχ
  refine ⟨H, hH, ?_⟩
  filter_upwards [hSae, hQae, hQMₐ, hQA, hV, hXc, h₂] with ω hSω hQω hQMω hQAω hVω hXω h₂ω
  have hS' : Tendsto (fun n => S (ns n) ω) atTop (nhds (I ω)) := hSω.comp (hψ.comp hχ).tendsto_atTop
  have hQ' : Tendsto (fun n => Q (ns n) ω) atTop (nhds (J ω)) := hQω.comp hχ.tendsto_atTop
  have hQM' : Tendsto (fun n => QM (ns n) ω) atTop (nhds (Z ω)) := hQMω
  have hQA' : Tendsto (fun n => QA (ns n) ω) atTop (nhds 0) := hQAω.comp hns.tendsto_atTop
  have hV' : Tendsto (fun n => V (ns n) ω) atTop (nhds (D ω)) := hVω.comp hns.tendsto_atTop
  let da := fun n i => A (uniformItoTime T (ns n) (i + 1)) ω - A (uniformItoTime T (ns n) i) ω
  let dm := fun n i => M (uniformItoTime T (ns n) (i + 1)) ω - M (uniformItoTime T (ns n) i) ω
  have hdx (n i) : X (uniformItoTime T (ns n) (i + 1)) ω - X (uniformItoTime T (ns n) i) ω =
      da n i + dm n i := by dsimp only [da, dm, M]; ring
  have hQX : Tendsto (fun n => brownianQuadraticSum X (uniformItoTime T (ns n)) (ns n + 1) ω)
      atTop (nhds (Z ω)) := by
    have h := quadratic_perturbation_tendsto da dm (fun n => ns n + 1) hQA' (Z ω) hQM'
    simpa only [brownianQuadraticSum, hdx] using h
  have hR : Tendsto (fun n => secondOrderTaylorSum f
      (fun i => X (uniformItoTime T (ns n) i) ω) (ns n + 1)) atTop (nhds 0) :=
    taylor_uniform_mesh_tendsto_of_quadratic_tendsto f hf X T ω hXω ns hns.tendsto_atTop (Z ω) hQX
  let E := fun n => ∑ i ∈ Finset.range (ns n + 1), L₂ (uniformItoTime T (ns n) i) ω *
    ((X (uniformItoTime T (ns n) (i + 1)) ω - X (uniformItoTime T (ns n) i) ω) ^ 2 - dm n i ^ 2)
  have hE : Tendsto E atTop (nhds 0) := by
    have h := weighted_quadratic_perturbation_tendsto da dm
      (fun n i => L₂ (uniformItoTime T (ns n) i) ω) (fun n => ns n + 1) C₂
      (fun n i _ => by simpa only [Real.norm_eq_abs] using h₂ω (uniformItoTime T (ns n) i))
      hQA' (Z ω) hQM'
    simpa only [E, hdx] using h
  have heq (n) : f (X T ω) - f (X 0 ω) = S (ns n) ω + V (ns n) ω +
      (1 / 2 : ℝ) * (Q (ns n) ω + E n) +
        secondOrderTaylorSum f (fun i => X (uniformItoTime T (ns n) i) ω) (ns n + 1) := by
    have ht := secondOrderTaylorSum_mesh_identity f (fun i => X (uniformItoTime T (ns n) i) ω) (ns n + 1)
    rw [uniformItoTime_last, uniformItoTime_zero] at ht
    have hfirst : (∑ i ∈ Finset.range (ns n + 1), deriv f (X (uniformItoTime T (ns n) i) ω) *
        (X (uniformItoTime T (ns n) (i + 1)) ω - X (uniformItoTime T (ns n) i) ω)) = S (ns n) ω + V (ns n) ω := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [L₁, M]
      ring
    have hsecond : (∑ i ∈ Finset.range (ns n + 1), iteratedDeriv 2 f (X (uniformItoTime T (ns n) i) ω) *
        (X (uniformItoTime T (ns n) (i + 1)) ω - X (uniformItoTime T (ns n) i) ω) ^ 2) = Q (ns n) ω + E n := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [L₂, dm]
      ring
    rw [hfirst, hsecond] at ht
    exact ht
  have hlim := ((hS'.add hV').add ((hQ'.add hE).const_mul (1 / 2 : ℝ))).add hR
  have hconst : Tendsto (fun _ : ℕ => f (X T ω) - f (X 0 ω)) atTop
      (nhds (I ω + D ω + (1 / 2 : ℝ) * J ω)) := by
    simpa only [add_zero] using hlim.congr' (Filter.Eventually.of_forall fun n => (heq n).symm)
  exact tendsto_nhds_unique tendsto_const_nhds hconst

end LaguerreGeneral.Internal
