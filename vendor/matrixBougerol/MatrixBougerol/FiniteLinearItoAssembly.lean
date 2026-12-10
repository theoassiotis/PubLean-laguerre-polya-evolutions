module

public import LaguerreEvolution.Internal.PredictableStepApproximation

/-! Finite deterministic linear combinations of actual scalar Itô integral classes. -/

@[expose] public section

open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal

namespace MatrixBougerol.FiniteLinearItoAssembly

/-- Literal finite deterministic linear combination of scalar processes. -/
noncomputable def finiteLinearProcess {α Ω : Type*} [Fintype α]
    (c : α → ℝ) (I : α → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ i, c i * I i t ω

set_option backward.isDefEq.respectTransparency false in
/-- The closure witness is constructed by the same finite linear combination. -/
lemma finite_linear_ito_terminal {α Ω : Type*} [Fintype α]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (c : α → ℝ) (K I : α → ℝ≥0 → Ω → ℝ)
    (hI : ∀ i S, ∃ G : predictableL2Closure ℱ P,
      (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (K i) S ∧
        I i S =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind G) :
    ∀ S, ∃ G : predictableL2Closure ℱ P,
      (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (finiteLinearProcess c K) S ∧
      finiteLinearProcess c I S =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind G := by
  classical
  intro S
  choose F hFK hFI using (fun i => hI i S)
  let G : predictableL2Closure ℱ P := ∑ i, c i • F i
  have hG : G.val = ∑ i, c i • (F i).val := by
    simp only [G, Submodule.coe_sum, Submodule.coe_smul]
  refine ⟨G, ?_, ?_⟩
  · rw [hG]
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => c i • (F i).val),
      ae_all_iff.mpr (fun i => Lp.coeFn_smul (c i) (F i).val), ae_all_iff.mpr hFK]
      with z hsum hsmul hF
    rw [hsum]
    calc
      _ = ∑ i, c i * horizonIntegrand (K i) S z := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hsmul i]
        change c i * (F i).val z = _
        rw [hF i]
      _ = _ := by
        by_cases hz : z ∈ itoTimeWindow S
        · simp only [horizonIntegrand, indicator_of_mem hz, finiteLinearProcess]
        · simp only [horizonIntegrand, indicator_of_notMem hz, mul_zero, Finset.sum_const_zero]
  · have hmap : itoTerminalIsometry hB ℱ hBa hind G =
        ∑ i, c i • itoTerminalIsometry hB ℱ hBa hind (F i) := by
      simp only [G, map_sum, map_smul]
    rw [hmap]
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      (fun i => c i • itoTerminalIsometry hB ℱ hBa hind (F i)),
      ae_all_iff.mpr (fun i => Lp.coeFn_smul (c i)
        (itoTerminalIsometry hB ℱ hBa hind (F i))), ae_all_iff.mpr hFI]
      with ω hsum hsmul hF
    rw [hsum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hsmul i]
    change c i * I i S ω = c i * itoTerminalIsometry hB ℱ hBa hind (F i) ω
    rw [hF i]

set_option backward.isDefEq.respectTransparency false in
/-- Deterministic finite linear combinations preserve the true martingale property. -/
lemma finite_linear_martingale {α Ω : Type*} [Fintype α]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (c : α → ℝ) (I : α → ℝ≥0 → Ω → ℝ)
    (hI : ∀ i, Martingale (I i) ℱ P) : Martingale (finiteLinearProcess c I) ℱ P := by
  classical
  have hsum (s : Finset α) : Martingale (fun t ω => ∑ i ∈ s, c i * I i t ω) ℱ P := by
    induction s using Finset.induction_on with
    | empty =>
      convert! (martingale_zero ℝ ℱ P : Martingale (0 : ℝ≥0 → Ω → ℝ) ℱ P) using 1
    | @insert i s hi ih =>
      have h := (Martingale.smul (c i) (hI i)).add ih
      convert! h using 1
      ext t ω
      simp only [Finset.sum_insert hi, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact hsum Finset.univ

set_option backward.isDefEq.respectTransparency false in
/-- Preserve adaptation, continuous paths and finite-time L² under the same combination. -/
lemma finite_linear_process_properties {α Ω : Type*} [Fintype α]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (c : α → ℝ) (I : α → ℝ≥0 → Ω → ℝ)
    (hIm : ∀ i, Martingale (I i) ℱ P)
    (hIc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => I i t ω))
    (hI2 : ∀ i t, MemLp (I i t) 2 P) :
    StronglyAdapted ℱ (finiteLinearProcess c I) ∧
      Martingale (finiteLinearProcess c I) ℱ P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => finiteLinearProcess c I t ω)) ∧
      (∀ t, MemLp (finiteLinearProcess c I t) 2 P) := by
  have hm := finite_linear_martingale ℱ c I hIm
  refine ⟨hm.stronglyAdapted, hm, ?_, ?_⟩
  · filter_upwards [ae_all_iff.mpr hIc] with ω hω
    exact continuous_finsetSum Finset.univ (fun i _ => (hω i).const_mul (c i))
  · intro t
    exact memLp_finsetSum Finset.univ (fun i _ => (hI2 i t).const_mul (c i))

end MatrixBougerol.FiniteLinearItoAssembly
