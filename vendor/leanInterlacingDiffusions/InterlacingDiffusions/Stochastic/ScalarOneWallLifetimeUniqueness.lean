module

public import InterlacingDiffusions.Stochastic.ScalarOneWallMaximal

/-! Same-basis uniqueness of the maximal one-sided solution, including
independence of the chosen artificial exhaustion. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic.ScalarOneWallFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall : ℝ} {ξ : Ω → ℝ}
  {E G : ScalarOneWallExhaustion I isLower wall}

private theorem lifetime_le_and_agreement
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (L : ℝ≥0) (hb : LipschitzOnWith L b I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
      (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)
    (F : ScalarOneWallFamily P B hB ℱ hBa hind (fun z => Real.sqrt (2 * a z)) b E ξ)
    (U : ScalarOneWallFamily P B hB ℱ hBa hind (fun z => Real.sqrt (2 * a z)) b G ξ) :
    ∀ᵐ ω ∂P, F.lifetime ω ≤ U.lifetime ω ∧
      ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < F.lifetime ω →
        F.path t ω = U.path t ω ∧ F.push t ω = U.push t ω := by
  have hChart (n : ℕ) : ∃ m : ℕ, n ≤ m ∧
      if isLower then E.cutoff n ≤ G.cutoff m else G.cutoff m ≤ E.cutoff n := by
    obtain ⟨N, hN⟩ := G.covers (E.cutoff n) (E.cutoff_mem n)
    let m := max n N
    have ho := G.ordered N m (le_max_right _ _)
    refine ⟨m, le_max_left _ _, ?_⟩
    cases isLower
    · exact ho.trans hN.le
    · exact hN.le.trans ho
  let m (n : ℕ) := Classical.choose (hChart n)
  have hm (n : ℕ) := Classical.choose_spec (hChart n)
  have hComp (n : ℕ) : ∀ᵐ ω ∂P, F.clock n ω ≤ U.clock (m n) ω ∧
      ∀ t ≤ F.clock n ω, (F.compact n).path ω t = (U.compact (m n)).path ω t ∧
        (F.compact n).push ω t = (U.compact (m n)).push ω t := by
    let j := m n
    have hD : ScalarRegularEndpointLimits a b I (if isLower then G.lower j else G.upper j) := by
      simpa only [G.physical_wall] using D
    have hDom : Icc (G.lower j) (G.upper j) \ {if isLower then G.lower j else G.upper j} ⊆ I := by
      simpa only [G.physical_wall] using G.chart_subset j
    obtain ⟨hBchart, _, hNchart⟩ := hD.compact_coefficients R isLower
      (G.lower_lt_upper j) hDom L hb hρ hnoise
    exact compactScalarOneWall_cross_chart_consistency (hm n).1 (hm n).2
      (F.compact n) (U.compact j) (F.initial_mem n) (U.initial_mem j) hρ 2 L hNchart hBchart
  filter_upwards [ae_all_iff.mpr hComp, F.path_push_prefix, U.path_push_prefix]
    with ω h hF hU
  refine ⟨iSup_le fun n => (WithTop.coe_le_coe.mpr (h n).1).trans
    (le_iSup (fun j => (U.clock j ω : WithTop ℝ≥0)) (m n)), ?_⟩
  intro t ht
  obtain ⟨n, hn⟩ := (F.clock_lt_lifetime_coverage ω t).mp ht
  have htm : t ≤ U.clock (m n) ω := hn.le.trans (h n).1
  have hAt := (h n).2 t hn.le
  exact ⟨((hF n t hn.le).1.trans hAt.1).trans ((hU (m n) t htm).1.symm),
    ((hF n t hn.le).2.trans hAt.2).trans ((hU (m n) t htm).2.symm)⟩

/-- Any two chosen artificial exhaustions on the same Brownian basis give
the same true lifetime and the same physical state and regulator throughout
the surviving path. -/
theorem path_push_lifetime_unique_of_bcPlus
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (L : ℝ≥0) (hb : LipschitzOnWith L b I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
      (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)
    (F : ScalarOneWallFamily P B hB ℱ hBa hind (fun z => Real.sqrt (2 * a z)) b E ξ)
    (U : ScalarOneWallFamily P B hB ℱ hBa hind (fun z => Real.sqrt (2 * a z)) b G ξ) :
    ∀ᵐ ω ∂P, F.lifetime ω = U.lifetime ω ∧
      ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < F.lifetime ω →
        F.path t ω = U.path t ω ∧ F.push t ω = U.push t ω := by
  filter_upwards [lifetime_le_and_agreement R D L hb hρ hnoise F U,
    lifetime_le_and_agreement R D L hb hρ hnoise U F] with ω hU hF
  exact ⟨le_antisymm hU.1 hF.1, hU.2⟩

end InterlacingDiffusions.Stochastic.ScalarOneWallFamily
