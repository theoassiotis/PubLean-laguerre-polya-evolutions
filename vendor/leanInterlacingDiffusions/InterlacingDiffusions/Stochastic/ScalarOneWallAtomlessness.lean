module

public import InterlacingDiffusions.Analysis.ScalarRegularEndpointLamperti
public import InterlacingDiffusions.Stochastic.ReflectedScalarLamperti
public import InterlacingDiffusions.Stochastic.ScalarOneWallLifetime

/-! Fixed-time atomlessness of the actual one-sided reflecting path under
the coefficient assumptions at a selected finite regular endpoint. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {l u : ℝ} {ξ : Ω → ℝ}

/-- The unstopped observation of a compact one-wall path carries no
fixed-time point mass on its actual capped prefix, including its physical
reflecting wall and the instant of its artificial opposite cutoff. -/
theorem CompactScalarOneWallSolution.fixedTime_prefix_null_of_bcPlus
    (S : CompactScalarOneWallSolution P B hB ℱ hBa hind (fun z => Real.sqrt (2 * a z)) b isLower l u ξ)
    (R : ScalarDiffusionRegularOn a b I)
    (D : ScalarRegularEndpointLimits a b I (if isLower then l else u))
    (hDom : Icc l u \ {if isLower then l else u} ⊆ I) (hlu : l < u)
    (hξ : ∀ ω, ξ ω ∈ Icc l u) (T : ℝ≥0) {t : ℝ≥0} (ht : 0 < t) (y : ℝ) :
    P {ω | t ≤ compactScalarOneWallExit isLower l u (fun s ω => S.path ω s) T ω ∧
      S.path ω t = y} = 0 := by
  let X : ℝ≥0 → Ω → ℝ := fun t ω => S.path ω t
  let τ := compactScalarOneWallExit isLower l u X T
  have hdom : ∀ᵐ ω ∂P, ∀ s ≤ τ ω, X s ω ∈ Icc l u := by
    filter_upwards [S.wall_bound] with ω hw s hs
    have h0 : X 0 ω ∈ Icc l u := by simpa only [X, S.initial] using hξ ω
    exact compactScalarOneWallExit_prefix_mem isLower l u (S.path ω).continuous h0 hw hs
  obtain ⟨A, hAX, _⟩ := S.prefix_equation T
  let L : Ω → C(ℝ≥0, ℝ) := compactScalarOneWall true l u
  let U : Ω → C(ℝ≥0, ℝ) := compactScalarOneWall false l u
  let Q := A.toTwoWall L U
    (hdom.mono fun ω h s hs => by rw [hAX]; exact (h s hs).1)
    (hdom.mono fun ω h s hs => by rw [hAX]; exact (h s hs).2)
  obtain ⟨f, hf, hN⟩ := D.exists_C2_unitNoise_on_compact R isLower hlu hDom
  have hC := D.continuousOn_compact R hDom
  have hσ : ContinuousOn (fun z => Real.sqrt (2 * a z)) (Icc l u) :=
    Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul hC.1)
  have hσpos (z : ℝ) (hz : z ∈ Icc l u) : 0 < Real.sqrt (2 * a z) :=
    Real.sqrt_pos_of_pos (mul_pos (by norm_num) (D.positive_on_compact R hDom z hz))
  have hQ : Q.path = X := by cases isLower <;> exact hAX
  cases isLower <;>
    simpa only [hQ] using Q.fixedTime_null_of_C2_unitNoise f hf hC.2 hσ hσpos hN hlu ht y

/-- The actual subprobability at a positive time prior to the artificial
compact cutoff has no singleton mass. -/
theorem CompactScalarOneWallSolution.fixedTime_singleton_zero_before_cutoff_of_bcPlus
    (S : CompactScalarOneWallSolution P B hB ℱ hBa hind (fun z => Real.sqrt (2 * a z)) b isLower l u ξ)
    (R : ScalarDiffusionRegularOn a b I)
    (D : ScalarRegularEndpointLimits a b I (if isLower then l else u))
    (hDom : Icc l u \ {if isLower then l else u} ⊆ I) (hlu : l < u)
    (hξ : ∀ ω, ξ ω ∈ Icc l u) {t : ℝ≥0} (ht : 0 < t) (y : ℝ) :
    (Measure.map (fun ω => S.path ω t) (P.restrict {ω | (t : WithTop ℝ≥0) <
      compactScalarOneWallLifetime isLower l u (fun s ω => S.path ω s) ω})) {y} = 0 := by
  rw [Measure.map_apply ((S.adapted t).mono (ℱ.le t)).measurable (measurableSet_singleton _),
    Measure.restrict_apply (((S.adapted t).mono (ℱ.le t)).measurable (measurableSet_singleton _))]
  apply measure_mono_null _ (S.fixedTime_prefix_null_of_bcPlus R D hDom hlu hξ t ht y)
  intro ω hω
  refine ⟨?_, hω.1⟩
  apply WithTop.coe_le_coe.mp
  rw [compactScalarOneWallExit_eq_min_lifetime]
  exact le_min le_rfl hω.2.le

/-- Exhausting the interval preserves absence of singleton mass in the
actual surviving measure of the maximal one-sided reflecting solution. -/
theorem ScalarOneWallFamily.fixedTime_singleton_zero_before_lifetime_of_bcPlus
    {wall : ℝ} {E : ScalarOneWallExhaustion I isLower wall}
    (F : ScalarOneWallFamily P B hB ℱ hBa hind (fun z => Real.sqrt (2 * a z)) b E ξ)
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    {t : ℝ≥0} (ht : 0 < t) (y : ℝ) :
    (Measure.map (F.path t) (P.restrict {ω | (t : WithTop ℝ≥0) < F.lifetime ω})) {y} = 0 := by
  let N (n : ℕ) := {ω | t ≤ F.clock n ω ∧ (F.compact n).path ω t = y}
  have hN (n : ℕ) : P (N n) = 0 := by
    have hD : ScalarRegularEndpointLimits a b I (if isLower then E.lower n else E.upper n) := by
      simpa only [E.physical_wall] using D
    have hDom : Icc (E.lower n) (E.upper n) \ {if isLower then E.lower n else E.upper n} ⊆ I := by
      simpa only [E.physical_wall] using E.chart_subset n
    exact (F.compact n).fixedTime_prefix_null_of_bcPlus R hD hDom (E.lower_lt_upper n)
      (F.initial_mem n) (scalarInteriorHorizon n) ht y
  rw [Measure.map_apply ((F.path_adapted t).mono (ℱ.le t)).measurable (measurableSet_singleton _),
    Measure.restrict_apply (((F.path_adapted t).mono (ℱ.le t)).measurable (measurableSet_singleton _))]
  apply measure_mono_null_ae _ (measure_iUnion_null hN)
  filter_upwards [F.path_push_prefix] with ω hω hEq
  obtain ⟨n, hn⟩ := (F.clock_lt_lifetime_coverage ω t).mp hEq.2
  exact mem_iUnion.mpr ⟨n, hn.le, (hω n t hn.le).1.symm.trans hEq.1⟩

end InterlacingDiffusions.Stochastic
