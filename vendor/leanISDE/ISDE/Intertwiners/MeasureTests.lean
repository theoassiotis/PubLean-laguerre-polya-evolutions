import ISDE.Intertwiners.FellerDensity
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! Measure determination and the upgrade from (C_0) tests to weak
convergence used in Theorem 2.10 of arXiv:2408.00717v2. -/

open Filter MeasureTheory Set
open scoped Topology ZeroAtInfty CompactlySupported

namespace ISDE

variable {S : Type*} [TopologicalSpace S]

/-- Regard a compactly supported continuous function as a vanishing-at-infinity
test. -/
def compactSupportToC0 (f : C(S, ℝ)) (hf : HasCompactSupport f) : C₀(S, ℝ) :=
  ⟨f, by
    apply tendsto_const_nhds.congr'
    filter_upwards [hf.compl_mem_cocompact] with x hx
    exact (image_eq_zero_of_notMem_tsupport hx).symm⟩

@[simp]
theorem compactSupportToC0_apply (f : C(S, ℝ)) (hf : HasCompactSupport f) (x : S) :
    compactSupportToC0 f hf x = f x := rfl

variable [MeasurableSpace S] [BorelSpace S] [LocallyCompactSpace S] [T2Space S]

/-- Equality on (C_0) tests determines finite regular measures. -/
theorem measure_ext_of_integral_c0 {μ ν : Measure S} [μ.Regular] [ν.Regular]
    (h : ∀ f : C₀(S, ℝ), ∫ x, f x ∂μ = ∫ x, f x ∂ν) : μ = ν :=
  Measure.ext_of_integral_eq_on_compactlySupported fun f =>
    h (compactSupportToC0 f.toContinuousMap f.hasCompactSupport)

/-- Upgrade from convergence of (C_0) tests to weak convergence when the
limit is a probability. The cutoff around a compact subset of each open set
gives the lower bound in Portmanteau. -/
theorem probability_tendsto_of_integral_c0 [PolishSpace S]
    {I : Type*} {l : Filter I} [l.IsCountablyGenerated]
    {μ : ProbabilityMeasure S} {ν : I → ProbabilityMeasure S}
    (h : ∀ f : C₀(S, ℝ), Tendsto (fun i => ∫ x, f x ∂(ν i : Measure S)) l
      (𝓝 (∫ x, f x ∂(μ : Measure S)))) :
    Tendsto ν l (𝓝 μ) := by
  rcases l.eq_or_neBot with rfl | _
  · simp
  apply tendsto_of_forall_isOpen_le_liminf'
  intro U hU
  have hbounded (i : I) : (ν i : Measure S) U ≤ 1 :=
    (measure_mono (subset_univ _)).trans (by simp)
  refine (le_liminf_iff (isCoboundedUnder_ge_of_le (x := 1) l
    hbounded) (by isBoundedDefault)).2 (fun r hr => ?_)
  have hUne : (μ : Measure S) U ≠ ⊤ := measure_ne_top _ _
  obtain ⟨K, hKU, hK, hKr⟩ := hU.measurableSet.exists_lt_isCompact_of_ne_top hUne hr
  obtain ⟨g, hgK, hgU, hgC, hg⟩ := exists_continuous_one_zero_of_isCompact
    hK hU.isClosed_compl (disjoint_compl_right_iff_subset.mpr hKU)
  let f := compactSupportToC0 g hgC
  have hKle : (μ : Measure S) K ≤ ENNReal.ofReal (∫ x, f x ∂(μ : Measure S)) := by
    apply (f.toBCF.integrable (μ := (μ : Measure S))).measure_le_integral
    · exact Eventually.of_forall fun x => (hg x).1
    · exact fun x hx => le_of_eq (hgK hx).symm
  have hUle (i : I) : ENNReal.ofReal (∫ x, f x ∂(ν i : Measure S)) ≤ (ν i : Measure S) U :=
    integral_le_measure (μ := (ν i : Measure S))
      (fun x _ => (hg x).2) (fun x hx => le_of_eq (hgU hx))
  have hlim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (h f)
  filter_upwards [hlim.eventually (lt_mem_nhds (hKr.trans_le hKle))] with i hi
  exact hi.trans_le (hUle i)

/-- For probability laws the integral bounds extend convergence on a dense
linear space of tests to all vanishing-at-infinity tests. -/
theorem probability_integral_tendsto_of_dense {I : Type*} {l : Filter I}
    {μ : ProbabilityMeasure S} {ν : I → ProbabilityMeasure S}
    (D : Submodule ℝ C₀(S, ℝ)) (hD : Dense (D : Set C₀(S, ℝ)))
    (h : ∀ f ∈ D, Tendsto (fun i => ∫ x, f x ∂(ν i : Measure S)) l
      (𝓝 (∫ x, f x ∂(μ : Measure S)))) (f : C₀(S, ℝ)) :
    Tendsto (fun i => ∫ x, f x ∂(ν i : Measure S)) l (𝓝 (∫ x, f x ∂(μ : Measure S))) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.mp (hD f) (ε / 3) (by linarith)
  rw [dist_eq_norm] at hfg
  filter_upwards [Metric.tendsto_nhds.mp (h g hg) (ε / 3) (by linarith)] with i hi
  let A := integralC0 (ν i : Measure S)
  let B := integralC0 (μ : Measure S)
  change dist (A g) (B g) < ε / 3 at hi
  change dist (A f) (B f) < ε
  have h₁ : dist (A f) (A g) < ε / 3 := by
    rw [dist_eq_norm, ← map_sub]
    exact (norm_integralC0_apply_le _ _).trans_lt hfg
  have h₂ : dist (B g) (B f) < ε / 3 := by
    rw [dist_comm, dist_eq_norm, ← map_sub]
    exact (norm_integralC0_apply_le _ _).trans_lt hfg
  have ht := (dist_triangle (A f) (A g) (B f)).trans
    (add_le_add_right (dist_triangle (A g) (B g) (B f)) _)
  linarith

end ISDE
