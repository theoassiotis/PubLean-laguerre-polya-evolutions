import ISDE.Intertwiners.MeasureTests
import Mathlib.MeasureTheory.MeasurableSpace.Pi

/-! Products of vanishing-at-infinity tests determine finite-dimensional
observation laws. Approximation of open rectangles is the measure
determination step for the semigroup limits in §2.5. -/

open Filter MeasureTheory Set
open scoped Topology ZeroAtInfty

namespace ISDE

variable {E : Type*} [TopologicalSpace E] [PolishSpace E] [LocallyCompactSpace E]

private theorem exists_c0_openIndicator (U : Set E) (hU : IsOpen U) :
    ∃ f : ℕ → C₀(E, ℝ), (∀ n x, 0 ≤ f n x ∧ f n x ≤ 1) ∧
      ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (U.indicator (fun _ => (1 : ℝ)) x)) := by
  letI : LocallyCompactSpace U := hU.locallyCompactSpace
  let K (n : ℕ) := Subtype.val '' compactCovering U n
  have hK (n : ℕ) : IsCompact (K n) := (isCompact_compactCovering U n).image continuous_subtype_val
  have hKU (n : ℕ) : K n ⊆ U := by
    rintro _ ⟨y, _, rfl⟩
    exact y.property
  choose g hgK hgU hgC hg using fun n =>
    exists_continuous_one_zero_of_isCompact (hK n) hU.isClosed_compl
      (disjoint_compl_right_iff_subset.mpr (hKU n))
  let f (n : ℕ) := compactSupportToC0 (g n) (hgC n)
  refine ⟨f, fun n x => hg n x, fun x => ?_⟩
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx]
    obtain ⟨n, hn⟩ := exists_mem_compactCovering (⟨x, hx⟩ : U)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    exact (hgK m ⟨⟨x, hx⟩, compactCovering_subset U hm hn, rfl⟩).symm
  · rw [indicator_of_notMem hx]
    exact tendsto_const_nhds.congr fun n => (hgU n hx).symm

variable [MeasurableSpace E] [BorelSpace E] {I : Type*} [Fintype I]

private theorem measure_openRectangle_eq_of_integral_prod_c0
    {μ ν : Measure (I → E)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : I → C₀(E, ℝ), (∫ x, ∏ i, f i (x i) ∂μ) = ∫ x, ∏ i, f i (x i) ∂ν)
    (U : I → Set E) (hU : ∀ i, IsOpen (U i)) : μ (univ.pi U) = ν (univ.pi U) := by
  classical
  choose f hB hLim using fun i => exists_c0_openIndicator (U i) (hU i)
  let A := univ.pi U
  have hA : MeasurableSet A := MeasurableSet.univ_pi fun i => (hU i).measurableSet
  have hProd (x : I → E) :
      (∏ i, (U i).indicator (fun _ => (1 : ℝ)) (x i)) = A.indicator (fun _ => (1 : ℝ)) x := by
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      exact Finset.prod_eq_one fun i _ => indicator_of_mem (Set.mem_univ_pi.mp hx i) _
    · rw [indicator_of_notMem hx]
      obtain ⟨i, hi⟩ : ∃ i, x i ∉ U i := by
        simpa only [A, Set.mem_univ_pi, not_forall] using hx
      exact Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)
  have hInt (ρ : Measure (I → E)) [IsFiniteMeasure ρ] :
      Tendsto (fun n => ∫ x, ∏ i, f i n (x i) ∂ρ) atTop (𝓝 (ρ.real A)) := by
    rw [← integral_indicator_one hA]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ae_of_all _ fun x => ?_)
      (integrable_const _) (ae_of_all _ fun x => ?_)
    · exact (continuous_finsetProd Finset.univ fun i _ =>
        (f i n).continuous.comp (continuous_apply i)).aestronglyMeasurable
    · rw [norm_prod]
      refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
      rw [Real.norm_of_nonneg (hB i n (x i)).1]
      exact (hB i n (x i)).2
    · change Tendsto (fun n => ∏ i, f i n (x i)) atTop (𝓝 (A.indicator (fun _ => (1 : ℝ)) x))
      rw [← hProd]
      exact tendsto_finsetProd Finset.univ fun i _ => hLim i (x i)
  have hEq : μ.real A = ν.real A := tendsto_nhds_unique ((hInt μ).congr (fun n => h fun i => f i n)) (hInt ν)
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ A) (measure_ne_top ν A)).mp hEq

/-- Equality on products of C₀ coordinate tests determines a finite
measure on the finite product. -/
theorem measure_ext_of_integral_prod_c0 {μ ν : Measure (I → E)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : I → C₀(E, ℝ), (∫ x, ∏ i, f i (x i) ∂μ) = ∫ x, ∏ i, f i (x i) ∂ν) : μ = ν := by
  let C : I → Set (Set E) := fun _ => {U | IsOpen U}
  have hGen : MeasurableSpace.pi = MeasurableSpace.generateFrom (univ.pi '' univ.pi C) :=
    (generateFrom_eq_pi (fun _ => (BorelSpace.measurable_eq (α := E)).symm)
      (fun _ => ⟨fun _ => univ, fun _ => isOpen_univ, iUnion_const _⟩)).symm
  refine ext_of_generate_finite _ hGen (IsPiSystem.pi fun _ => isPiSystem_isOpen) ?_ ?_
  · rintro _ ⟨U, hU, rfl⟩
    exact measure_openRectangle_eq_of_integral_prod_c0 h U fun i => hU i (mem_univ i)
  · simpa only [Set.pi_univ] using
      measure_openRectangle_eq_of_integral_prod_c0 h (fun _ => univ) fun _ => isOpen_univ

/-- The probability-measure version of product-test determination. -/
theorem probabilityMeasure_ext_of_integral_prod_c0 {μ ν : ProbabilityMeasure (I → E)}
    (h : ∀ f : I → C₀(E, ℝ), (∫ x, ∏ i, f i (x i) ∂(μ : Measure (I → E))) =
      ∫ x, ∏ i, f i (x i) ∂(ν : Measure (I → E))) : μ = ν :=
  ProbabilityMeasure.toMeasure_injective (measure_ext_of_integral_prod_c0 h)

end ISDE
