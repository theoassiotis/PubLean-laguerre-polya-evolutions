module

public import InterlacingDiffusions.Kernel.MarkovFunctionsFinite
public import Mathlib.Probability.Process.Adapted
import Mathlib.Tactic

/-! The finite observation laws derived from actual latent Markov FDD imply
the Markov property in the full original natural observation filtration. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology
namespace InterlacingDiffusions

variable {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]

theorem markov_bounded_integrable (μ : Measure A) [IsFiniteMeasure μ]
    (f : A → ℝ) (hf : Measurable f) (C : ℝ≥0) (hC : ∀ a, ‖f a‖ ≤ (C : ℝ)) :
    Integrable f μ :=
  (integrable_const (C : ℝ)).mono' hf.stronglyMeasurable.aestronglyMeasurable
    (Eventually.of_forall hC)

theorem markov_kernel_integral_bound (K : Kernel A A) [IsMarkovKernel K]
    (f : A → ℝ) (C : ℝ≥0) (hC : ∀ a, ‖f a‖ ≤ (C : ℝ)) (a : A) :
    ‖∫ b, f b ∂K a‖ ≤ (C : ℝ) := by
  simpa only [probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := K a) (Eventually.of_forall hC)

theorem markov_integral_measure_comp (ν : Measure A) [IsFiniteMeasure ν]
    (K : Kernel A A) [IsMarkovKernel K] (f : A → ℝ)
    (hf : Measurable f) (C : ℝ≥0) (hC : ∀ a, ‖f a‖ ≤ (C : ℝ)) :
    (∫ a, f a ∂(K ∘ₘ ν)) = ∫ a, ∫ b, f b ∂K a ∂ν := by
  have hi := markov_bounded_integrable (K ∘ₘ ν) f hf C hC
  rw [Measure.comp_eq_comp_const_apply] at hi ⊢
  exact Kernel.integral_comp hi

theorem measurableSet_markovCylinder (X : ℝ≥0 → Ω → A) (hX : ∀ t, Measurable (X t))
    (ts : List ℝ≥0) (U : ℝ≥0 → Set A) (hU : ∀ t, MeasurableSet (U t)) :
    MeasurableSet (markovCylinder X ts U) := by
  induction ts with
  | nil => simp [markovCylinder]
  | cons t ts ih =>
    have heq : markovCylinder X (t :: ts) U = X t ⁻¹' U t ∩ markovCylinder X ts U := by
      ext ω
      simp only [markovCylinder, mem_ofPred_eq, List.forall_mem_cons, mem_inter_iff, mem_preimage]
    rw [heq]
    exact (hX t (hU t)).inter ih

omit [MeasurableSpace Ω] in
/-- Every finite intersection from the original observation sigma-algebras
is an actual chronological observation cylinder. No countability assumption
on the time index is used. -/
theorem observation_intersection_eq_markovCylinder
    (X : ℝ≥0 → Ω → A) (s : ℝ≥0) (I : Finset (Iic s))
    (v : Iic s → Set Ω)
    (hv : ∀ i ∈ I, MeasurableSet[(inferInstance : MeasurableSpace A).comap (X i.val)] (v i)) :
    ∃ ts : List ℝ≥0, ts.Pairwise (· ≤ ·) ∧ (∀ r ∈ ts, r ≤ s) ∧
      ∃ U : ℝ≥0 → Set A, (∀ r, MeasurableSet (U r)) ∧
        (⋂ i ∈ I, v i) = markovCylinder X ts U := by
  classical
  have hex (i : Iic s) : ∃ V : Set A, MeasurableSet V ∧
      X i.val ⁻¹' V = if i ∈ I then v i else univ := by
    by_cases hi : i ∈ I
    · simpa only [ite_eq_left hi] using (MeasurableSpace.measurableSet_comap.mp (hv i hi))
    · exact ⟨univ, MeasurableSet.univ, by simp [hi]⟩
  choose V hV hpre using hex
  let ts := (I.sort (· ≤ ·)).map Subtype.val
  let U : ℝ≥0 → Set A := fun r => if hr : r ≤ s then V ⟨r, hr⟩ else univ
  have hts : ts.Pairwise (· ≤ ·) := by
    rw [show ts = (I.sort (· ≤ ·)).map Subtype.val from rfl, List.pairwise_map]
    exact (I.pairwise_sort (· ≤ ·)).imp (fun {a b} h => (show a.val ≤ b.val from h))
  have hmem (r : ℝ≥0) : r ∈ ts ↔ ∃ i : Iic s, i ∈ I ∧ i.val = r := by
    simp only [ts, List.mem_map, Finset.mem_sort]
  have hUi (i : Iic s) : U i.val = V i := by
    dsimp only [U]
    rw [dite_eq_left (show i.val ≤ s from i.property)]
  have hbound : ∀ r ∈ ts, r ≤ s := by
    intro r hr
    obtain ⟨i, _, rfl⟩ := (hmem r).mp hr
    exact i.property
  refine ⟨ts, hts, hbound, U, ?_, ?_⟩
  · intro r
    dsimp only [U]
    split_ifs with hr
    · exact hV _
    · exact MeasurableSet.univ
  · ext ω
    simp only [mem_iInter]
    change (∀ i ∈ I, ω ∈ v i) ↔ ∀ r ∈ ts, X r ω ∈ U r
    constructor
    · intro h r hr
      obtain ⟨i, hi, rfl⟩ := (hmem r).mp hr
      rw [hUi i]
      change ω ∈ X i.val ⁻¹' V i
      rw [hpre i, ite_eq_left hi]
      exact h i hi
    · intro h i hi
      have hr : i.val ∈ ts := (hmem i.val).mpr ⟨i, hi, rfl⟩
      have hh := h i.val hr
      rw [hUi i] at hh
      change ω ∈ X i.val ⁻¹' V i at hh
      rwa [hpre i, ite_eq_left hi] at hh


/-- Genuine finite-past transition laws imply the Markov property in the
full original natural filtration. The following theorem is a reusable bridge;
the Markov-functions consumer below PROVES its finite-law input. -/
theorem hasNaturalMarkovProperty_of_finite_future_laws
    [TopologicalSpace A] [MetrizableSpace A] [BorelSpace A]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : ℝ≥0 → Ω → A) (hX : ∀ t, StronglyMeasurable (X t))
    (P : MarkovTransitionFamily A)
    (hlaw : ∀ (ts : List ℝ≥0), ts.Pairwise (· ≤ ·) →
      ∀ s t : ℝ≥0, (∀ r ∈ ts, r ≤ s) → s ≤ t →
      ∀ U : ℝ≥0 → Set A, (∀ r, MeasurableSet (U r)) →
        (μ.restrict (markovCylinder X ts U)).map (X t) =
          P.kernel s t ∘ₘ ((μ.restrict (markovCylinder X ts U)).map (X s))) :
    HasNaturalMarkovProperty μ X hX P := by
  intro s t hst f hf C hC
  let g := fun ω => ∫ a, f a ∂P.kernel s t (X s ω)
  have hgK : StronglyMeasurable (fun x => ∫ a, f a ∂P.kernel s t x) :=
    hf.stronglyMeasurable.integral_kernel
  have hg : Integrable g μ := markov_bounded_integrable μ g
    (hgK.measurable.comp (hX s).measurable) C
    (fun ω => markov_kernel_integral_bound (P.kernel s t) f C hC (X s ω))
  have hfi : Integrable (fun ω => f (X t ω)) μ := markov_bounded_integrable μ
    (fun ω => f (X t ω)) (hf.comp (hX t).measurable) C (fun ω => hC _)
  have hgm : AEStronglyMeasurable[Filtration.natural X hX s] g μ :=
    (hgK.comp_measurable ((Filtration.stronglyAdapted_natural hX s).measurable)).aestronglyMeasurable
  apply condExp_natural_of_finite_intersections μ X hX s
    (fun ω => f (X t ω)) g hfi hg hgm
  intro I v hv
  obtain ⟨ts, hts, hbefore, U, hU, hevent⟩ :=
    observation_intersection_eq_markovCylinder X s I v hv
  rw [hevent]
  have heq := hlaw ts hts s t hbefore hst U hU
  have hKint := markov_integral_measure_comp
    ((μ.restrict (markovCylinder X ts U)).map (X s)) (P.kernel s t) f hf C hC
  have hfuture : (∫ ω in markovCylinder X ts U, f (X t ω) ∂μ) =
      ∫ a, f a ∂(P.kernel s t ∘ₘ ((μ.restrict (markovCylinder X ts U)).map (X s))) := by
    rw [← heq]
    exact (integral_map_of_stronglyMeasurable (hX t).measurable hf.stronglyMeasurable).symm
  rw [hfuture, hKint, integral_map_of_stronglyMeasurable (hX s).measurable hgK]

/-- Rogers–Pitman Markov-functions closure for an actual nonnegative-real-time
process. Full latent finite-dimensional transition laws, fibre support and
intertwining derive every finite observation moment and then the conditional
expectation in the entire original natural observation filtration. -/
theorem markovFunctions_natural_markov
    {B : Type*} [MeasurableSpace B]
    [TopologicalSpace A] [MetrizableSpace A] [BorelSpace A]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure A) [IsProbabilityMeasure ν]
    (P : MarkovTransitionFamily A) (Q : MarkovTransitionFamily B)
    (Λ : Kernel A B) [IsMarkovKernel Λ] (φ : B → A) (hφ : Measurable φ)
    (hsupport : ∀ a, ∀ᵐ b ∂Λ a, φ b = a)
    (hintertwine : ∀ s t, s ≤ t → Λ ∘ₖ P.kernel s t = Q.kernel s t ∘ₖ Λ)
    (Z : ℝ≥0 → Ω → B) (hZ : ∀ t, Measurable (Z t))
    (hX : ∀ t, StronglyMeasurable (fun ω => φ (Z t ω)))
    (hFDD : HasMarkovFiniteDimensionalLaws μ Z (Λ ∘ₘ ν) Q) :
    HasNaturalMarkovProperty μ (fun t ω => φ (Z t ω)) hX P := by
  apply hasNaturalMarkovProperty_of_finite_future_laws μ _ hX P
  intro ts hts s t hs hst U hU
  exact markovFunctions_finite_future_law μ ν P Q Λ hφ hsupport hintertwine Z hZ hFDD
    ts hts s t hs hst U hU


/-- The actual observed initial law is the prescribed initial measure,
not merely an unspecified distribution compatible with the transition family. -/
theorem markovFunctions_initial_law {B : Type*} [MeasurableSpace B]
    (μ : Measure Ω) (ν : Measure A) [IsFiniteMeasure ν]
    (Q : MarkovTransitionFamily B) (Λ : Kernel A B) [IsMarkovKernel Λ]
    (φ : B → A) (hφ : Measurable φ)
    (hsupport : ∀ a, ∀ᵐ b ∂Λ a, φ b = a)
    (Z : ℝ≥0 → Ω → B) (hZ : Measurable (Z 0))
    (hFDD : HasMarkovFiniteDimensionalLaws μ Z (Λ ∘ₘ ν) Q) :
    μ.map (fun ω => φ (Z 0 ω)) = ν := by
  change μ.map (φ ∘ Z 0) = ν
  rw [← Measure.map_map hφ hZ, hFDD.initial, link_observed_law ν Λ hφ hsupport]

/-- Full generic Markov-functions conclusion: the observed process starts
with ν and has P as transition family in its original full natural filtration.
The actual latent process FDD identification remains an explicit model input. -/
theorem markovFunctions_process
    {B : Type*} [MeasurableSpace B]
    [TopologicalSpace A] [MetrizableSpace A] [BorelSpace A]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure A) [IsProbabilityMeasure ν]
    (P : MarkovTransitionFamily A) (Q : MarkovTransitionFamily B)
    (Λ : Kernel A B) [IsMarkovKernel Λ] (φ : B → A) (hφ : Measurable φ)
    (hsupport : ∀ a, ∀ᵐ b ∂Λ a, φ b = a)
    (hintertwine : ∀ s t, s ≤ t → Λ ∘ₖ P.kernel s t = Q.kernel s t ∘ₖ Λ)
    (Z : ℝ≥0 → Ω → B) (hZ : ∀ t, Measurable (Z t))
    (hX : ∀ t, StronglyMeasurable (fun ω => φ (Z t ω)))
    (hFDD : HasMarkovFiniteDimensionalLaws μ Z (Λ ∘ₘ ν) Q) :
    μ.map (fun ω => φ (Z 0 ω)) = ν ∧
      HasNaturalMarkovProperty μ (fun t ω => φ (Z t ω)) hX P :=
  ⟨markovFunctions_initial_law μ ν Q Λ φ hφ hsupport Z (hZ 0) hFDD,
    markovFunctions_natural_markov μ ν P Q Λ φ hφ hsupport hintertwine Z hZ hX hFDD⟩

end InterlacingDiffusions
