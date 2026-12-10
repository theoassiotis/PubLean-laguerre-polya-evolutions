module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Process.FiniteDimensionalLaws
public import Mathlib.Probability.Independence.Basic

/-!
# Cross-model laws of the actual Brownian drivers

The whole path law is derived from the pinned Brownian finite-dimensional
laws and projective-limit uniqueness. Finite independent coordinate families
then have the same joint path law on different probability spaces. No
universal stochastic-integral map or solution law is assumed.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace MatrixBougerol.PicardLawTransportBrownian

/-- Two actual pre-Brownian motions on different spaces have the same whole
product-measurable path law, when their evaluations are exactly measurable. -/
theorem brownian_path_identDistrib
    {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {B : ℝ≥0 → Ω → ℝ} {C : ℝ≥0 → Ω' → ℝ}
    (hB : IsPreBrownianReal B P) (hC : IsPreBrownianReal C Q)
    (mB : ∀ t, Measurable (B t)) (mC : ∀ t, Measurable (C t)) :
    IdentDistrib (fun ω t => B t ω) (fun ω t => C t ω) P Q := by
  have hBm : Measurable (fun ω t => B t ω) := Measurable.of_eval mB
  have hCm : Measurable (fun ω t => C t ω) := Measurable.of_eval mC
  have hP : IsProjectiveLimit (P.map (fun ω t => B t ω)) BrownianReal.projectiveFamily := by
    intro I
    rw [Measure.map_map (Finset.measurable_restrict I) hBm]
    exact (hB.hasLaw I).map_eq
  have hQ : IsProjectiveLimit (Q.map (fun ω t => C t ω)) BrownianReal.projectiveFamily := by
    intro I
    rw [Measure.map_map (Finset.measurable_restrict I) hCm]
    exact (hC.hasLaw I).map_eq
  exact ⟨hBm.aemeasurable, hCm.aemeasurable, hP.unique hQ⟩

/-- The entire finite independent Brownian coordinate family has the same
joint path law on different models, retaining every coordinate and time. -/
theorem brownian_family_identDistrib
    {ι Ω Ω' : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {B : ι → ℝ≥0 → Ω → ℝ} {C : ι → ℝ≥0 → Ω' → ℝ}
    (hB : ∀ i, IsPreBrownianReal (B i) P) (hC : ∀ i, IsPreBrownianReal (C i) Q)
    (mB : ∀ i t, Measurable (B i t)) (mC : ∀ i t, Measurable (C i t))
    (hBi : iIndepFun (fun i ω t => B i t ω) P)
    (hCi : iIndepFun (fun i ω t => C i t ω) Q) :
    IdentDistrib (fun ω i t => B i t ω) (fun ω i t => C i t ω) P Q := by
  have hBm i : Measurable (fun ω t => B i t ω) := Measurable.of_eval (mB i)
  have hCm i : Measurable (fun ω t => C i t ω) := Measurable.of_eval (mC i)
  refine ⟨(Measurable.of_eval hBm).aemeasurable, (Measurable.of_eval hCm).aemeasurable, ?_⟩
  rw [iIndepFun.map_fun_eq_pi_map (fun i => (hBm i).aemeasurable) hBi,
    iIndepFun.map_fun_eq_pi_map (fun i => (hCm i).aemeasurable) hCi]
  congr 1
  funext i
  exact (brownian_path_identDistrib (hB i) (hC i) (mB i) (mC i)).map_eq

/-- Real observation-field form of the same complete driver law. -/
theorem brownian_field_identDistrib
    {ι Ω Ω' : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {B : ι → ℝ≥0 → Ω → ℝ} {C : ι → ℝ≥0 → Ω' → ℝ}
    (hB : ∀ i, IsPreBrownianReal (B i) P) (hC : ∀ i, IsPreBrownianReal (C i) Q)
    (mB : ∀ i t, Measurable (B i t)) (mC : ∀ i t, Measurable (C i t))
    (hBi : iIndepFun (fun i ω t => B i t ω) P)
    (hCi : iIndepFun (fun i ω t => C i t ω) Q) :
    IdentDistrib (fun ω (p : ι × ℝ≥0) => B p.1 p.2 ω)
      (fun ω (p : ι × ℝ≥0) => C p.1 p.2 ω) P Q :=
  (brownian_family_identDistrib hB hC mB mC hBi hCi).comp
    (u := fun f : ι → ℝ≥0 → ℝ => fun p : ι × ℝ≥0 => f p.1 p.2)
    (Measurable.of_eval fun p : ι × ℝ≥0 => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1))

end MatrixBougerol.PicardLawTransportBrownian
