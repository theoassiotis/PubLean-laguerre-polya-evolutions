module

public import LaguerreGeneral.Frozen.Probability
public import LaguerreGeneral.Internal.KernelBasics
public import LaguerreEvolution.Internal.OrderedPolynomialSeparation
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Tactic

/-! The literal Dixon–Anderson measures form a measurable probability kernel
on strict upper cube states. No value is assigned to a colliding upper state. -/

@[expose] public section

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace LaguerreGeneral.Internal

lemma measurableSet_pair_interlacingRegion (n : ℕ) :
    MeasurableSet {z : (Fin (n + 1) → ℝ) × (Fin n → ℝ) |
      z.2 ∈ interlacingRegion n z.1} := by
  change MeasurableSet {z : (Fin (n + 1) → ℝ) × (Fin n → ℝ) |
    ∀ i : Fin n, z.1 i.castSucc ≤ z.2 i ∧ z.2 i ≤ z.1 i.succ}
  simp only [ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  simpa only [Set.inter_def, Set.mem_ofPred_eq] using
    (measurableSet_le (f := fun z : (Fin (n + 1) → ℝ) × (Fin n → ℝ) => z.1 i.castSucc)
      (g := fun z => z.2 i) (by fun_prop) (by fun_prop)).inter
      (measurableSet_le (f := fun z : (Fin (n + 1) → ℝ) × (Fin n → ℝ) => z.2 i)
        (g := fun z => z.1 i.succ) (by fun_prop) (by fun_prop))

lemma measurable_pair_dixonAndersonDensityExpr (n : ℕ) (θ : ℝ) :
    Measurable (fun z : (Fin (n + 1) → ℝ) × (Fin n → ℝ) =>
      dixonAndersonDensityExpr n θ z.1 z.2) := by
  unfold dixonAndersonDensityExpr
  fun_prop

lemma measurable_dixonAndersonMeasureExpr (n : ℕ) (θ : ℝ) :
    Measurable (dixonAndersonMeasureExpr n θ) := by
  have hm : Measurable (fun x : Fin (n + 1) → ℝ =>
      (volume : Measure (Fin n → ℝ)).withDensity
        ((interlacingRegion n x).indicator
          (fun y => ENNReal.ofReal (dixonAndersonDensityExpr n θ x y)))) := by
    apply measurable_withDensity
    exact (measurable_pair_dixonAndersonDensityExpr n θ).ennreal_ofReal.indicator
      (measurableSet_pair_interlacingRegion n)
  convert hm using 1
  funext x
  exact (withDensity_indicator (measurableSet_interlacingRegion n x) _).symm

/-- Strict upper states in the unit cube, including endpoint coordinates. -/
def strictOrderedUnitCube (n : ℕ) : Set (Fin n → ℝ) :=
  {x | StrictMono x ∧ x ∈ Icc (0 : Fin n → ℝ) 1}

lemma measurableSet_strictOrderedUnitCube (n : ℕ) :
    MeasurableSet (strictOrderedUnitCube n) := by
  have hm : MeasurableSet {x : Fin n → ℝ | StrictMono x} := by
    simp only [StrictMono, ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_lt (by fun_prop) (by fun_prop)
  exact hm.inter measurableSet_Icc

/-- Exactly the source density measure at every strict upper cube state. -/
noncomputable def dixonAndersonCubeKernel (n : ℕ) (θ : ℝ) :
    Kernel (strictOrderedUnitCube (n + 1)) (Fin n → ℝ) where
  toFun x := dixonAndersonMeasureExpr n θ x.val
  measurable' := (measurable_dixonAndersonMeasureExpr n θ).comp measurable_subtype_coe

lemma dixonAndersonCubeKernel_apply (n : ℕ) (θ : ℝ)
    (x : strictOrderedUnitCube (n + 1)) :
    dixonAndersonCubeKernel n θ x = dixonAndersonMeasureExpr n θ x.val := rfl

lemma dixonAndersonCubeKernel_isMarkov (n : ℕ) (θ : ℝ) (hθ : 0 < θ) :
    IsMarkovKernel (dixonAndersonCubeKernel n θ) where
  isProbabilityMeasure x := dixonAnderson_probability_of_pos n θ hθ x.val x.property.1

lemma dixonAndersonCubeKernel_ae_orderedCube (n : ℕ) (θ : ℝ)
    (x : strictOrderedUnitCube (n + 1)) :
    ∀ᵐ y ∂dixonAndersonCubeKernel n θ x, y ∈ orderedUnitCube n := by
  apply (dixonAndersonMeasureExpr_ae_mem n θ x.val).mono
  intro y hy
  refine ⟨monotone_of_mem_interlacingRegion n x.val x.property.1.monotone hy, ?_⟩
  constructor
  · intro i
    exact (x.property.2.1 i.castSucc).trans (hy i).1
  · intro i
    exact (hy i).2.trans (x.property.2.2 i.succ)

end LaguerreGeneral.Internal
