module

public import LaguerreEvolution.Internal.JacobiSynchronousUniqueness
public import LaguerreEvolution.Internal.BoundedProcessExpectation
import Mathlib.Tactic

/-! Actual finite-vector L¹ distance, its continuous expectation and time
interchange from original adaptation, continuous paths and cube bounds. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

lemma finite_pi_dist_le_l1 (d : ℕ) (x y : Fin d → ℝ) : dist x y ≤ ∑ i, |x i-y i| := by
  apply (dist_pi_le_iff (Finset.sum_nonneg fun _ _ => abs_nonneg _)).mpr
  intro i
  rw [Real.dist_eq]
  exact Finset.single_le_sum (fun j _ => abs_nonneg (x j-y j)) (Finset.mem_univ i)

lemma vector_l1_distance_continuous_paths {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (d : ℕ) (X Y : ℝ≥0 → Ω → Fin d → ℝ)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) :
    ∀ᵐ ω ∂P, Continuous (fun t => ∑ i, |X t ω i-Y t ω i|) := by
  filter_upwards [hXc,hYc] with ω hx hy
  exact continuous_finsetSum _ fun i _ =>
    (((continuous_apply i).comp hx).sub ((continuous_apply i).comp hy)).abs

lemma vector_l1_distance_stronglyAdapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (d : ℕ) (X Y : ℝ≥0 → Ω → Fin d → ℝ)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y) :
    StronglyAdapted ℱ (fun t ω => ∑ i, |X t ω i-Y t ω i|) := by
  intro t
  exact Finset.stronglyMeasurable_fun_sum _ fun i _ =>
    continuous_abs.comp_stronglyMeasurable
      (((continuous_apply i).comp_stronglyMeasurable (hXa t)).sub
        ((continuous_apply i).comp_stronglyMeasurable (hYa t)))

lemma unitCube_l1_expectation_continuous_and_time_integral
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (d : ℕ) (X Y : ℝ≥0 → Ω → Fin d → ℝ)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hX : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ Icc (0 : Fin d → ℝ) 1)
    (hY : ∀ᵐ ω ∂P, ∀ t, Y t ω ∈ Icc (0 : Fin d → ℝ) 1) :
    Continuous (fun t => ∫ ω, ∑ i, |X t ω i-Y t ω i| ∂P) ∧
    ∀ T : ℝ≥0,
      Integrable (fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ), ∑ i, |X r.toNNReal ω i-Y r.toNNReal ω i|) P ∧
      (∫ ω, (∫ r in Ioc (0 : ℝ) (T : ℝ), ∑ i, |X r.toNNReal ω i-Y r.toNNReal ω i|) ∂P)=
        ∫ r in Ioc (0 : ℝ) (T : ℝ), (∫ ω, ∑ i, |X r.toNNReal ω i-Y r.toNNReal ω i| ∂P) := by
  let U := fun t ω => ∑ i, |X t ω i-Y t ω i|
  have hUa := vector_l1_distance_stronglyAdapted ℱ d X Y hXa hYa
  have hUc := vector_l1_distance_continuous_paths P d X Y hXc hYc
  have hUm (t : ℝ≥0) : AEStronglyMeasurable (U t) P := ((hUa t).mono (ℱ.le t)).aestronglyMeasurable
  have hUb : ∀ᵐ ω ∂P, ∀ t, ‖U t ω‖ ≤ ((d : ℝ≥0) : ℝ) := by
    filter_upwards [hX,hY] with ω hx hy t
    rw [Real.norm_eq_abs,abs_of_nonneg (unitCube_l1_distance_bound d _ _ (hx t) (hy t)).1]
    exact (unitCube_l1_distance_bound d _ _ (hx t) (hy t)).2
  exact ⟨bounded_process_expectation_continuous U hUm hUc d hUb,
    bounded_process_time_expectation U hUm hUc d hUb⟩

end LaguerreGeneral.Internal
