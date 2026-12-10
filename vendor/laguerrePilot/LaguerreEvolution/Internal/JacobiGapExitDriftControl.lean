module

public import LaguerreEvolution.Internal.JacobiGapSensor
public import LaguerreEvolution.Internal.VectorL1Expectation
import Mathlib.Tactic

/-! Concrete different-cutoff drift comparison before the actual common gap
exit, and its actual stopped-prefix integral bound. No comparison gate is used. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

lemma jacobi_cutoff_drift_difference_before_common_gap_exit
    {Ω : Type*} (n : ℕ) (a b θ δ ε η : ℝ) (hδ : 0 < δ) (hε : 0 < ε)
    (hδη : δ ≤ η) (hεη : ε ≤ η) (X Y : ℝ≥0 → Ω → Fin n → ℝ)
    (T s : ℝ≥0) (ω : Ω) (hY : Y s ω ∈ Icc (0 : Fin n → ℝ) 1)
    (hs : s < boundedClosedExitTime
      (fun t ω => min (jacobiGapSensor n η (X t ω)) (jacobiGapSensor n η (Y t ω))) T ω) (i : Fin n) :
    |jacobiDriftRegularization n a b θ δ (X s ω) i-jacobiDriftRegularization n a b θ ε (Y s ω) i| ≤
      (2 * |θ| * (|a+b|+n*(6/δ^2+8/δ^4)))*(∑ j,|X s ω j-Y s ω j|) := by
  have hpos := boundedClosedExitTime_before
    (fun t ω => min (jacobiGapSensor n η (X t ω)) (jacobiGapSensor n η (Y t ω))) T ω s hs
  rw [← jacobi_drift_cutoffs_eq_of_positive_gap_sensor n a b θ δ ε η hδ hε hδη hεη
    (Y s ω) hY (lt_min_iff.mp hpos).2 i]
  have h := (jacobiDriftRegularization_lipschitz n a b θ δ hδ i).dist_le_mul (X s ω) (Y s ω)
  rw [Real.dist_eq,Real.coe_toNNReal _ (by positivity)] at h
  exact h.trans (mul_le_mul_of_nonneg_left (finite_pi_dist_le_l1 n _ _) (by positivity))
lemma jacobi_cutoff_prefix_drift_abs_integral_bound
    {Ω : Type*} (n : ℕ) (a b θ δ ε η : ℝ) (hδ : 0 < δ) (hε : 0 < ε)
    (hδη : δ ≤ η) (hεη : ε ≤ η) (X Y : ℝ≥0 → Ω → Fin n → ℝ)
    (T t : ℝ≥0) (ω : Ω) (hXc : Continuous (fun s => X s ω))
    (hYc : Continuous (fun s => Y s ω))
    (hY : ∀ s,Y s ω ∈ Icc (0 : Fin n → ℝ) 1) (i : Fin n) :
    let ρ := boundedClosedExitTime
      (fun s ω => min (jacobiGapSensor n η (X s ω)) (jacobiGapSensor n η (Y s ω))) T ω
    (∫ r in Ioc (0 : ℝ) ((min t ρ : ℝ≥0) : ℝ),
      |jacobiDriftRegularization n a b θ δ (X r.toNNReal ω) i-
        jacobiDriftRegularization n a b θ ε (Y r.toNNReal ω) i|) ≤
      (2 * |θ| * (|a+b|+n*(6/δ^2+8/δ^4)))*
        (∫ r in Ioc (0 : ℝ) (t : ℝ),∑ j,
          |X (min r.toNNReal ρ) ω j-Y (min r.toNNReal ρ) ω j|) := by
  dsimp only
  let ρ := boundedClosedExitTime
    (fun s ω => min (jacobiGapSensor n η (X s ω)) (jacobiGapSensor n η (Y s ω))) T ω
  let L := 2 * |θ| * (|a+b|+n*(6/δ^2+8/δ^4))
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  let U := fun s => ∑ j,|X (min s ρ) ω j-Y (min s ρ) ω j|
  have hUc : Continuous U := by
    apply continuous_finsetSum
    intro j _hj
    exact ((((continuous_apply j).comp hXc).comp (continuous_id.min continuous_const)).sub
      (((continuous_apply j).comp hYc).comp (continuous_id.min continuous_const))).abs
  have hUi (S : ℝ≥0) : IntegrableOn (fun r : ℝ => U r.toNNReal) (Ioc (0 : ℝ) (S : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le S.coe_nonneg).mp
      ((hUc.comp continuous_real_toNNReal).intervalIntegrable 0 S)
  have hAc : Continuous (fun r : ℝ => |jacobiDriftRegularization n a b θ δ (X r.toNNReal ω) i-
      jacobiDriftRegularization n a b θ ε (Y r.toNNReal ω) i|) := by
    exact ((((jacobiDriftRegularization_lipschitz n a b θ δ hδ i).continuous.comp hXc).sub
      ((jacobiDriftRegularization_lipschitz n a b θ ε hε i).continuous.comp hYc)).abs).comp
        continuous_real_toNNReal
  have hAi (S : ℝ≥0) := (intervalIntegrable_iff_integrableOn_Ioc_of_le (μ := volume) S.coe_nonneg).mp
    (hAc.intervalIntegrable 0 S)
  change (∫ r in Ioc (0 : ℝ) ((min t ρ : ℝ≥0) : ℝ),
      |jacobiDriftRegularization n a b θ δ (X r.toNNReal ω) i-
        jacobiDriftRegularization n a b θ ε (Y r.toNNReal ω) i|) ≤
      L*(∫ r in Ioc (0 : ℝ) (t : ℝ),U r.toNNReal)
  calc
    _ ≤ ∫ r in Ioc (0 : ℝ) ((min t ρ : ℝ≥0) : ℝ),L*U r.toNNReal := by
      apply integral_mono_ae (hAi (min t ρ)) ((hUi (min t ρ)).const_mul L)
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (volume.ae_ne (ρ : ℝ))] with r hr hne
      have hrNN : r.toNNReal ≤ min t ρ := Real.toNNReal_le_iff_le_coe.mpr hr.2
      have hrρ : r.toNNReal < ρ := by
        apply lt_of_le_of_ne (hrNN.trans (min_le_right _ _))
        intro he
        apply hne
        exact (Real.coe_toNNReal r hr.1.le).symm.trans (congrArg (fun q : ℝ≥0 => (q : ℝ)) he)
      have h := jacobi_cutoff_drift_difference_before_common_gap_exit n a b θ δ ε η hδ hε hδη hεη
        X Y T r.toNNReal ω (hY _) hrρ i
      simpa only [L,U,min_eq_left hrρ.le] using h
    _ = L*(∫ r in Ioc (0 : ℝ) ((min t ρ : ℝ≥0) : ℝ),U r.toNNReal) := integral_const_mul _ _
    _ ≤ L*(∫ r in Ioc (0 : ℝ) (t : ℝ),U r.toNNReal) := by
      apply mul_le_mul_of_nonneg_left _ hL
      apply setIntegral_mono_set (hUi t)
      · exact Eventually.of_forall fun r => Finset.sum_nonneg fun _ _ => abs_nonneg _
      · exact Eventually.of_forall fun r hr => ⟨hr.1,hr.2.trans (NNReal.coe_le_coe.mpr (min_le_left t ρ))⟩

end LaguerreGeneral.Internal
