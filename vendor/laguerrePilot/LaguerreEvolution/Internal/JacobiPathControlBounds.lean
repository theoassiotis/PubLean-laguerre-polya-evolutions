module

public import LaguerreEvolution.Internal.VectorL1Expectation
public import LaguerreEvolution.Internal.JacobiDriftRegularization
import Mathlib.Tactic

/-! Actual L² control of cube-distance time primitives and deterministic
uniform prefix drift bounds. No moment, primitive or interchange gate is added. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

lemma unitCube_l1_time_primitive_energy
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (d : ℕ) (X Y : ℝ≥0 → Ω → Fin d → ℝ)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hX : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ Icc (0 : Fin d → ℝ) 1)
    (hY : ∀ᵐ ω ∂P, ∀ t, Y t ω ∈ Icc (0 : Fin d → ℝ) 1) (T : ℝ≥0) :
    MemLp (fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ),∑ i,|X r.toNNReal ω i-Y r.toNNReal ω i|) 2 P ∧
    (∫ ω,(∫ r in Ioc (0 : ℝ) (T : ℝ),∑ i,|X r.toNNReal ω i-Y r.toNNReal ω i|)^2 ∂P) ≤
      d*T*(∫ r in Ioc (0 : ℝ) (T : ℝ),(∫ ω,∑ i,|X r.toNNReal ω i-Y r.toNNReal ω i| ∂P)) := by
  let U := fun t ω => ∑ i,|X t ω i-Y t ω i|
  let V := fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ),U r.toNNReal ω
  have htime := (unitCube_l1_expectation_continuous_and_time_integral
    ℱ d X Y hXa hYa hXc hYc hX hY).2 T
  have hn (ω : Ω) : 0 ≤ V ω := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hb : ∀ᵐ ω ∂P, ‖V ω‖ ≤ d*T := by
    filter_upwards [hX,hY] with ω hx hy
    have hu (t : ℝ≥0) : ‖U t ω‖ ≤ d := by
      rw [Real.norm_eq_abs,abs_of_nonneg (unitCube_l1_distance_bound d _ _ (hx t) (hy t)).1]
      exact (unitCube_l1_distance_bound d _ _ (hx t) (hy t)).2
    have h := norm_setIntegral_le_of_norm_le_const (μ:=volume) (s:=Ioc (0 : ℝ) (T : ℝ))
      measure_Ioc_lt_top (fun r _ => hu r.toNNReal)
    simpa only [Real.volume_real_Ioc_of_le T.coe_nonneg,sub_zero,mul_comm] using h
  have hV2 : MemLp V 2 P := MemLp.of_bound htime.1.aestronglyMeasurable (d*T) hb
  have hsq : ∀ᵐ ω ∂P, V ω^2 ≤ (d*T)*V ω := by
    filter_upwards [hb] with ω hω
    rw [Real.norm_eq_abs,abs_of_nonneg (hn ω)] at hω
    nlinarith only [mul_nonneg (hn ω) (sub_nonneg.mpr hω)]
  refine ⟨hV2,?_⟩
  have h := integral_mono_ae hV2.integrable_sq (htime.1.const_mul (d*T)) hsq
  rw [integral_const_mul,htime.2] at h
  exact h

lemma jacobi_regularized_prefix_drift_bound (d : ℕ) (a b θ δ : ℝ) (hδ : 0 < δ)
    (X Y : ℝ≥0 → Fin d → ℝ) (hXc : Continuous X) (hYc : Continuous Y)
    (T t : ℝ≥0) (ht : t ≤ T) (i : Fin d) :
    |∫ r in Ioc (0 : ℝ) (t : ℝ),jacobiDriftRegularization d a b θ δ (X r.toNNReal) i-
      jacobiDriftRegularization d a b θ δ (Y r.toNNReal) i| ≤
      (2*|θ| * (|a+b|+d*(6/δ^2+8/δ^4)))*
        (∫ r in Ioc (0 : ℝ) (T : ℝ),∑ j,|X r.toNNReal j-Y r.toNNReal j|) := by
  let L : ℝ := 2*|θ| * (|a+b|+d*(6/δ^2+8/δ^4))
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hrow := jacobiDriftRegularization_lipschitz d a b θ δ hδ i
  let U := fun r : ℝ => ∑ j,|X r.toNNReal j-Y r.toNNReal j|
  have hUc : Continuous U := continuous_finsetSum _ fun j _ =>
    ((((continuous_apply j).comp hXc).sub ((continuous_apply j).comp hYc)).abs).comp continuous_real_toNNReal
  have hUi (s : ℝ≥0) : IntegrableOn U (Ioc (0 : ℝ) (s : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le s.coe_nonneg).mp (hUc.intervalIntegrable 0 s)
  have hdc := (((hrow.continuous.comp hXc).sub (hrow.continuous.comp hYc)).abs).comp continuous_real_toNNReal
  have hdi : IntegrableOn
      (fun r : ℝ => |jacobiDriftRegularization d a b θ δ (X r.toNNReal) i-
        jacobiDriftRegularization d a b θ δ (Y r.toNNReal) i|) (Ioc (0 : ℝ) (t : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).mp (hdc.intervalIntegrable 0 t)
  have hmono : (∫ r in Ioc (0 : ℝ) (t : ℝ),U r) ≤ ∫ r in Ioc (0 : ℝ) (T : ℝ),U r := by
    apply setIntegral_mono_set (hUi T) (Eventually.of_forall fun r => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    exact Eventually.of_forall fun r hr => ⟨hr.1,hr.2.trans ht⟩
  calc
    _ ≤ ∫ r in Ioc (0 : ℝ) (t : ℝ),|jacobiDriftRegularization d a b θ δ (X r.toNNReal) i-
        jacobiDriftRegularization d a b θ δ (Y r.toNNReal) i| := abs_integral_le_integral_abs
    _ ≤ ∫ r in Ioc (0 : ℝ) (t : ℝ),L*U r := by
      apply integral_mono hdi ((hUi t).const_mul L)
      intro r
      have h := hrow.dist_le_mul (X r.toNNReal) (Y r.toNNReal)
      rw [Real.dist_eq,Real.coe_toNNReal _ hL] at h
      exact h.trans (mul_le_mul_of_nonneg_left (finite_pi_dist_le_l1 d _ _) hL)
    _ = L*(∫ r in Ioc (0 : ℝ) (t : ℝ),U r) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hmono hL

end LaguerreGeneral.Internal
