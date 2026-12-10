module

public import InterlacingDiffusions.Stochastic.ReflectedApproximationCauchy
public import InterlacingDiffusions.Stochastic.ReflectedYWApproximationFamily
public import InterlacingDiffusions.Analysis.DiffusionCoefficientContinuityApproximation
import Mathlib.Tactic

/-! Actual approximation families yield actual uniform prefix L2 Cauchy
dominators. All coefficient-energy and state-comparison inputs are discharged
from the constructed family and continuity on its compact state interval. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

theorem ReflectedYWApproximationFamily.uniform_l2_cauchy
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P}
    {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {σ b : ℝ → ℝ} {R T : ℝ≥0} {ξ : Ω → ℝ} {l u : Ω → C(ℝ≥0, ℝ)}
    (F : ReflectedYWApproximationFamily P B hB ℱ hBa hind σ b R T ξ l u)
    (hσ : ContinuousOn σ (Icc (-(R : ℝ)) (R : ℝ)))
    (Lb Cb : ℝ≥0) (hbL : LipschitzWith Lb b) (hb : ∀ z, ‖b z‖ ≤ (Cb : ℝ)) :
    ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
      ∃ U : Ω → ℝ, MemLp U 2 P ∧
        (∀ᵐ ω ∂P, ∀ t ≤ T,
          ‖additiveReflectedPath (F.data i) t ω - additiveReflectedPath (F.data j) t ω‖ ≤ U ω) ∧
        (∫ ω, U ω^2 ∂P) ≤ δ := by
  let X := fun n => additiveReflectedPath (F.data n)
  have hXdomain (n : ℕ) (ω : Ω) (t : ℝ≥0) : X n t ω ∈ Icc (-(R : ℝ)) (R : ℝ) :=
    abs_le.mp (F.path_bound n ω t)
  have hXc (n : ℕ) (ω : Ω) : Continuous (fun t => X n t ω) :=
    (Reflection.globalMap (F.data n ω)).continuous
  have hX2 (n : ℕ) (t : ℝ≥0) : MemLp (X n t) 2 P := by
    apply (memLp_const (R : ℝ)).of_le
      (((F.path_adapted n t).mono (ℱ.le t)).aestronglyMeasurable)
    exact Eventually.of_forall fun ω => by
      simpa only [Real.norm_of_nonneg R.coe_nonneg] using F.path_bound n ω t
  have hab : -(R : ℝ) ≤ (R : ℝ) := by linarith [R.coe_nonneg]
  obtain ⟨Cσ, hCσ, _⟩ := Analysis.exists_bounded_lipschitz_approximation_Icc_of_continuousOn
    σ (-(R : ℝ)) (R : ℝ) hab hσ
  let σe := Analysis.retractCoefficient σ (-(R : ℝ)) (R : ℝ) hab
  have hσec : UniformContinuous σe := Analysis.retractCoefficient_uniformContinuous hab hσ
  have hσeb (x : ℝ) : ‖σe x‖ ≤ (Cσ : ℝ) := Analysis.retractCoefficient_bounded hab Cσ hCσ x
  have hσeD (x : ℝ) (hx : x ∈ Icc (-(R : ℝ)) (R : ℝ)) : σe x = σ x :=
    Analysis.retractCoefficient_eq hab hx
  let Q := fun m n t ω =>
    (F.coefficient m (X m t ω) - F.coefficient n (X n t ω))^2
  have hQm (m n : ℕ) (t : ℝ≥0) : AEStronglyMeasurable (Q m n t) P :=
    (((((F.coefficient_lipschitz m).continuous.comp_stronglyMeasurable
      (F.path_adapted m t)).mono (ℱ.le t)).aestronglyMeasurable).sub
      ((((F.coefficient_lipschitz n).continuous.comp_stronglyMeasurable
        (F.path_adapted n t)).mono (ℱ.le t)).aestronglyMeasurable)).pow 2
  have hQc (m n : ℕ) : ∀ᵐ ω ∂P, Continuous (fun t => Q m n t ω) :=
    Eventually.of_forall fun ω =>
      ((((F.coefficient_lipschitz m).continuous.comp (hXc m ω)).sub
        ((F.coefficient_lipschitz n).continuous.comp (hXc n ω))).pow 2)
  have hQb (m n : ℕ) : ∀ᵐ ω ∂P, ∀ t, ‖Q m n t ω‖ ≤ (((2 * F.noiseCap)^2 : ℝ≥0) : ℝ) := by
    exact Eventually.of_forall fun ω t => by
      have hn : ‖F.coefficient m (X m t ω) - F.coefficient n (X n t ω)‖ ≤
          2 * (F.noiseCap : ℝ) := (norm_sub_le _ _).trans (by
            linarith [F.coefficient_bound m (X m t ω), F.coefficient_bound n (X n t ω)])
      simpa only [Q, norm_pow, NNReal.coe_pow, NNReal.coe_mul, NNReal.coe_ofNat] using
        pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hQtimec (m n : ℕ) : Continuous (fun t => ∫ ω, Q m n t ω ∂P) :=
    bounded_process_expectation_continuous (Q m n) (hQm m n) (hQc m n)
      ((2 * F.noiseCap)^2) (hQb m n)
  let ν := volume.restrict (Ioc (0 : ℝ) (T : ℝ))
  have henergy := Analysis.integral_time_approximate_coefficient_sub_sq_cauchy
    P ν hσec.uniformContinuousOn Cσ.coe_nonneg (fun x _ => hσeb x)
    F.coefficient F.error F.error_tendsto
    (fun n x hx => by rw [hσeD x hx]; exact F.coefficient_error n x hx)
    (fun n r ω => X n r.toNNReal ω) (Ioc (0 : ℝ) (T : ℝ))
    (ae_restrict_mem measurableSet_Ioc)
    (fun n r _ => Eventually.of_forall fun ω => hXdomain n ω r.toNNReal)
    (fun m n r _ =>
      ((((hσec.continuous.comp_stronglyMeasurable (F.path_adapted m r.toNNReal)).mono
        (ℱ.le r.toNNReal)).aestronglyMeasurable).sub
      (((hσec.continuous.comp_stronglyMeasurable (F.path_adapted n r.toNNReal)).mono
        (ℱ.le r.toNNReal)).aestronglyMeasurable)))
    (fun m n r _ =>
      (((((F.coefficient_lipschitz m).continuous.comp_stronglyMeasurable
        (F.path_adapted m r.toNNReal)).mono (ℱ.le r.toNNReal)).aestronglyMeasurable).sub
      ((((F.coefficient_lipschitz n).continuous.comp_stronglyMeasurable
        (F.path_adapted n r.toNNReal)).mono (ℱ.le r.toNNReal)).aestronglyMeasurable)))
    (fun m n r _ => (((hX2 m r.toNNReal).sub (hX2 n r.toNNReal)).integrable (by norm_num)).norm)
    (fun m n => ((hQtimec m n).comp continuous_real_toNNReal).aestronglyMeasurable)
    (fun δ hδ => by
      obtain ⟨N, hN⟩ := F.uniform_l1_cauchy δ hδ
      exact ⟨N, fun m hm n hn r hr => hN m hm n hn r.toNNReal
        (Real.toNNReal_le_iff_le_coe.mpr hr.2)⟩)
  have hinput (i : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ T, (F.data i ω).input t = ξ ω +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b (X i r.toNNReal ω)) + F.integral i t ω := by
    filter_upwards [F.equation i] with ω he t ht
    have hd := (Reflection.globalSolution (F.data i ω)).decomposition t
    have h := he t ht
    change (Reflection.globalSolution (F.data i ω)).path t = _ at h
    change (Reflection.globalSolution (F.data i ω)).path t =
      (F.data i ω).input t + additiveReflectedLower (F.data i) ω t -
        additiveReflectedUpper (F.data i) ω t at hd
    linarith only [hd, h]
  intro δ hδ
  obtain ⟨N, hN⟩ := reflected_approximation_uniform_l2_cauchy hB.toIsPreBrownianReal
    ℱ hBa hind b Lb Cb R hbL hb F.data F.path_adapted hX2 T
    (fun i => Eventually.of_forall fun ω t _ => F.path_bound i ω t)
    F.uniform_l1_cauchy ξ F.integral (fun n t ω => F.coefficient n (X n t ω))
    (fun i j ω => ⟨(F.walls i ω).1.trans (F.walls j ω).1.symm,
      (F.walls i ω).2.trans (F.walls j ω).2.symm⟩)
    hinput (fun i => F.terminal i T le_rfl)
    F.integral_martingale F.integral_continuous F.integral_memLp henergy.2 δ hδ
  refine ⟨N, fun i hi j hj => ?_⟩
  obtain ⟨U, hU2, hUp, hUe⟩ := hN i hi j hj
  exact ⟨U, hU2, hUp.mono fun _ h => h.2, hUe.le⟩

end InterlacingDiffusions.Stochastic
