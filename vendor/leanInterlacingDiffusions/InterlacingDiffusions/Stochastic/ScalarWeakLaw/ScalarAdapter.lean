module

public import MatrixBougerol.GeneralSDELawTransport

/-! Scalar receiving adapter for the pinned cross-space Lipschitz law proof. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarWeakLaw

/-- Scalar specialization of the pinned cross-space globally Lipschitz
SDE law theorem, including the solution and driver in the joint path law. -/
theorem global_scalar_joint_identDistrib
    {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {B : ℝ≥0 → Ω → ℝ} {C : ℝ≥0 → Ω' → ℝ}
    (hB : IsBrownianReal B P) (hC : IsBrownianReal C Q)
    (ℱ : Filtration ℝ≥0 mΩ) (𝒢 : Filtration ℝ≥0 mΩ')
    (hBa : StronglyAdapted ℱ B) (hCa : StronglyAdapted 𝒢 C)
    (hindB : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hindC : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => C t ω - C s ω) inferInstance) (𝒢 s) Q)
    (b σ : ℝ → ℝ) (Lb Lσ Cb Cσ : ℝ≥0)
    (hbL : LipschitzWith Lb b) (hσL : LipschitzWith Lσ σ)
    (hb : ∀ z, ‖b z‖ ≤ (Cb : ℝ)*(1+‖z‖))
    (hσ : ∀ z, ‖σ z‖ ≤ (Cσ : ℝ)*(1+‖z‖)) (x₀ : ℝ)
    (X : ℝ≥0 → Ω → ℝ) (Y : ℝ≥0 → Ω' → ℝ)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted 𝒢 Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂Q, Continuous (fun t => Y t ω))
    (hXeq : ∀ T, X T =ᵐ[P] fun ω => x₀ +
      (∫ r in Ioc (0 : ℝ) (T : ℝ), b (X r.toNNReal ω)) +
      continuousLocalIto hB ℱ hBa hindB (fun t ω => σ (X t ω))
        (fun t => hσL.continuous.comp_stronglyMeasurable (hXa t))
        (hXc.mono fun _ hc => hσL.continuous.comp hc) T ω)
    (hYeq : ∀ T, Y T =ᵐ[Q] fun ω => x₀ +
      (∫ r in Ioc (0 : ℝ) (T : ℝ), b (Y r.toNNReal ω)) +
      continuousLocalIto hC 𝒢 hCa hindC (fun t ω => σ (Y t ω))
        (fun t => hσL.continuous.comp_stronglyMeasurable (hYa t))
        (hYc.mono fun _ hc => hσL.continuous.comp hc) T ω) :
    IdentDistrib (fun ω => ((fun t => X t ω), (fun t => B t ω)))
      (fun ω => ((fun t => Y t ω), (fun t => C t ω))) P Q := by
  let bV := fun z : Fin 1 → ℝ => fun _ : Fin 1 => b (z 0)
  let σV := fun z : Fin 1 → ℝ => fun _ _ : Fin 1 => σ (z 0)
  let XV := fun t ω => fun _ : Fin 1 => X t ω
  let YV := fun t ω => fun _ : Fin 1 => Y t ω
  have heval : LipschitzWith 1 (fun z : Fin 1 → ℝ => z 0) := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    simpa only [dist_eq_norm, Pi.sub_apply, NNReal.coe_one, one_mul] using norm_le_pi_norm (z-w) 0
  have hbVL : ∀ i, LipschitzWith Lb (fun z => bV z i) := fun _ => by
    simpa only [bV, Function.comp_def, mul_one] using hbL.comp heval
  have hσVL : ∀ i j, LipschitzWith Lσ (fun z => σV z i j) := fun _ _ => by
    simpa only [σV, Function.comp_def, mul_one] using hσL.comp heval
  have hXV : StronglyAdapted ℱ XV := fun t =>
    (continuous_pi fun _ : Fin 1 => (continuous_id : Continuous (fun r : ℝ => r))).comp_stronglyMeasurable (hXa t)
  have hYV : StronglyAdapted 𝒢 YV := fun t =>
    (continuous_pi fun _ : Fin 1 => (continuous_id : Continuous (fun r : ℝ => r))).comp_stronglyMeasurable (hYa t)
  have hXVc : ∀ᵐ ω ∂P, Continuous (fun t => XV t ω) :=
    hXc.mono fun _ hc => continuous_pi fun _ => hc
  have hYVc : ∀ᵐ ω ∂Q, Continuous (fun t => YV t ω) :=
    hYc.mono fun _ hc => continuous_pi fun _ => hc
  have hvb : ∀ z i, ‖bV z i‖ ≤ (Cb : ℝ)*(1+‖z‖) := fun z _ =>
    (hb (z 0)).trans (mul_le_mul_of_nonneg_left (by linarith [norm_le_pi_norm z 0]) Cb.coe_nonneg)
  have hvσ : ∀ z i j, ‖σV z i j‖ ≤ (Cσ : ℝ)*(1+‖z‖) := fun z _ _ =>
    (hσ (z 0)).trans (mul_le_mul_of_nonneg_left (by linarith [norm_le_pi_norm z 0]) Cσ.coe_nonneg)
  have h := MatrixBougerol.GeneralSDELawTransport.globally_lipschitz_solution_joint_identDistrib
    1 1 (fun _ => B) (fun _ => hB) ℱ (fun _ => hBa) (fun _ => hindB)
    iIndepFun.of_subsingleton
    (fun i j hij => False.elim (hij (Subsingleton.elim i j)))
    (fun i j hij => False.elim (hij (Subsingleton.elim i j)))
    (fun _ => C) (fun _ => hC) 𝒢 (fun _ => hCa) (fun _ => hindC)
    iIndepFun.of_subsingleton
    (fun i j hij => False.elim (hij (Subsingleton.elim i j)))
    (fun i j hij => False.elim (hij (Subsingleton.elim i j)))
    bV σV Lb Lσ Cb Cσ hbVL hσVL hvb hvσ (fun _ => x₀) XV YV hXV hYV hXVc hYVc
    (fun i T => by simpa only [Fin.sum_univ_one] using hXeq T)
    (fun i T => by simpa only [Fin.sum_univ_one] using hYeq T)
  let decode := fun z : (ℝ≥0 → Fin 1 → ℝ) × ((Fin 1 × ℝ≥0) → ℝ) =>
    ((fun t => z.1 t 0), (fun t => z.2 (0,t)))
  have hdecode : Measurable decode :=
    (Measurable.of_eval fun t => (measurable_pi_apply 0).comp ((measurable_pi_apply t).comp measurable_fst)).prodMk
      (Measurable.of_eval fun t => (measurable_pi_apply (0,t)).comp measurable_snd)
  exact h.comp hdecode

end InterlacingDiffusions.Stochastic.ScalarWeakLaw
