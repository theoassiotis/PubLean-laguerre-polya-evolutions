module

public import OrbitalBeta.Foundations.DirichletTraceKernel
public import OrbitalBeta.Foundations.DeletionEvaluation
public import OrbitalBeta.Foundations.CompactMomentUniqueness

/-! Support and integral identities for the one-step Dirichlet trace
composition. The all-rank law will use these checked analytic adapters. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace OrbitalBeta.Foundations
open Draft

theorem measurable_real_rpow_const (r : ℝ) : Measurable (fun x : ℝ => x^r) := by
  apply measurable_of_continuousOn_compl_singleton 0
  intro x hx
  exact (Real.continuousAt_rpow_const x r (Or.inl (by simpa using hx))).continuousWithinAt

theorem integrable_rpow_sub_of_ae_mem_Icc {μ : Measure ℝ} [IsFiniteMeasure μ]
    {l u z : ℝ} (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc l u) (hz : u < z) (r : ℝ) :
    Integrable (fun x => (z-x)^r) μ := by
  have hc : ContinuousOn (fun x : ℝ => (z-x)^r) (Set.Icc l u) :=
    (continuous_const.sub continuous_id).continuousOn.rpow_const
      (fun x hx => Or.inl (ne_of_gt (sub_pos.mpr (hx.2.trans_lt hz))))
  have hi := hc.integrableOn_compact (μ := μ) isCompact_Icc
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hμ] at hi

theorem dirichletTraceKernel_comp_ae_mem_Icc (t : PositiveTheta) (n : ℕ) (b : Row (n+2)) :
    ∀ᵐ x ∂(dirichletTraceKernel t n ∘ₖ OrbitalBeta.dixonAnderson (.finite t) n) b,
      x ∈ Set.Icc (b.val (Fin.last (n+1))) (b.val 0) := by
  apply Kernel.ae_comp_of_ae_ae measurableSet_Icc
  filter_upwards [((OrbitalBeta.dixonAnderson_spec (.finite t)).2 n b).1] with a ha
  filter_upwards [dirichletTrace_ae_mem_Icc t n a] with x hx
  exact ⟨(interlaces_entry_mem_Icc ha (Fin.last n)).1.trans hx.1,
    hx.2.trans (interlaces_entry_mem_Icc ha 0).2⟩

theorem integral_rpow_sub_dirichletTraceKernel_comp (t : PositiveTheta) (n : ℕ)
    (b : Row (n+2)) {z : ℝ} (hz : b.val 0 < z) (r : ℝ) :
    (∫ x, (z-x)^r
      ∂(dirichletTraceKernel t n ∘ₖ OrbitalBeta.dixonAnderson (.finite t) n) b) =
      ∫ a, ∫ w, (z-weightedTrace a.val w)^r ∂dirichletWeights (n+1) t
        ∂OrbitalBeta.dixonAnderson (.finite t) n b := by
  rw [Kernel.integral_comp
    (integrable_rpow_sub_of_ae_mem_Icc (dirichletTraceKernel_comp_ae_mem_Icc t n b) hz r)]
  apply integral_congr_ae
  exact ae_of_all _ fun a => by
    change (∫ y : ℝ, (z-y)^r ∂dirichletTraceKernel t n a) =
      ∫ w : Fin (n+1) → ℝ, (z-weightedTrace a.val w)^r ∂dirichletWeights (n+1) t
    rw [dirichletTraceKernel_apply]
    exact integral_map (measurable_weightedTrace a.val).aemeasurable
      ((measurable_real_rpow_const r).comp
        (show Measurable (fun y : ℝ => z-y) from measurable_const.sub measurable_id)).aestronglyMeasurable

theorem integral_rpow_rowPolynomial_eval_dixonAnderson (t : PositiveTheta) (n : ℕ)
    (b : Row (n+2)) (z r : ℝ) :
    (∫ a, ((rowPolynomial a).eval z)^r ∂OrbitalBeta.dixonAnderson (.finite t) n b) =
      ∫ w, ((deletionPolynomial b w).eval z)^r ∂dirichletWeights (n+2) t := by
  have h := congrArg (fun μ : Measure ℝ => ∫ x, x^r ∂μ)
    (dixonAnderson_map_rowPolynomial_eval (.finite t) n b z)
  rw [integral_map (measurable_rowPolynomial_eval (n+1) z).aemeasurable (by fun_prop),
    integral_map (measurable_deletionPolynomial_eval b z).aemeasurable (by fun_prop)] at h
  exact h

theorem integral_rpow_deletionPolynomial_eval (t : PositiveTheta) (n : ℕ)
    (b : Row (n+2)) {z : ℝ} (hz : b.val 0 < z) (r : ℝ) :
    (∫ w, ((deletionPolynomial b w).eval z)^r ∂dirichletWeights (n+2) t) =
      (∏ i, (z-b.val i))^r *
        ∫ w, (∑ i, w i / (z-b.val i))^r ∂dirichletWeights (n+2) t := by
  have hc (i : Fin (n+2)) : 0 < z-b.val i :=
    sub_pos.mpr ((b.property (Fin.zero_le i)).trans_lt hz)
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [dirichletWeights_ae_pos (by omega : 0 < n+2) t] with w hw
  rw [deletionPolynomial_eval_eq_prod_mul_weighted_inv b w z (fun i => ne_of_gt (by linarith [hc i]))]
  exact Real.mul_rpow (Finset.prod_nonneg (fun i _ => (hc i).le))
    (Finset.sum_nonneg (fun i _ => div_nonneg (hw i).le (hc i).le))

end OrbitalBeta.Foundations
