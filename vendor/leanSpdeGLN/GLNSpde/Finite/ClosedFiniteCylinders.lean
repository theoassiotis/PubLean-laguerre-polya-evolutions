module

public import GLNSpde.Finite.ClosedKernelSemigroup

/-! Exact restricted chronological endpoint laws toward deterministic
future-path identification. No full future-path theorem is asserted. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal Topology
namespace GLNSpde
open Draft
variable {n : ℕ}

/-- The actual restricted two-time law is the composition-product of its
restricted earlier marginal and the actual transition kernel. The earlier
event may observe the entire natural past. -/
theorem closedLogStatePathLaw_restricted_pair (θ : ℝ) (a : ClosedLogRow n) (s u : Time)
    {A : Set (Path (ClosedLogRow n))} (hA : MeasurableSet[pathFiltration s] A) :
    ((closedLogStatePathLaw θ a : Measure (Path (ClosedLogRow n))).restrict A).map
        (fun p => (p s, p (s+u))) =
      (((closedLogStatePathLaw θ a : Measure (Path (ClosedLogRow n))).restrict A).map (fun p => p s)) ⊗ₘ
        closedLogTransitionKernel θ u := by
  let P : Measure (Path (ClosedLogRow n)) := closedLogStatePathLaw θ a
  have hX : Measurable (fun p : Path (ClosedLogRow n) => p s) := ContinuousMap.measurable_eval s
  have hY : Measurable (fun p : Path (ClosedLogRow n) => p (s+u)) := ContinuousMap.measurable_eval (s+u)
  apply Measure.ext_prod
  intro B C hB hC
  let A' := (fun p : Path (ClosedLogRow n) => p s) ⁻¹' B ∩ A
  have hA' : MeasurableSet[pathFiltration s] A' :=
    ((pathFiltration_measurable_eval s s le_rfl) hB).inter hA
  have h := congrArg (fun μ : Measure (ClosedLogRow n) => μ C)
    (closedLogStatePathLaw_terminal_event θ a s u hA')
  rw [Measure.map_apply hY hC, Measure.restrict_apply (hY hC),
    Measure.bind_apply hC (Kernel.aemeasurable _)] at h
  rw [Measure.map_apply (hX.prodMk hY) (hB.prod hC),
    Measure.restrict_apply ((hX.prodMk hY) (hB.prod hC)), Measure.compProd_apply_prod hB hC,
    setLIntegral_map hB ((closedLogTransitionKernel θ u).measurable_coe hC) hX,
    Measure.restrict_restrict (hX hB)]
  have he : (fun p : Path (ClosedLogRow n) => (p s, p (s+u))) ⁻¹' (B ×ˢ C) ∩ A =
      (fun p : Path (ClosedLogRow n) => p (s+u)) ⁻¹' C ∩ A' := by
    ext p
    simp only [A', mem_inter_iff, mem_preimage, mem_prod]
    tauto
  rw [he]
  exact h

/-- A two-time observable can be evaluated by first sampling the earlier
restricted marginal and then the next analytic transition. -/
theorem closedLogStatePathLaw_restricted_pair_lintegral (θ : ℝ) (a : ClosedLogRow n) (s u : Time)
    {A : Set (Path (ClosedLogRow n))} (hA : MeasurableSet[pathFiltration s] A)
    {f : ClosedLogRow n × ClosedLogRow n → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p in A, f (p s, p (s+u)) ∂(closedLogStatePathLaw θ a : Measure (Path (ClosedLogRow n)))) =
      ∫⁻ z, (∫⁻ y, f (z,y) ∂closedLogTransitionKernel θ u z)
        ∂(((closedLogStatePathLaw θ a : Measure (Path (ClosedLogRow n))).restrict A).map (fun p => p s)) := by
  have hX : Measurable (fun p : Path (ClosedLogRow n) => (p s, p (s+u))) :=
    (ContinuousMap.measurable_eval s).prodMk (ContinuousMap.measurable_eval (s+u))
  rw [← lintegral_map hf hX, closedLogStatePathLaw_restricted_pair θ a s u hA,
    Measure.lintegral_compProd hf]

/-- Exact two-step chronological-cylinder recursion after an arbitrary
natural-past event. This is the finite-dimensional induction step toward
a deterministic future-path law. -/
theorem closedLogStatePathLaw_two_future_lintegral (θ : ℝ) (a : ClosedLogRow n) (s u v : Time)
    {A : Set (Path (ClosedLogRow n))} (hA : MeasurableSet[pathFiltration s] A)
    {f : ClosedLogRow n × ClosedLogRow n → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p in A, f (p (s+u), p ((s+u)+v)) ∂(closedLogStatePathLaw θ a : Measure (Path (ClosedLogRow n)))) =
      ∫⁻ z, (∫⁻ y, (∫⁻ w, f (y,w) ∂closedLogTransitionKernel θ v y) ∂closedLogTransitionKernel θ u z)
        ∂(((closedLogStatePathLaw θ a : Measure (Path (ClosedLogRow n))).restrict A).map (fun p => p s)) := by
  have hAT : MeasurableSet[pathFiltration (s+u)] A :=
    pathFiltration.mono (le_add_of_nonneg_right (show 0 ≤ u from bot_le)) _ hA
  have h := closedLogStatePathLaw_restricted_pair_lintegral θ a (s+u) v hAT hf
  have hG : Measurable (fun y => ∫⁻ w, f (y,w) ∂closedLogTransitionKernel θ v y) :=
    hf.lintegral_kernel_prod_right'
  rw [closedLogStatePathLaw_terminal_event θ a s u hA, Measure.comp_eq_comp_const_apply,
    Kernel.lintegral_comp _ _ _ hG] at h
  rw [lintegral_map (hG.lintegral_kernel (κ := closedLogTransitionKernel θ u)) (ContinuousMap.measurable_eval s)]
  exact h

end GLNSpde
