module

public import GLNSpde.Boundary.PositiveGLFiniteOrbitalTrace
public import GLNSpde.Finite.ClosedGLGenerator
import GLNSpde.Stochastic.PathRestart
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Integral.Prod

/-! Finite-rank projections transport the generator tests in the path
convergence proof of Proposition 2.4. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ZeroAtInfty BoundedContinuousFunction

namespace GLNSpde
open Draft OrbitalBeta.Foundations

/-- Lift a test on a fixed row to a higher finite row using the iterated
closed Haar link. -/
def glFiniteLinkedTest (k m : ℕ) (f : WPlus (k+1) →ᵇ ℝ) : WPlus (k+m+1) →ᵇ ℝ :=
  fellerTestFunction (glPositiveDownRowKernel k m) (continuous_glPositiveDownRowKernel k m) f

/-- The corresponding test of the enhanced boundary state. -/
def glBoundaryLinkedTest (k : ℕ) (f : WPlus (k+1) →ᵇ ℝ) : UpsilonPlus →ᵇ ℝ :=
  fellerTestFunction (glPositiveOrbitalBoundaryLink k) (continuous_glPositiveOrbitalBoundaryLink k) f

theorem glFiniteLinkedTest_transition (θ : ℝ) (k m : ℕ) (t : Time)
    (f : WPlus (k+1) →ᵇ ℝ) (x : WPlus (k+m+1)) :
    closedGLTransitionAction θ t (glFiniteLinkedTest k m f) x =
      ∫ y, closedGLTransitionAction θ t f y ∂glPositiveDownRowKernel k m x := by
  rw [← closedGLTransitionKernel_integral]
  change (∫ z, (∫ y, f y ∂glPositiveDownRowKernel k m z) ∂closedGLTransitionKernel θ t x) = _
  rw [← Kernel.integral_comp (f.integrable _), glPositiveDownRowKernel_intertwines,
    Kernel.integral_comp (f.integrable _)]
  simp_rw [closedGLTransitionKernel_integral]

theorem glFiniteLinkedTest_uniform_mass (k : ℕ) (f : WPlus (k+1) →ᵇ ℝ) (R : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ x : WPlus (k+m+1), (glFiniteEnhancedRow x).val.2 ≤ R →
      ‖glFiniteLinkedTest k m f x - glBoundaryLinkedTest k f (glFiniteEnhancedRow x)‖ < ε := by
  simpa only [glFiniteLinkedTest, glBoundaryLinkedTest, fellerTestFunction_apply,
    glPositiveFiniteOrbitalLaw, Measure.coe_toProbabilityMeasure, Real.norm_eq_abs] using
    glPositiveFiniteOrbitalLaw_uniform_mass k f R ε hε

/-- All-start uniform approximation for both the compact symmetric finite
test and its C₀ generator when they are transported to the boundary. -/
theorem glFiniteLinkedTest_uniform_C0 (k : ℕ) (f : C₀(WPlus (k+1), ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ x : WPlus (k+m+1),
      ‖glFiniteLinkedTest k m f.toBCF x -
        glBoundaryLinkedTest k f.toBCF (glFiniteEnhancedRow x)‖ < ε := by
  filter_upwards [glPositiveFiniteOrbitalLaw_uniform_C0 k f hε] with m hm
  intro x
  simp only [glFiniteLinkedTest, glBoundaryLinkedTest, fellerTestFunction_apply, Real.norm_eq_abs]
  change |(∫ y, f y ∂glPositiveDownRowKernel k m x) -
    (∫ y, f y ∂glPositiveOrbitalBoundaryLink k (glFiniteEnhancedRow x))| < ε
  exact hm x

/-- The finite right-generator error on each transported symmetric test
is bounded uniformly over all larger ranks by the error on the original row. -/
theorem glFiniteLinkedTest_generator_uniform (θ : ℝ) (k : ℕ) (f : (Fin (k+1) → ℝ) → ℝ)
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (hs : ∀ y (e : Equiv.Perm (Fin (k+1))), f (fun i => y (e i)) = f y) :
    ∃ G : C₀(WPlus (k+1), ℝ), (∀ y, G y = glSymmetricGenerator θ f y.val) ∧
      ∀ ε > (0 : ℝ), ∀ᶠ t : Time in 𝓝[>] 0,
        ∀ (m : ℕ) (x : WPlus (k+m+1)),
          ‖(t : ℝ)⁻¹ *
            (closedGLTransitionAction θ t (glFiniteLinkedTest k m (glRestrictionC0 f hf.continuous hc).toBCF) x -
              glFiniteLinkedTest k m (glRestrictionC0 f hf.continuous hc).toBCF x) -
            glFiniteLinkedTest k m G.toBCF x‖ < ε := by
  let F₀ := glRestrictionC0 f hf.continuous hc
  obtain ⟨F, G, hF, hG, hlim⟩ := closedGLTransitionAction_symm_generator θ f hf hc hs
  refine ⟨G, hG, fun ε hε => ?_⟩
  have h := Metric.tendsto_nhds.mp hlim (ε / 2) (half_pos hε)
  filter_upwards [h] with t ht
  intro m x
  rw [glFiniteLinkedTest_transition]
  simp_rw [← hF t]
  let μ := glPositiveDownRowKernel k m x
  let D : C₀(WPlus (k+1), ℝ) := (t : ℝ)⁻¹ • (F t - F₀) - G
  have hD (y : WPlus (k+1)) : ‖D y‖ ≤ ε / 2 := by
    rw [dist_eq_norm] at ht
    exact (D.toBCF.norm_coe_le_norm y).trans ht.le
  have hbound : ‖∫ y, D y ∂μ‖ ≤ ε / 2 :=
    (norm_integral_le_of_norm_le_const (ae_of_all μ hD)).trans_eq (by simp [μ])
  have heq : (∫ y, D y ∂μ) =
      (t : ℝ)⁻¹ * ((∫ y, F t y ∂μ) - ∫ y, F₀ y ∂μ) - ∫ y, G y ∂μ := by
    have hFG : Integrable (fun y => (t : ℝ)⁻¹ * (F t y - F₀ y)) μ := by
      exact (((F t).toBCF.integrable μ).sub (F₀.toBCF.integrable μ)).const_mul _
    change (∫ y, (t : ℝ)⁻¹ * (F t y - F₀ y) - G y ∂μ) = _
    have hG' : Integrable (fun y => G y) μ := G.toBCF.integrable μ
    have hF' : Integrable (fun y => F t y) μ := (F t).toBCF.integrable μ
    have hF₀' : Integrable (fun y => F₀ y) μ := F₀.toBCF.integrable μ
    rw [integral_sub hFG hG', integral_const_mul, integral_sub hF' hF₀']
  rw [heq] at hbound
  exact hbound.trans_lt (half_lt_self hε)

/-- Dynkin's identity on a transported symmetric compactly supported test.
The generator on the larger row is the transported generator on the lower row. -/
theorem glFiniteLinkedTest_dynkin (θ : ℝ) (k : ℕ) (f : (Fin (k+1) → ℝ) → ℝ)
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (hs : ∀ y (e : Equiv.Perm (Fin (k+1))), f (fun i => y (e i)) = f y) :
    ∃ G : C₀(WPlus (k+1), ℝ), (∀ y, G y = glSymmetricGenerator θ f y.val) ∧
      ∀ (m : ℕ) (x : WPlus (k+m+1)) (T : Time),
        closedGLTransitionAction θ T (glFiniteLinkedTest k m (glRestrictionC0 f hf.continuous hc).toBCF) x =
          glFiniteLinkedTest k m (glRestrictionC0 f hf.continuous hc).toBCF x +
            timeIntegral (fun r => closedGLTransitionAction θ r (glFiniteLinkedTest k m G.toBCF) x) T := by
  let F := (glRestrictionC0 f hf.continuous hc).toBCF
  obtain ⟨G, hG, _⟩ := glFiniteLinkedTest_generator_uniform θ k f hf hc hs
  refine ⟨G, hG, fun m x T => ?_⟩
  rw [glFiniteLinkedTest_transition]
  simp_rw [glFiniteLinkedTest_transition θ k m _ G.toBCF]
  let μ := glPositiveDownRowKernel k m x
  let A (r : ℝ) (y : WPlus (k+1)) := closedGLTransitionAction θ r.toNNReal G.toBCF y
  have hA : Continuous (Function.uncurry A) :=
    (closedGLTransitionAction_joint θ G.toBCF).comp
      ((continuous_real_toNNReal.comp continuous_fst).prodMk continuous_snd)
  let ν : Measure ℝ := volume.restrict (uIoc (0 : ℝ) (T : ℝ))
  let : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  have hi : Integrable (Function.uncurry A) (ν.prod μ) :=
    (integrable_const ‖G.toBCF‖).mono' hA.measurable.aestronglyMeasurable
      (ae_of_all _ fun q => closedGLTransitionAction_bound θ _ _ _)
  have hDyn (y : WPlus (k+1)) : closedGLTransitionAction θ T F y =
      F y + timeIntegral (fun r => closedGLTransitionAction θ r G.toBCF y) T := by
    have hd := closedGLFiniteLaw_dynkin θ y f hf hc hs T
    simp_rw [← hG] at hd
    exact hd
  change (∫ y, closedGLTransitionAction θ T F y ∂μ) =
    (∫ y, F y ∂μ) + ∫ r in (0 : ℝ)..(T : ℝ), (∫ y, A r y ∂μ)
  simp_rw [hDyn]
  change (∫ y, F y + (∫ r in (0 : ℝ)..(T : ℝ), A r y) ∂μ) =
    (∫ y, F y ∂μ) + ∫ r in (0 : ℝ)..(T : ℝ), (∫ y, A r y ∂μ)
  have htime : Integrable (fun y => ∫ r in (0 : ℝ)..(T : ℝ), A r y) μ := by
    simpa only [intervalIntegral.integral_of_le T.coe_nonneg, ν, uIoc_of_le T.coe_nonneg,
      Function.uncurry] using hi.integral_prod_right
  rw [integral_add (F.integrable μ) htime, intervalIntegral_integral_swap hi]

private def closedGLPathKernel (θ : ℝ) (n : ℕ) : Kernel (WPlus n) (Path (WPlus n)) where
  toFun x := closedGLFiniteLaw θ x
  measurable' := measurable_measure_of_continuous_probability _ (continuous_closedGLFiniteLaw θ n)

private instance closedGLPathKernel_markov (θ : ℝ) (n : ℕ) : IsMarkovKernel (closedGLPathKernel θ n) :=
  ⟨fun x => by change IsProbabilityMeasure (closedGLFiniteLaw θ x : Measure (Path (WPlus n))); infer_instance⟩

private theorem closedGLFiniteLaw_restart (θ : ℝ) {n : ℕ} (x : WPlus n) (s : Time)
    {B : Set (Path (WPlus n))} (hB : MeasurableSet[pathFiltration s] B) :
    ((closedGLFiniteLaw θ x : Measure (Path (WPlus n))).restrict B).map (pathShift s) =
      closedGLPathKernel θ n ∘ₘ
        ((closedGLFiniteLaw θ x : Measure (Path (WPlus n))).restrict B).map (fun p => p s) := by
  refine pathMeasure_restart (closedGLPathKernel θ n) (closedGLTransitionKernel θ) ?_ ?_ x s hB
  · intro y
    change closedGLTransitionKernel θ 0 y = Measure.dirac y
    rw [closedGLTransitionKernel_zero, Kernel.id_apply]
  · intro y t u A hA
    rw [Measure.bind_map (ContinuousMap.measurable_eval t).aemeasurable (Kernel.aemeasurable _)]
    exact closedGLFiniteLaw_terminal_event θ y t u hA

private theorem timeIntegral_pathShift {n : ℕ} (G : WPlus n →ᵇ ℝ) (p : Path (WPlus n)) (s u : Time) :
    timeIntegral (fun r => G (pathShift s p r)) u =
      timeIntegral (fun r => G (p r)) (s + u) - timeIntegral (fun r => G (p r)) s := by
  let g (r : ℝ) := G (p r.toNNReal)
  have hg : Continuous g := G.continuous.comp (p.continuous.comp continuous_real_toNNReal)
  have he : (∫ r in (0 : ℝ)..(u : ℝ), G (p (s + r.toNNReal))) =
      ∫ r in (0 : ℝ)..(u : ℝ), g ((s : ℝ) + r) := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le u.coe_nonneg] at hr
    simp only [g, Real.toNNReal_add s.coe_nonneg hr.1, Real.toNNReal_coe]
  simp only [timeIntegral, pathShift_apply, NNReal.coe_add]
  change (∫ r in (0 : ℝ)..(u : ℝ), G (p (s + r.toNNReal))) =
    (∫ r in (0 : ℝ)..((s : ℝ) + (u : ℝ)), g r) - ∫ r in (0 : ℝ)..(s : ℝ), g r
  rw [he, intervalIntegral.integral_comp_add_left g, add_zero]
  linarith only [intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := volume) 0 (s : ℝ))
    (hg.intervalIntegrable (μ := volume) (s : ℝ) ((s : ℝ) + (u : ℝ)))]

set_option maxHeartbeats 800000 in
private theorem closedGLFiniteLaw_martingale_of_dynkin (θ : ℝ) {n : ℕ} (x : WPlus n)
    (F G : WPlus n →ᵇ ℝ)
    (hDyn : ∀ y u, closedGLTransitionAction θ u F y =
      F y + timeIntegral (fun r => closedGLTransitionAction θ r G y) u) :
    Martingale (fun t p => stateDynkinResidual F.toContinuousMap G.toContinuousMap p t)
      pathFiltration (closedGLFiniteLaw θ x : Measure (Path (WPlus n))) := by
  let R (t : Time) (p : Path (WPlus n)) := stateDynkinResidual F.toContinuousMap G.toContinuousMap p t
  have hMeas (t : Time) : Measurable[pathFiltration t] (R t) :=
    ((F.continuous.measurable.comp (pathFiltration_measurable_eval t t le_rfl)).sub
      (F.continuous.measurable.comp (pathFiltration_measurable_eval 0 t (by positivity)))).sub
      (pathFiltration_measurable_timeIntegral G.continuous t)
  have hBnd (t : Time) (p : Path (WPlus n)) : ‖R t p‖ ≤ 2 * ‖F‖ + ‖G‖ * (t : ℝ) := by
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun r : ℝ => G (p r.toNNReal)) (a := 0) (b := (t : ℝ)) (C := ‖G‖)
      (fun r _ => G.norm_coe_le_norm (p r.toNNReal))
    rw [sub_zero, abs_of_nonneg t.coe_nonneg] at hI
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans ((add_le_add (F.norm_coe_le_norm (p t))
        (F.norm_coe_le_norm (p 0))).trans_eq (by ring))) hI)
  have hInt (t : Time) (y : WPlus n) : Integrable (R t) (closedGLFiniteLaw θ y : Measure (Path (WPlus n))) :=
    (integrable_const _).mono' ((hMeas t).mono (pathFiltration.le t) le_rfl).aestronglyMeasurable
      (ae_of_all _ (hBnd t))
  have hZero (u : Time) (y : WPlus n) : (∫ p, R u p ∂(closedGLFiniteLaw θ y : Measure (Path (WPlus n)))) = 0 := by
    let μ := (closedGLFiniteLaw θ y : Measure (Path (WPlus n)))
    let ν : Measure ℝ := volume.restrict (uIoc (0 : ℝ) (u : ℝ))
    let : IsFiniteMeasure ν := ⟨by simp [ν]⟩
    let g (r : ℝ) (p : Path (WPlus n)) := G (p r.toNNReal)
    have hc : Continuous (Function.uncurry g) := G.continuous.comp
      (continuous_eval.comp (continuous_snd.prodMk (continuous_real_toNNReal.comp continuous_fst)))
    have hi : Integrable (Function.uncurry g) (ν.prod μ) :=
      (integrable_const ‖G‖).mono' hc.measurable.aestronglyMeasurable
        (ae_of_all _ fun q => G.norm_coe_le_norm (q.2 q.1.toNNReal))
    have htime : Integrable (fun p => ∫ r in (0 : ℝ)..(u : ℝ), g r p) μ := by
      simpa only [intervalIntegral.integral_of_le u.coe_nonneg, ν, uIoc_of_le u.coe_nonneg,
        Function.uncurry] using hi.integral_prod_right
    have hf (t : Time) : Integrable (fun p : Path (WPlus n) => F (p t)) μ :=
      (F.compContinuous ⟨_, continuous_eval_const t⟩).integrable μ
    have hinit : (∫ p : Path (WPlus n), F (p 0) ∂μ) = F y := by
      have hs := closedGLFiniteLaw_start θ y
      rw [integral_congr_ae (hs.mono fun p hp => congrArg F hp)]
      simp
    change (∫ p, F (p u) - F (p 0) - (∫ r in (0 : ℝ)..(u : ℝ), g r p) ∂μ) = 0
    have hdiff : Integrable (fun p : Path (WPlus n) => F (p u) - F (p 0)) μ :=
      (hf u).sub (hf 0)
    rw [integral_sub hdiff htime, integral_sub (hf u) (hf 0), hinit,
      ← intervalIntegral_integral_swap hi]
    change closedGLTransitionAction θ u F y - F y -
      timeIntegral (fun r => closedGLTransitionAction θ r G y) u = 0
    rw [hDyn y u]
    ring
  let P := (closedGLFiniteLaw θ x : Measure (Path (WPlus n)))
  refine ⟨fun t => (hMeas t).stronglyMeasurable, fun s t hst =>
    (ae_eq_condExp_of_forall_setIntegral_eq (pathFiltration.le s) (hInt t x)
      (fun _ _ _ => (hInt s x).integrableOn) ?_ (hMeas s).stronglyMeasurable.aestronglyMeasurable).symm⟩
  intro A hA _
  let u := t - s
  have hu : s + u = t := add_tsub_cancel_of_le hst
  have hshift (p : Path (WPlus n)) : R u (pathShift s p) = R t p - R s p := by
    change F (p (s + u)) - F (p (s + 0)) - timeIntegral (fun r => G (pathShift s p r)) u = _
    rw [timeIntegral_pathShift, hu, add_zero]
    change F (p t) - F (p s) - (timeIntegral (fun r => G (p r)) t -
      timeIntegral (fun r => G (p r)) s) =
      (F (p t) - F (p 0) - timeIntegral (fun r => G (p r)) t) -
      (F (p s) - F (p 0) - timeIntegral (fun r => G (p r)) s)
    ring
  have hm := ((hMeas u).mono (pathFiltration.le u) le_rfl)
  have h := closedGLFiniteLaw_restart θ x s hA
  have hz : (∫ p in A, R u (pathShift s p) ∂P) = 0 := by
    rw [← integral_map (measurable_pathShift s).aemeasurable hm.aestronglyMeasurable, h]
    have hi : Integrable (R u) (closedGLPathKernel θ n ∘ₘ (P.restrict A).map (fun p => p s)) :=
      (integrable_const _).mono' hm.aestronglyMeasurable (ae_of_all _ (hBnd u))
    rw [Measure.comp_eq_comp_const_apply] at hi ⊢
    rw [Kernel.integral_comp hi, Kernel.const_apply]
    change (∫ y, (∫ p, R u p ∂(closedGLFiniteLaw θ y : Measure (Path (WPlus n))))
      ∂(P.restrict A).map (fun p => p s)) = 0
    simp_rw [hZero, integral_zero]
  simp_rw [hshift] at hz
  rw [integral_sub (hInt t x).integrableOn (hInt s x).integrableOn] at hz
  exact (sub_eq_zero.mp hz).symm

/-- The linked finite test and its linked generator form a true martingale
in the natural filtration of every larger-rank closed GL law. -/
theorem glFiniteLinkedTest_martingale (θ : ℝ) (k : ℕ) (f : (Fin (k+1) → ℝ) → ℝ)
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (hs : ∀ y (e : Equiv.Perm (Fin (k+1))), f (fun i => y (e i)) = f y) :
    ∃ G : C₀(WPlus (k+1), ℝ), (∀ y, G y = glSymmetricGenerator θ f y.val) ∧
      ∀ (m : ℕ) (x : WPlus (k+m+1)),
        Martingale (fun t p => stateDynkinResidual
          (glFiniteLinkedTest k m (glRestrictionC0 f hf.continuous hc).toBCF).toContinuousMap
          (glFiniteLinkedTest k m G.toBCF).toContinuousMap p t)
          pathFiltration (closedGLFiniteLaw θ x : Measure (Path (WPlus (k+m+1)))) := by
  obtain ⟨G, hG, hDyn⟩ := glFiniteLinkedTest_dynkin θ k f hf hc hs
  exact ⟨G, hG, fun m x => closedGLFiniteLaw_martingale_of_dynkin θ x _ _
    (fun y t => hDyn m y t)⟩

end GLNSpde
