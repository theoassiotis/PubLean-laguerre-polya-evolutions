module

public import GLNSpde.Boundary.PositiveGLFixedTimeLimit

/-! Compact-local uniform approximation of the actual finite GL transition
actions by the actual enhanced boundary transition, at every fixed time. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology BigOperators Classical BoundedContinuousFunction
namespace GLNSpde
open Draft

private instance : PseudoMetrizableSpace UpsilonPlus :=
  (Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding (Subtype.val : UpsilonPlus → PositiveData)).isInducing.pseudoMetrizableSpace

private def glTransitionSplice (N : ℕ → ℕ) (x : (i : ℕ) → WPlus (N i+1)) (v : UpsilonPlus)
    (n : ℕ) : WPlus (n+1) := by
  classical
  exact if h : ∃ i, N i = n then h.choose_spec ▸ x h.choose else positiveApproximation v n

private theorem glTransitionSplice_at (N : ℕ → ℕ) (hN : Function.Injective N)
    (x : (i : ℕ) → WPlus (N i+1)) (v : UpsilonPlus) (i : ℕ) :
    glTransitionSplice N x v (N i) = x i := by
  unfold glTransitionSplice
  split
  · rename_i h
    have hi : h.choose = i := hN h.choose_spec
    apply eq_of_heq
    apply (eqRec_heq (φ := fun n => WPlus (n+1)) h.choose_spec (x h.choose)).trans
    exact (Sigma.mk.inj (congrArg (fun j => (⟨N j, x j⟩ : Sigma fun n => WPlus (n+1))) hi)).2
  · rename_i h
    exact False.elim (h ⟨i, rfl⟩)

private theorem glTransitionSplice_tendsto (N : ℕ → ℕ) (hN : StrictMono N)
    (x : (i : ℕ) → WPlus (N i+1)) (v : UpsilonPlus)
    (hx : Tendsto (fun i => positiveEmbedding (x i).val) atTop (𝓝 v.val)) :
    Tendsto (fun n => positiveEmbedding (glTransitionSplice N x v n).val) atTop (𝓝 v.val) := by
  apply tendsto_def.mpr
  intro U hU
  obtain ⟨I, hI⟩ := eventually_atTop.mp (hx.eventually hU)
  obtain ⟨J, hJ⟩ := eventually_atTop.mp ((tendsto_positiveApproximation v).eventually hU)
  filter_upwards [eventually_ge_atTop (max (N I) J)] with n hn
  change positiveEmbedding (glTransitionSplice N x v n).val ∈ U
  by_cases h : ∃ i, N i = n
  · obtain ⟨i, rfl⟩ := h
    rw [glTransitionSplice_at N hN.injective]
    exact hI i (hN.le_iff_le.mp ((le_max_left _ _).trans hn))
  · rw [glTransitionSplice, dite_eq_right h]
    exact hJ n ((le_max_right _ _).trans hn)

private theorem finiteTransitionAction_eq_enhanced (θ : ℝ) (u : Time) {n : ℕ}
    (f : UpsilonPlus →ᵇ ℝ) (x : WPlus n) :
    closedGLTransitionAction θ u (f.compContinuous ⟨glFiniteEnhancedRow, continuous_glFiniteEnhancedRow⟩) x =
      ∫ v, f v ∂(glPositiveFiniteEnhancedTimeLaw θ u x : Measure UpsilonPlus) := by
  rw [glPositiveFiniteEnhancedTimeLaw, ProbabilityMeasure.toMeasure_map]
  rw [integral_map (φ := fun p : Path (WPlus n) => glFiniteEnhancedRow (p u))
    (continuous_glFiniteEnhancedRow.measurable.comp (ContinuousMap.measurable_eval u)).aemeasurable
    f.continuous.measurable.aestronglyMeasurable]
  rfl

set_option maxHeartbeats 1200000 in
/-- The actual finite transition action approximates the actual enhanced
boundary action uniformly on every normalized mass sublevel, at fixed time. -/
private theorem glFiniteFamily_uniform_mass
    (F : (n : ℕ) → WPlus (n+1) → ProbabilityMeasure UpsilonPlus)
    (Q : UpsilonPlus → ProbabilityMeasure UpsilonPlus) (hQ : Continuous Q)
    (hF : ∀ (a : (n : ℕ) → WPlus (n+1)) (v : UpsilonPlus),
      Tendsto (fun n => positiveEmbedding (a n).val) atTop (𝓝 v.val) →
      Tendsto (fun n => F n (a n)) atTop (𝓝 (Q v)))
    (f : UpsilonPlus →ᵇ ℝ) (C : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x : WPlus (n+1), (glFiniteEnhancedRow x).val.2 ≤ C →
      ‖(∫ z, f z ∂(F n x : Measure UpsilonPlus)) -
        (∫ v, f v ∂(Q (glFiniteEnhancedRow x) : Measure UpsilonPlus))‖ < ε := by
  classical
  rw [eventually_atTop]
  by_contra! hbad
  have hbad' : ∀ N : ℕ, ∃ n > N, ∃ x : WPlus (n+1),
      (glFiniteEnhancedRow x).val.2 ≤ C ∧ ε ≤
        ‖(∫ z, f z ∂(F n x : Measure UpsilonPlus)) -
          (∫ v, f v ∂(Q (glFiniteEnhancedRow x) : Measure UpsilonPlus))‖ := by
    intro N
    obtain ⟨n, hn, x, hx, he⟩ := hbad (N+1)
    exact ⟨n, by omega, x, hx, he⟩
  obtain ⟨N, hN, hrows⟩ := Nat.exists_strictMono_subsequence hbad'
  choose x hx he using hrows
  obtain ⟨v, _, φ, hφ, hlim⟩ := (isCompact_positiveMassSublevel C).tendsto_subseq hx
  let M := N ∘ φ
  have hM : StrictMono M := hN.comp hφ
  let a := glTransitionSplice M (fun i => x (φ i)) v
  have ha := glTransitionSplice_tendsto M hM (fun i => x (φ i)) v
    ((continuous_subtype_val.tendsto v).comp hlim)
  have hLaws := (hF a v ha).comp hM.tendsto_atTop
  have ha' (i : ℕ) : a (M i) = x (φ i) :=
    glTransitionSplice_at M hM.injective (fun i => x (φ i)) v i
  have hselected : Tendsto (fun i => F (M i) (x (φ i))) atTop
      (𝓝 (Q v)) :=
    hLaws.congr' (Eventually.of_forall fun i =>
      congrArg (fun y : WPlus (M i+1) => F (M i) y) (ha' i))
  have hL := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hselected f
  have hR := ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp hQ).tendsto v |>.comp hlim
  have hz : Tendsto (fun i =>
      ‖(∫ z, f z ∂(F (M i) (x (φ i)) : Measure UpsilonPlus)) -
        (∫ z, f z ∂(Q (glFiniteEnhancedRow (x (φ i))) : Measure UpsilonPlus))‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def,
      Measure.coe_toProbabilityMeasure, sub_self, norm_zero] using (hL.sub hR).norm
  exact (not_le_of_gt hε) (ge_of_tendsto hz (Eventually.of_forall fun i => he (φ i)))

/-- The actual finite transition action approximates the actual enhanced
boundary action uniformly on every normalized mass sublevel, at fixed time. -/
theorem glPositiveTransition_uniform_mass (θ : ℝ) (u : Time) (f : UpsilonPlus →ᵇ ℝ)
    (C : ℝ) (_hC : 0 ≤ C) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x : WPlus (n+1), (glFiniteEnhancedRow x).val.2 ≤ C →
      ‖closedGLTransitionAction (n := n+1) θ u
          (f.compContinuous (⟨glFiniteEnhancedRow, continuous_glFiniteEnhancedRow⟩ : C(WPlus (n+1), UpsilonPlus))) x -
        (∫ v, f v ∂glPositiveBoundaryKernel θ u (glFiniteEnhancedRow x))‖ < ε := by
  have hQ := (glPositiveBoundaryKernel_joint θ).comp
    ((continuous_const : Continuous (fun _ : UpsilonPlus => u)).prodMk
      (continuous_id : Continuous (fun v : UpsilonPlus => v)))
  dsimp only [Function.comp_def] at hQ
  have h := glFiniteFamily_uniform_mass
    (fun _ x => glPositiveFiniteEnhancedTimeLaw θ u x)
    (fun v => (glPositiveBoundaryKernel θ u v).toProbabilityMeasure) hQ
    (glPositiveFiniteEnhancedTimeLaw_tendsto_kernel θ u) f C ε hε
  simpa only [finiteTransitionAction_eq_enhanced, Measure.coe_toProbabilityMeasure] using h

end GLNSpde
