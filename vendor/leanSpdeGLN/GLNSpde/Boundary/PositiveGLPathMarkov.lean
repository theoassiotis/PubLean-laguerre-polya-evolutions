module

public import GLNSpde.Boundary.PositiveGLBoundaryFeller
public import GLNSpde.Boundary.PositiveGLFixedTimeTightness
public import GLNSpde.Boundary.PositiveGLFixedTimeTransitionUniform
public import GLNSpde.Entire.PositiveEnhancedLaw
public import GLNSpde.Stochastic.PathMarkovTest

/-! Identification of a compact-open GL subsequential limit by the actual
positive boundary transition semigroup. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology ENNReal BoundedContinuousFunction

namespace GLNSpde
open Draft

private instance : PseudoMetrizableSpace UpsilonPlus :=
  (Topology.IsEmbedding.subtypeVal :
    Topology.IsEmbedding (Subtype.val : UpsilonPlus → PositiveData)).isInducing.pseudoMetrizableSpace

private def finiteEnhancedBCF {n : ℕ} (f : UpsilonPlus →ᵇ ℝ) : WPlus n →ᵇ ℝ :=
  f.compContinuous ⟨glFiniteEnhancedRow, continuous_glFiniteEnhancedRow⟩

attribute [local irreducible] glPositiveBoundaryKernel in
private theorem boundaryTransitionAction_continuous (θ : ℝ) (u : Time) (f : UpsilonPlus →ᵇ ℝ) :
    Continuous (fun a => ∫ w, f w ∂glPositiveBoundaryKernel θ u a) := by
  have hK : Continuous (fun a : UpsilonPlus => (glPositiveBoundaryKernel θ u a).toProbabilityMeasure) :=
    (glPositiveBoundaryKernel_joint θ).comp
      ((continuous_const : Continuous (fun _ : UpsilonPlus => u)).prodMk continuous_id)
  exact (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp hK

private def boundaryTransitionBCF (θ : ℝ) (u : Time) (f : UpsilonPlus →ᵇ ℝ) : UpsilonPlus →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun a => ∫ w, f w ∂glPositiveBoundaryKernel θ u a,
      boundaryTransitionAction_continuous θ u f⟩
    (2 * ‖f‖) (by
      intro x y
      have hb (v : UpsilonPlus) : ‖∫ w, f w ∂glPositiveBoundaryKernel θ u v‖ ≤ ‖f‖ :=
        (norm_integral_le_of_norm_le_const (ae_of_all _ fun w => f.norm_coe_le_norm w)).trans_eq (by simp)
      change dist (∫ w, f w ∂glPositiveBoundaryKernel θ u x) (∫ w, f w ∂glPositiveBoundaryKernel θ u y) ≤ _
      exact (dist_le_norm_add_norm _ _).trans ((add_le_add (hb x) (hb y)).trans_eq (by ring)))

private theorem finiteAction_norm_le {n : ℕ} (θ : ℝ) (u : Time) (f : UpsilonPlus →ᵇ ℝ) (x : WPlus n) :
    ‖closedGLTransitionAction θ u (finiteEnhancedBCF f) x‖ ≤ ‖f‖ := by
  rw [← closedGLTransitionKernel_integral]
  exact (norm_integral_le_of_norm_le_const (ae_of_all _ fun w => f.norm_coe_le_norm (glFiniteEnhancedRow w))).trans_eq (by simp)

private theorem boundaryAction_norm_le (θ : ℝ) (u : Time) (f : UpsilonPlus →ᵇ ℝ) (v : UpsilonPlus) :
    ‖boundaryTransitionBCF θ u f v‖ ≤ ‖f‖ := by
  change ‖∫ w, f w ∂glPositiveBoundaryKernel θ u v‖ ≤ ‖f‖
  exact (norm_integral_le_of_norm_le_const (ae_of_all _ fun w => f.norm_coe_le_norm w)).trans_eq (by simp)

set_option maxHeartbeats 650000 in
private theorem glFiniteLimit_markov_test (θ : ℝ)
    (a : (n : ℕ) → WPlus (n + 1)) (v : UpsilonPlus)
    (ha : Tendsto (fun n => positiveEmbedding (a n).val) atTop (𝓝 v.val))
    (r : ℕ → ℕ) (hr : Tendsto r atTop atTop)
    (μ : PathLaw UpsilonPlus)
    (hμ : Tendsto (fun n => glFiniteEnhancedLaw (closedGLFiniteLaw θ (a (r n)))) atTop (𝓝 μ))
    (s u : Time) (f : UpsilonPlus →ᵇ ℝ) (g : C(Iic s, UpsilonPlus) →ᵇ ℝ)
    (hApprox : ∀ C ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ x : WPlus (n + 1),
      (glFiniteEnhancedRow x).val.2 ≤ C →
      ‖closedGLTransitionAction θ u (finiteEnhancedBCF f) x -
          boundaryTransitionBCF θ u f (glFiniteEnhancedRow x)‖ < ε) :
    (∫ p, g (pathPrefix s p) * f (p (s + u)) ∂(μ : Measure (Path UpsilonPlus))) =
      ∫ p, g (pathPrefix s p) * (∫ w, f w ∂glPositiveBoundaryKernel θ u (p s))
        ∂(μ : Measure (Path UpsilonPlus)) := by
  let P (n : ℕ) := (closedGLFiniteLaw θ (a (r n)) : Measure (Path (WPlus (r n + 1))))
  let Q (n : ℕ) := glFiniteEnhancedLaw (closedGLFiniteLaw θ (a (r n)))
  let T : C(UpsilonPlus, ℝ) := (boundaryTransitionBCF θ u f).toContinuousMap
  let F : Path UpsilonPlus →ᵇ ℝ := f.compContinuous ⟨fun p => p (s + u), continuous_eval_const _⟩
  let H : Path UpsilonPlus →ᵇ ℝ := (boundaryTransitionBCF θ u f).compContinuous
    ⟨fun p => p s, continuous_eval_const _⟩
  let G : Path UpsilonPlus →ᵇ ℝ := g.compContinuous ⟨pathPrefix s, continuous_pathPrefix s⟩
  let E (n : ℕ) (p : Path (WPlus (r n + 1))) :=
    G (glFiniteEnhancedPath p) * (closedGLTransitionAction θ u (finiteEnhancedBCF f) (p s) -
      T (glFiniteEnhancedRow (p s)))
  have hEcont (n : ℕ) : Continuous (E n) := by
    exact (G.continuous.comp continuous_glFiniteEnhancedPath).mul
      ((continuous_closedGLTransitionAction θ u _).sub (T.continuous.comp continuous_glFiniteEnhancedRow)
        |>.comp (continuous_eval_const s))
  have hEb (n : ℕ) (p : Path (WPlus (r n + 1))) : ‖E n p‖ ≤ ‖g‖ * (2 * ‖f‖) := by
    unfold E
    rw [norm_mul]
    refine mul_le_mul (g.norm_coe_le_norm _) ((norm_sub_le _ _).trans ?_) (norm_nonneg _) (norm_nonneg _)
    exact (add_le_add (finiteAction_norm_le θ u f _) (boundaryAction_norm_le θ u f _)).trans_eq (by ring)
  have hEi (n : ℕ) : Integrable (E n) (P n) := (integrable_const (‖g‖ * (2 * ‖f‖))).mono'
    (hEcont n).measurable.aestronglyMeasurable (ae_of_all _ (hEb n))
  have hSmall : Tendsto (fun n => ∫ p, E n p ∂P n) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let δ := ε / (4 * (‖g‖ * (2 * ‖f‖) + 1))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hTight := glPositiveFiniteEnhancedTimeLaw_tight θ s a v ha
    obtain ⟨K, hK, hKm⟩ := (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hTight)
      (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)
    obtain ⟨C, hC⟩ := (hK.image (continuous_snd.comp continuous_subtype_val)).bddAbove
    let η := ε / (4 * (‖g‖ + 1))
    have hη : 0 < η := by dsimp [η]; positivity
    filter_upwards [hr.eventually (hApprox C η hη)] with n hn
    let A : Set (Path (WPlus (r n + 1))) := (fun p => glFiniteEnhancedRow (p s)) ⁻¹' K
    have hA : MeasurableSet A := (continuous_glFiniteEnhancedRow.comp (continuous_eval_const s)).measurable hK.isClosed.measurableSet
    have htail : (P n).real Aᶜ ≤ δ := by
      have hb := hKm _ (mem_range_self (r n))
      have hm : Measurable (fun p : Path (WPlus (r n+1)) => glFiniteEnhancedRow (p s)) :=
        continuous_glFiniteEnhancedRow.measurable.comp (ContinuousMap.measurable_eval s)
      rw [glPositiveFiniteEnhancedTimeLaw, ProbabilityMeasure.toMeasure_map,
        Measure.map_apply hm hK.isClosed.measurableSet.compl] at hb
      simpa only [measureReal_def, ENNReal.toReal_ofReal hδ.le, preimage_compl] using
        ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hb
    have hEsmall (p : Path (WPlus (r n + 1))) (hp : p ∈ A) : ‖E n p‖ ≤ ε / 4 := by
      have hC' : (glFiniteEnhancedRow (p s)).val.2 ≤ C := hC (mem_image_of_mem _ hp)
      have hh := (hn (p s) hC').le
      unfold E
      rw [norm_mul]
      refine (mul_le_mul (g.norm_coe_le_norm _) hh (norm_nonneg _) (norm_nonneg _)).trans ?_
      change ‖g‖ * η ≤ ε / 4
      dsimp [η]
      apply (le_div_iff₀ (by norm_num : 0 < (4 : ℝ))).mpr
      field_simp [show ‖g‖ + 1 ≠ 0 by positivity]
      linarith only [hε]
    have hIn : ‖∫ p in A, E n p ∂P n‖ ≤ ε / 4 := by
      exact (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) hEsmall).trans
        ((mul_le_mul_of_nonneg_left measureReal_le_one (by positivity)).trans_eq (mul_one _))
    have hOut : ‖∫ p in Aᶜ, E n p ∂P n‖ ≤ ε / 4 := by
      refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) (fun p _ => hEb n p)).trans
        ((mul_le_mul_of_nonneg_left htail (by positivity)).trans ?_)
      dsimp [δ]
      apply (le_div_iff₀ (by norm_num : 0 < (4 : ℝ))).mpr
      field_simp [show ‖g‖ * (2 * ‖f‖) + 1 ≠ 0 by positivity]
      linarith only [hε]
    rw [dist_zero_right, ← integral_add_compl hA (hEi n)]
    exact (norm_add_le _ _).trans_lt (by linarith only [hIn, hOut, hε])
  have hEq (n : ℕ) : (∫ p, (G * F) p ∂(Q n : Measure _)) - (∫ p, (G * H) p ∂(Q n : Measure _)) =
      ∫ p, E n p ∂P n := by
    let j : C(WPlus (r n + 1), UpsilonPlus) := ⟨glFiniteEnhancedRow, continuous_glFiniteEnhancedRow⟩
    let gn : C(Iic s, WPlus (r n + 1)) →ᵇ ℝ :=
      g.compContinuous ⟨fun q => j.comp q, ContinuousMap.continuous_postcomp _⟩
    change (∫ p, (G * F) p ∂(P n).map glFiniteEnhancedPath) -
      (∫ p, (G * H) p ∂(P n).map glFiniteEnhancedPath) = _
    rw [integral_map continuous_glFiniteEnhancedPath.measurable.aemeasurable (G * F).continuous.measurable.aestronglyMeasurable,
      integral_map continuous_glFiniteEnhancedPath.measurable.aemeasurable (G * H).continuous.measurable.aestronglyMeasurable]
    have htest := closedGLFiniteLaw_markov_test θ (a (r n)) s u (finiteEnhancedBCF f) gn
    change (∫ p, (G * F) (glFiniteEnhancedPath p) ∂P n) = ∫ p,
      G (glFiniteEnhancedPath p) * closedGLTransitionAction θ u (finiteEnhancedBCF f) (p s) ∂P n at htest
    rw [htest]
    have hi₁ : Integrable (fun p : Path (WPlus (r n + 1)) =>
        G (glFiniteEnhancedPath p) * closedGLTransitionAction θ u (finiteEnhancedBCF f) (p s)) (P n) :=
      (integrable_const (‖g‖ * ‖f‖)).mono'
        ((G.continuous.comp continuous_glFiniteEnhancedPath).mul
          ((continuous_closedGLTransitionAction θ u _).comp (continuous_eval_const s))).measurable.aestronglyMeasurable
        (ae_of_all _ fun p => by
          rw [norm_mul]
          exact mul_le_mul (g.norm_coe_le_norm _) (finiteAction_norm_le θ u f _)
            (norm_nonneg _) (norm_nonneg _))
    have hi₂ : Integrable (fun p : Path (WPlus (r n + 1)) => (G * H) (glFiniteEnhancedPath p)) (P n) :=
      (integrable_const ‖G * H‖).mono' ((G * H).continuous.comp continuous_glFiniteEnhancedPath).measurable.aestronglyMeasurable
        (ae_of_all _ fun p => (G * H).norm_coe_le_norm _)
    rw [← integral_sub hi₁ hi₂]
    apply integral_congr_ae
    exact ae_of_all _ fun p => by
      change G (glFiniteEnhancedPath p) * closedGLTransitionAction θ u (finiteEnhancedBCF f) (p s) -
        G (glFiniteEnhancedPath p) * T (glFiniteEnhancedRow (p s)) = E n p
      exact (mul_sub _ _ _).symm
  have h := (((ProbabilityMeasure.continuous_integral_boundedContinuousFunction (G * F)).tendsto _).comp hμ).sub
    (((ProbabilityMeasure.continuous_integral_boundedContinuousFunction (G * H)).tendsto _).comp hμ)
  have hzero : Tendsto (fun n => (∫ p, (G * F) p ∂(Q n : Measure _)) -
      (∫ p, (G * H) p ∂(Q n : Measure _))) atTop (𝓝 0) := hSmall.congr fun n => (hEq n).symm
  exact sub_eq_zero.mp (tendsto_nhds_unique h hzero)

/-- Every supplied compact-open weak limit of the actual enhanced finite
laws has the constructed boundary transition kernel. -/
theorem glFiniteEnhancedWeakLimit_subsequence_isMarkov (θ : ℝ)
    (a : (n : ℕ) → WPlus (n + 1)) (v : UpsilonPlus)
    (ha : Tendsto (fun n => positiveEmbedding (a n).val) atTop (𝓝 v.val))
    (r : ℕ → ℕ) (hr : Tendsto r atTop atTop)
    (μ : PathLaw UpsilonPlus)
    (hμ : Tendsto (fun n => glFiniteEnhancedLaw (closedGLFiniteLaw θ (a (r n)))) atTop (𝓝 μ)) :
    isMarkovLaw (glPositiveBoundaryKernel θ) μ := by
  apply isMarkovLaw_of_pathPrefixTests (glPositiveBoundaryKernel θ) (glPositiveBoundaryKernel_markov θ)
  intro s u f g
  apply glFiniteLimit_markov_test θ a v ha r hr μ hμ s u f g
  intro C ε hε
  filter_upwards [glPositiveTransition_uniform_mass θ u f (max 0 C) (le_max_left _ _) ε hε] with n hn
  exact fun x hx => hn x (hx.trans (le_max_right _ _))

theorem glFiniteEnhancedWeakLimit_isMarkov (θ : ℝ)
    (a : (n : ℕ) → WPlus (n + 1)) (v : UpsilonPlus)
    (ha : Tendsto (fun n => positiveEmbedding (a n).val) atTop (𝓝 v.val))
    (μ : PathLaw UpsilonPlus)
    (hμ : Tendsto (fun n => glFiniteEnhancedLaw (closedGLFiniteLaw θ (a n))) atTop (𝓝 μ)) :
    isMarkovLaw (glPositiveBoundaryKernel θ) μ :=
  glFiniteEnhancedWeakLimit_subsequence_isMarkov θ a v ha id tendsto_id μ hμ

private theorem finiteEnhancedLaw_eval_zero {n : ℕ} (θ : ℝ) (x : WPlus n) :
    evaluationLaw (glFiniteEnhancedLaw (closedGLFiniteLaw θ x)) 0 = diracProba (glFiniteEnhancedRow x) := by
  apply ProbabilityMeasure.toMeasure_injective
  change ((closedGLFiniteLaw θ x : Measure (Path (WPlus n))).map glFiniteEnhancedPath).map
    (fun p : Path UpsilonPlus => p 0) = Measure.dirac (glFiniteEnhancedRow x)
  rw [Measure.map_map (ContinuousMap.measurable_eval 0) continuous_glFiniteEnhancedPath.measurable]
  have he : (fun p : Path UpsilonPlus => p 0) ∘ glFiniteEnhancedPath =ᵐ[
      (closedGLFiniteLaw θ x : Measure (Path (WPlus n)))] fun _ => glFiniteEnhancedRow x :=
    (closedGLFiniteLaw_start θ x).mono fun p hp => congrArg glFiniteEnhancedRow hp
  rw [Measure.map_congr he, Measure.map_const, measure_univ, one_smul]

/-- Initial data are retained by any compact-open weak limit of the
enhanced finite GL path laws. -/
theorem glFiniteEnhancedWeakLimit_subsequence_startsAt (θ : ℝ)
    (a : (n : ℕ) → WPlus (n + 1)) (v : UpsilonPlus)
    (ha : Tendsto (fun n => positiveEmbedding (a n).val) atTop (𝓝 v.val))
    (r : ℕ → ℕ) (hr : Tendsto r atTop atTop)
    (μ : PathLaw UpsilonPlus)
    (hμ : Tendsto (fun n => glFiniteEnhancedLaw (closedGLFiniteLaw θ (a (r n)))) atTop (𝓝 μ)) :
    startsAt μ v := by
  have hp := ((ProbabilityMeasure.continuous_map (continuous_eval_const (0 : Time))).tendsto μ).comp hμ
  change Tendsto (fun n => evaluationLaw (glFiniteEnhancedLaw (closedGLFiniteLaw θ (a (r n)))) 0) atTop
    (𝓝 (evaluationLaw μ 0)) at hp
  simp only [finiteEnhancedLaw_eval_zero] at hp
  have hv : Tendsto (fun n => glFiniteEnhancedRow (a n)) atTop (𝓝 v) := tendsto_subtype_rng.mpr ha
  have he := tendsto_nhds_unique hp ((continuous_diracProba.tendsto v).comp (hv.comp hr))
  have hm := congrArg ProbabilityMeasure.toMeasure he
  change (μ : Measure (Path UpsilonPlus)).map (fun p => p 0) = Measure.dirac v at hm
  change ∀ᵐ p ∂(μ : Measure (Path UpsilonPlus)), p 0 = v
  have h0 : ∀ᵐ w ∂(μ : Measure (Path UpsilonPlus)).map (fun p => p 0), w = v := by
    rw [hm]
    exact ae_eq_dirac id
  exact ae_of_ae_map (ContinuousMap.measurable_eval 0).aemeasurable h0

theorem glFiniteEnhancedWeakLimit_startsAt (θ : ℝ)
    (a : (n : ℕ) → WPlus (n + 1)) (v : UpsilonPlus)
    (ha : Tendsto (fun n => positiveEmbedding (a n).val) atTop (𝓝 v.val))
    (μ : PathLaw UpsilonPlus)
    (hμ : Tendsto (fun n => glFiniteEnhancedLaw (closedGLFiniteLaw θ (a n))) atTop (𝓝 μ)) :
    startsAt μ v :=
  glFiniteEnhancedWeakLimit_subsequence_startsAt θ a v ha id tendsto_id μ hμ

/-- Once the compact-open path-limit clause of Proposition 2.4 is supplied,
its whole Feller diffusion assertion follows from the checked finite
transition approximation and the constructed positive boundary semigroup. -/
theorem glEnhancedPathLimit_isFellerDiffusion (θ : ℝ) {X : PathFamily UpsilonPlus}
    (hX : glEnhancedPathLimit (fun _ => closedGLFiniteLaw θ) X) : isFellerDiffusion X := by
  have hp (v : UpsilonPlus) : Tendsto (fun n => glFiniteEnhancedLaw
      (closedGLFiniteLaw θ (positiveApproximation v n))) atTop (𝓝 (X v)) := by
    obtain ⟨ν, hgraph, hν⟩ := hX v (positiveApproximation v) (tendsto_positiveApproximation v)
    exact hν.congr fun n => (glFiniteEnhancedLaw_graph_iff _ _).mp (hgraph n)
  refine ⟨fun v => glFiniteEnhancedWeakLimit_startsAt θ _ v (tendsto_positiveApproximation v) _ (hp v),
    glPositiveBoundaryKernel θ, glPositiveBoundaryKernel_markov θ, ?_, glPositiveBoundarySemigroup_isFeller θ⟩
  intro v
  exact isStrongMarkovLaw_of_isMarkovLaw
    (glFiniteEnhancedWeakLimit_isMarkov θ _ v (tendsto_positiveApproximation v) _ (hp v))
    (glPositiveBoundaryKernel_markov θ) (boundaryTransitionAction_continuous θ)

end GLNSpde
