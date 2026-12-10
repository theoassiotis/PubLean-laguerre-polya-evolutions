module

public import GLNSpde.Boundary.PositiveGLFixedTimeApproximation
public import GLNSpde.Boundary.PositiveOrbitalWeakTopology
public import GLNSpde.Boundary.PositiveGLBoundaryKernel

/-! Enhanced fixed-time convergence of the actual finite GL laws.
Uniform Haar projection approximation is integrated under the checked finite
trace compact containment, then actual boundary projections identify the limit. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators ENNReal BoundedContinuousFunction
namespace GLNSpde
open Draft OrbitalBeta.Foundations

private theorem enhancedTimeLaw_eq_marginal (θ : ℝ) (t : Time) {n : ℕ} (x : WPlus n) :
    glPositiveFiniteEnhancedTimeLaw θ t x =
      (closedGLTransitionKernel θ t x).toProbabilityMeasure.map glFiniteEnhancedRow := by
  apply ProbabilityMeasure.toMeasure_injective
  change (closedGLFiniteLaw θ x : Measure (Path (WPlus n))).map (fun p => glFiniteEnhancedRow (p t)) =
    ((closedGLFiniteLaw θ x : Measure (Path (WPlus n))).map (fun p => p t)).map glFiniteEnhancedRow
  rw [Measure.map_map continuous_glFiniteEnhancedRow.measurable (ContinuousMap.measurable_eval t)]
  rfl

private theorem projectedTransition_integral (θ : ℝ) (t : Time) (k m : ℕ) (x : WPlus (k+m+1))
    (f : WPlus (k+1) →ᵇ ℝ) :
    (∫ y, f y ∂(glPositiveFiniteProjectedTransitionLaw θ t k m x : Measure (WPlus (k+1)))) =
      ∫ z, (∫ y, f y ∂glPositiveDownRowKernel k m z) ∂closedGLTransitionKernel θ t x := by
  change (∫ y, f y ∂(glPositiveDownRowKernel k m ∘ₖ closedGLTransitionKernel θ t) x) = _
  exact Kernel.integral_comp (f.integrable _)

private theorem projection_map_integral (k n : ℕ) (ρ : ProbabilityMeasure (WPlus n))
    (f : WPlus (k+1) →ᵇ ℝ) :
    (∫ y, f y ∂(glPositiveProjections (ρ.map glFiniteEnhancedRow) k : Measure (WPlus (k+1)))) =
      ∫ x, (∫ y, f y ∂glPositiveOrbitalBoundaryLink k (glFiniteEnhancedRow x)) ∂(ρ : Measure (WPlus n)) := by
  let K := glPositiveOrbitalBoundaryLink k
  have hact : Continuous (fun v : UpsilonPlus => ∫ y, f y ∂K v) :=
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp (continuous_glPositiveOrbitalBoundaryLink k)
  change (∫ y, f y ∂(K ∘ₘ (ρ : Measure (WPlus n)).map glFiniteEnhancedRow)) = _
  rw [Measure.comp_eq_comp_const_apply]
  rw [Kernel.integral_comp (f.integrable _)]
  change (∫ v, (∫ y, f y ∂K v) ∂(ρ : Measure (WPlus n)).map glFiniteEnhancedRow) = _
  rw [integral_map (f := fun v : UpsilonPlus => ∫ y, f y ∂K v)
    continuous_glFiniteEnhancedRow.measurable.aemeasurable hact.measurable.aestronglyMeasurable]

/-- Proposition 2.4's exact enhanced state convergence at every fixed time,
for the actual finite GL laws and the constructed positive boundary probability. -/
theorem glPositiveFiniteEnhancedTimeLaw_tendsto (θ : ℝ) (t : Time)
    (a : (n : ℕ) → WPlus (n+1)) (v : UpsilonPlus)
    (ha : Tendsto (fun n => positiveEmbedding (a n).val) atTop (𝓝 v.val)) :
    Tendsto (fun n => glPositiveFiniteEnhancedTimeLaw θ t (a n)) atTop
      (𝓝 (glPositiveTransitionProbability glPositiveOrbitalClassification_proved θ t v)) := by
  apply (glPositiveProjections_tendsto_iff _ _).mpr
  intro k
  apply (tendsto_add_atTop_iff_nat k).mp
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  let ρ (m : ℕ) := (closedGLTransitionKernel θ t (a (k+m))).toProbabilityMeasure
  have hT : IsTightMeasureSet (range (fun m => ((ρ m).map glFiniteEnhancedRow : Measure UpsilonPlus))) := by
    have hfull := glPositiveFiniteEnhancedTimeLaw_tight θ t a v ha
    apply hfull.subset
    rintro μ ⟨m, rfl⟩
    refine ⟨k+m, ?_⟩
    change (glPositiveFiniteEnhancedTimeLaw θ t (a (k+m)) : Measure UpsilonPlus) =
      ((ρ m).map glFiniteEnhancedRow : Measure UpsilonPlus)
    rw [enhancedTimeLaw_eq_marginal]
  have hErr := glPositiveFiniteOrbitalLaw_integral_approx k ρ hT f
  have hL := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (glPositiveFiniteProjectedTransitionLaw_tendsto θ t a v ha k) f
  have heq (m : ℕ) :
      (∫ x, ((∫ y, f y ∂(glPositiveFiniteOrbitalLaw k m x : Measure (WPlus (k+1)))) -
          (∫ y, f y ∂glPositiveOrbitalBoundaryLink k (glFiniteEnhancedRow x))) ∂(ρ m : Measure (WPlus (k+m+1)))) =
        (∫ y, f y ∂(glPositiveFiniteProjectedTransitionLaw θ t k m (a (k+m)) : Measure (WPlus (k+1)))) -
          (∫ y, f y ∂(glPositiveProjections (glPositiveFiniteEnhancedTimeLaw θ t (a (k+m))) k : Measure (WPlus (k+1)))) := by
    let F := fellerTestFunction (glPositiveDownRowKernel k m) (continuous_glPositiveDownRowKernel k m) f
    let G : WPlus (k+m+1) →ᵇ ℝ := (fellerTestFunction (glPositiveOrbitalBoundaryLink k) (continuous_glPositiveOrbitalBoundaryLink k) f).compContinuous
      ⟨glFiniteEnhancedRow, continuous_glFiniteEnhancedRow⟩
    change (∫ x, F x - G x ∂(ρ m : Measure (WPlus (k+m+1)))) = _
    rw [integral_sub (F.integrable _) (G.integrable _), projectedTransition_integral,
      enhancedTimeLaw_eq_marginal, projection_map_integral]
    rfl
  have heq' (m : ℕ) :
      (∫ y, f y ∂(glPositiveProjections (glPositiveFiniteEnhancedTimeLaw θ t (a (k+m))) k : Measure (WPlus (k+1)))) =
        (∫ y, f y ∂(glPositiveFiniteProjectedTransitionLaw θ t k m (a (k+m)) : Measure (WPlus (k+1)))) -
          (∫ x, ((∫ y, f y ∂(glPositiveFiniteOrbitalLaw k m x : Measure (WPlus (k+1)))) -
            (∫ y, f y ∂glPositiveOrbitalBoundaryLink k (glFiniteEnhancedRow x))) ∂(ρ m : Measure (WPlus (k+m+1)))) := by
    rw [heq]
    ring
  have hh := (hL.sub hErr).congr' (Eventually.of_forall fun m => (heq' m).symm)
  have hindex (m : ℕ) :
      (∫ y, f y ∂(glPositiveProjections (glPositiveFiniteEnhancedTimeLaw θ t (a (k+m))) k : Measure (WPlus (k+1)))) =
        (∫ y, f y ∂(glPositiveProjections (glPositiveFiniteEnhancedTimeLaw θ t (a (m+k))) k : Measure (WPlus (k+1)))) :=
    congrArg (fun N : ℕ => ∫ y, f y ∂(glPositiveProjections (glPositiveFiniteEnhancedTimeLaw θ t (a N)) k : Measure (WPlus (k+1))))
      (Nat.add_comm k m)
  simpa only [sub_zero] using hh.congr' (Eventually.of_forall hindex)

/-- The same enhanced fixed-time limit, expressed as the actual positive
boundary transition kernel constructed from the coherent finite laws. -/
theorem glPositiveFiniteEnhancedTimeLaw_tendsto_kernel (θ : ℝ) (t : Time)
    (a : (n : ℕ) → WPlus (n+1)) (v : UpsilonPlus)
    (ha : Tendsto (fun n => positiveEmbedding (a n).val) atTop (𝓝 v.val)) :
    Tendsto (fun n => glPositiveFiniteEnhancedTimeLaw θ t (a n)) atTop
      (𝓝 (glPositiveBoundaryKernel θ t v).toProbabilityMeasure) :=
  glPositiveFiniteEnhancedTimeLaw_tendsto θ t a v ha

end GLNSpde
