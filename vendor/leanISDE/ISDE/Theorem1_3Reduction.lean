import ISDE.Statements
import ISDE.Intertwiners.PhysicalBoundaryPathFamily
import ISDE.Finite.CanonicalFiniteLaw
import ISDE.Probability.SkorokhodCoupling
import ISDE.Probability.PolishPath




open Filter MeasureTheory ProbabilityTheory Set Topology TopologicalSpace
open scoped BoundedContinuousFunction ProbabilityTheory ZeroAtInfty
namespace ISDE

open ISDE.Finite

section Marginals
variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  [MetrizableSpace E] [SecondCountableTopology E]

/-- The source-facing time marginals follow from `PathFamily` and the strong Markov law at zero. -/
theorem timeLaw_eq_lawAfter [LocallyCompactSpace E] [PolishSpace E]
    {P : MarkovSemigroup E} (hF : IsFeller P) (Q : PathFamily P)
    (ν : ProbabilityMeasure E) (t : Time) : timeLaw (pathLaw Q ν) t = P.lawAfter ν t := by
  apply ProbabilityMeasure.toMeasure_injective
  apply measure_ext_of_integral_c0
  intro f
  let c := 1 + ‖f‖
  have hc : 0 < c := by dsimp [c]; positivity
  let g : C₀(E, ℝ) := c⁻¹ • f
  have hNorm (x : E) : |g x| ≤ 1 := by
    change |c⁻¹ * f x| ≤ 1
    rw [abs_mul, abs_of_pos (inv_pos.mpr hc), ← div_eq_inv_mul, div_le_one hc]
    exact (f.toBCF.norm_coe_le_norm x).trans (by dsimp [c]; linarith)
  let τ : Path E → WithTop Time := fun _ => (0 : Time)
  have hτ : IsStoppingTime pathFiltration τ := isStoppingTime_const _ (0 : Time)
  have hfin : ∀ᵐ p ∂(pathLaw Q ν : Measure (Path E)), τ p ≠ ⊤ :=
    Eventually.of_forall fun _ => WithTop.coe_ne_top
  have hM := Q.strongMarkov ν τ hτ hfin t Set.univ MeasurableSet.univ g g.continuous.measurable hNorm
  have hObs : ∫ p, g (p t) ∂(pathLaw Q ν : Measure (Path E)) =
      ∫ p, hF.operator t g (p 0) ∂(pathLaw Q ν : Measure (Path E)) := by
    have hz : ((0 : Time) : WithTop Time).untopA = (0 : Time) := rfl
    simpa only [τ, hz, zero_add, Measure.restrict_univ, pathLaw, hF.operator_apply] using hM
  have hTest : ∫ y, g y ∂(timeLaw (pathLaw Q ν) t : Measure E) = ∫ y, g y ∂(P.lawAfter ν t : Measure E) := by
    letI := P.markov t
    calc
      _ = ∫ p, g (p t) ∂(pathLaw Q ν : Measure (Path E)) :=
        integral_map (ContinuousMap.measurable_eval t).aemeasurable g.continuous.measurable.aestronglyMeasurable
      _ = ∫ p, hF.operator t g (p 0) ∂(pathLaw Q ν : Measure (Path E)) := hObs
      _ = ∫ y, hF.operator t g y ∂(timeLaw (pathLaw Q ν) 0 : Measure E) :=
        (integral_map (ContinuousMap.measurable_eval 0).aemeasurable
          (hF.operator t g).continuous.measurable.aestronglyMeasurable).symm
      _ = ∫ y, hF.operator t g y ∂(ν : Measure E) := by rw [timeLaw_zero_of_pathLaw]
      _ = _ := integral_c0Kernel_measure_comp (P.kernel t) (hF.1 t) ν g
  change (∫ y, c⁻¹ * f y ∂(timeLaw (pathLaw Q ν) t : Measure E)) =
      ∫ y, c⁻¹ * f y ∂(P.lawAfter ν t : Measure E) at hTest
  rw [integral_const_mul, integral_const_mul] at hTest
  exact mul_left_cancel₀ (inv_ne_zero hc.ne') hTest
end Marginals

 
theorem pointMarginal_eq_kernel (P : MarkovSemigroup OmegaPlus) (F : IsFeller P)
    (Q : PathFamily P) (a : OmegaPlus) (t : Time) :
    (timeLaw (pointLaw Q a) t).toMeasure = P.kernel t a := by
  have hd : pathLaw Q (diracProba a) = pointLaw Q a := by
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.dirac_bind Q.kernel.measurable a
  rw [← hd, timeLaw_eq_lawAfter F Q, MarkovSemigroup.coe_lawAfter]
  exact Measure.dirac_bind (P.kernel t).measurable a

private theorem semigroup_ext (P R : MarkovSemigroup OmegaPlus) (h : P.kernel = R.kernel) : P = R := by
  cases P with
  | mk p hp h0 hAdd =>
    cases R with
    | mk q hq hq0 hqAdd =>
      change p = q at h
      subst q
      rfl

/-- Conditional uniqueness in the scaling property, among all Feller semigroups
whose path family has the same weak finite spectral limits at each enhanced start. -/
theorem semigroup_eq_of_physical_weak_scaling (η : ℝ)
    (hC : ∀ n : ℕ, IsGeneratorCore (isFeller_finiteMatrixEigenvalueSemigroup η (n+1)).operator
      (finiteSymmetricCoreTests (n+1)))
    (P : MarkovSemigroup OmegaPlus) (F : IsFeller P) (Q : PathFamily P)
    (h : ∀ (a : OmegaPlus) (x : ∀ n : ℕ, WFin (n+1)),
      Tendsto (fun n => embedUnscaled (x n)) atTop (𝓝 a) →
      Tendsto (fun n => (pointLaw (finiteMatrixSpectralPathFamily η (n+1)) (x n)).map embedUnscaledPath)
        atTop (𝓝 (pointLaw Q a))) :
    P = inverseLaguerreBoundarySemigroup η := by
  have he (a : OmegaPlus) : pointLaw Q a = pointLaw (inverseLaguerreBoundaryPathFamily η hC) a := by
    let x := approximateUnscaled a
    have hx : Tendsto (fun n => embedUnscaled (x n)) atTop (𝓝 a) :=
      tendsto_embedUnscaled_approximateUnscaled a
    exact tendsto_nhds_unique (h a x hx)
      (tendsto_finiteMatrixEmbedded_pointLaws_to_boundaryPath η hC a x hx)
  have hk : P.kernel = (inverseLaguerreBoundarySemigroup η).kernel := by
    funext t
    ext a A hA
    rw [← pointMarginal_eq_kernel P F Q a t, he a,
      pointMarginal_eq_kernel _ (isFeller_inverseLaguerreBoundarySemigroup η)]
  exact semigroup_ext P _ hk



theorem scaledPathLaw_eq_finiteMatrixEmbedded_pointLaw (η : ℝ) (F : FiniteSystem η) (n : ℕ)
    (x : WFin (n+1)) : scaledPathLaw F n (scaleFiniteRow x) =
      (pointLaw (finiteMatrixSpectralPathFamily η (n+1)) x).map embedUnscaledPath := by
  have hEq := F.unique n (scaleFiniteRow x) (scaledFiniteMatrixSpectralPathLaw η x)
    (isFiniteLaw_scaledFiniteMatrixSpectralPathLaw (Nat.succ_pos n) η x)
  rw [scaledPathLaw, ← hEq, scaledFiniteMatrixSpectralPathLaw]
  apply ProbabilityMeasure.toMeasure_injective
  change ((pointLaw (finiteMatrixSpectralPathFamily η (n+1)) x).toMeasure.map scaleFiniteParticlePath).map embedPath = _
  rw [Measure.map_map measurable_embedPath measurable_scaleFiniteParticlePath]
  rfl



theorem semigroup_eq_of_isScalingLimit (η : ℝ)
    (hC : ∀ n : ℕ, IsGeneratorCore (isFeller_finiteMatrixEigenvalueSemigroup η (n+1)).operator
      (finiteSymmetricCoreTests (n+1)))
    (F : FiniteSystem η) (P : MarkovSemigroup OmegaPlus) (hF : IsFeller P) (Q : PathFamily P)
    (hScale : IsScalingLimit F Q) : P = inverseLaguerreBoundarySemigroup η := by
  apply semigroup_eq_of_physical_weak_scaling η hC P hF Q
  intro a x hx
  have h := (hScale a (fun n => scaleFiniteRow (x n)) hx).1
  simpa only [scaledPathLaw_eq_finiteMatrixEmbedded_pointLaw] using h



theorem theorem1_3_from_remaining_inputs
    (hCore : ∀ (η : ℝ) (n : ℕ),
      IsGeneratorCore (isFeller_finiteMatrixEigenvalueSemigroup η (n+1)).operator
        (finiteSymmetricCoreTests (n+1)))
    (hRep : ∀ (ν : ℕ → ProbabilityMeasure (Path OmegaPlus)) (μ : ProbabilityMeasure (Path OmegaPlus)),
      Tendsto ν atTop (𝓝 μ) →
      ∃ c : ProbabilityMeasure ((ℕ → Path OmegaPlus) × Path OmegaPlus),
        (∀ n, c.map (fun p => p.1 n) = ν n) ∧ c.map Prod.snd = μ ∧
        ∀ᵐ p ∂c.toMeasure, Tendsto p.1 atTop (𝓝 p.2)) :
    Theorem1_3 := by
  intro η F
  let Q := inverseLaguerreBoundaryPathFamily η (hCore η)
  refine ⟨inverseLaguerreBoundarySemigroup η,
    ⟨isFeller_inverseLaguerreBoundarySemigroup η, Q, ?_⟩, ?_⟩
  · intro a x hx
    let y (n : ℕ) := multiplyFiniteRowByRank (x n)
    have hScale (n : ℕ) : scaleFiniteRow (y n) = x n := scale_multiplyFiniteRowByRank (Nat.succ_pos n) _
    have hy : Tendsto (fun n => embedUnscaled (y n)) atTop (𝓝 a) := by
      simpa only [embedUnscaled, hScale] using hx
    have hw := tendsto_finiteMatrixEmbedded_pointLaws_to_boundaryPath η (hCore η) a y hy
    have hCompare (n : ℕ) : scaledPathLaw F n (x n) =
        (pointLaw (finiteMatrixSpectralPathFamily η (n+1)) (y n)).map embedUnscaledPath := by
      rw [← hScale n]
      exact scaledPathLaw_eq_finiteMatrixEmbedded_pointLaw η F n (y n)
    have h : Tendsto (fun n => scaledPathLaw F n (x n)) atTop (𝓝 (pointLaw Q a)) := by
      simpa only [hCompare] using hw
    obtain ⟨c,hν,hμ,hc⟩ := hRep _ _ h
    exact ⟨h, hasL2Coupling_of_path_tendsto c hν hμ hc⟩
  · intro P hP
    obtain ⟨hF,Q',hScale⟩ := hP
    exact semigroup_eq_of_isScalingLimit η (hCore η) F P hF Q' hScale



theorem theorem1_3_of_finite_symmetric_cores
    (hCore : ∀ (η : ℝ) (n : ℕ),
      IsGeneratorCore (isFeller_finiteMatrixEigenvalueSemigroup η (n+1)).operator
        (finiteSymmetricCoreTests (n+1))) : Theorem1_3 := by
  letI := polishSpace_path OmegaPlus
  exact theorem1_3_from_remaining_inputs hCore Skorokhod.exists_coupling_of_weak_tendsto

end ISDE
