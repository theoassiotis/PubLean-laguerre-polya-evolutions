import ISDE.Intertwiners.ApproximatePathLimit
import ISDE.Intertwiners.OrbitalCubicPathConvergence
import ISDE.Intertwiners.SignedOrbitalGenerator
import ISDE.Intertwiners.SignedBoundaryLinkEscape
import ISDE.Intertwiners.SignedFiniteLinkEscape
import ISDE.Intertwiners.WeakKernelLimit
import ISDE.Theorem1_3Reduction

/-! The signed process-convergence construction of §5, from the actual
finite Feller, intertwining and generator inputs. -/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped NNReal Topology ZeroAtInfty ProbabilityTheory

namespace ISDE

open OrbitalBeta OrbitalBeta.Draft OrbitalBeta.Foundations

/-- The continuous-map form of (40), on the same finite row as the links. -/
noncomputable def embedOrbitalRowMap (n : ℕ) : C(Row (n + 1), Omega) :=
  ⟨embedOrbitalRow n, continuous_embedOrbitalRow n⟩

/-- The exact pure signed corner rows approximate their boundary state.
This uses almost-sure Orbital Beta recovery, with all delta coordinates. -/
theorem tendsto_map_boundaryDACorner_embedOrbitalRow (ω : Omega) :
    Tendsto (fun n => ((boundaryDACorner n ω).toProbabilityMeasure).map (embedOrbitalRowMap n))
      atTop (𝓝 (diracProba ω)) := by
  let μ := (unitaryOrbitalBoundary.pure ω : Measure Array)
  let X (n : ℕ) (a : Array) := embedOrbitalRow n (a n)
  have hX (n : ℕ) : Measurable (X n) :=
    (continuous_embedOrbitalRow n).measurable.comp (measurable_pi_apply n)
  have hAE : ∀ᵐ a ∂μ, Tendsto (fun n => X n a) atTop (𝓝 ω) := by
    filter_upwards [unitaryOrbitalBoundary.recovery.choose_spec.2.1 ω] with a ha
    exact (tendsto_rowBoundary_of_ovLimit ha).congr (rowBoundary_eq_embedOrbitalRow a)
  have hMap (n : ℕ) : (((boundaryDACorner n ω).toProbabilityMeasure).map
      (embedOrbitalRowMap n)).toMeasure = μ.map (X n) := by
    rw [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure, boundaryDACorner_apply]
    change (μ.map (fun a : Array => a n)).map (embedOrbitalRowMap n) = μ.map (X n)
    rw [Measure.map_map (embedOrbitalRowMap n).continuous.measurable (measurable_pi_apply n)]
    rfl
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  simp_rw [hMap]
  have he (n : ℕ) : (∫ x, f x ∂μ.map (X n)) = ∫ a, f (X n a) ∂μ :=
    integral_map (hX n).aemeasurable f.continuous.measurable.aestronglyMeasurable
  simp_rw [he]
  have hh := tendsto_integral_filter_of_dominated_convergence
    (μ := μ) (f := fun _ => f ω) (fun _ => ‖f‖)
    (Eventually.of_forall fun n => (f.continuous.measurable.comp (hX n)).aestronglyMeasurable)
    (Eventually.of_forall fun n => Eventually.of_forall fun a => f.norm_coe_le_norm (X n a))
    (integrable_const _)
    (hAE.mono fun a ha => (f.continuous.tendsto ω).comp ha)
  simpa [diracProba, integral_dirac, f.continuous.measurable.stronglyMeasurable] using hh

variable (Pn : ∀ n, MarkovSemigroup (Row (n + 1)))
  (hP : ∀ n t, dixonAnderson (.finite Approximation.thetaOne) n ∘ₖ (Pn (n + 1)).kernel t =
    (Pn n).kernel t ∘ₖ dixonAnderson (.finite Approximation.thetaOne) n)
  (Fn : ∀ n, IsFeller (Pn n)) (Qn : ∀ n, PathFamily (Pn n))
  (C : ∀ n, Submodule ℝ C₀(Row (n + 1), ℝ))
  (hC : ∀ n, IsGeneratorCore (Fn n).operator (C n))

local notation "P∞" => signedBoundarySemigroup Pn hP
local notation "F∞" => signedBoundarySemigroup_isFeller Pn hP preservesC0_boundaryDACorner Fn
local notation "e" => embedOrbitalRowMap
local notation "π" => pullbackOrbitalRowCLM

include hC in
private theorem signed_uniformSemigroupApproximation : UniformSemigroupApproximation F∞ Fn π :=
  fun f T _ hε => eventually_uniform_signed_semigroup_of_finite_core Pn hP preservesC0_boundaryDACorner
    preservesC0_signedDALink Fn C hC f T hε

private noncomputable def signedBoundaryApproxPathKernel (n : ℕ) : Kernel Omega (Path Omega) :=
  ((Qn n).kernel ∘ₖ boundaryDACorner n).map (embeddedPath (e n))

private instance signedBoundaryApproxPathKernel_isMarkov (n : ℕ) :
    IsMarkovKernel (signedBoundaryApproxPathKernel Pn Qn n) := by
  let _ := (Qn n).markov
  unfold signedBoundaryApproxPathKernel
  exact Kernel.IsMarkovKernel.map _ (continuous_embeddedPath (e n)).measurable

private theorem signedBoundaryApproxPathKernel_apply (n : ℕ) (ω : Omega) :
    signedBoundaryApproxPathKernel Pn Qn n ω =
      (embeddedFinitePathLaw Qn e (fun k => (boundaryDACorner k ω).toProbabilityMeasure) n).toMeasure := by
  rw [signedBoundaryApproxPathKernel, Kernel.map_apply _ (continuous_embeddedPath (e n)).measurable]
  rw [Kernel.comp_apply]
  rfl

include hC in
private theorem exists_signedBoundaryPointPath (ω : Omega) :
    ∃ μ : ProbabilityMeasure (Path Omega),
      Tendsto (fun n => (signedBoundaryApproxPathKernel Pn Qn n ω).toProbabilityMeasure) atTop (𝓝 μ) ∧
      timeLaw μ 0 = diracProba ω ∧ MarkovOnPathPast P∞ μ.toMeasure := by
  obtain ⟨μ, hμ, h0, hM⟩ := exists_embeddedFinitePathLimit_of_semigroupApproximation
    F∞ Fn Qn e π (fun n f x => rfl) (signed_uniformSemigroupApproximation Pn hP Fn C hC)
    (fun n => (boundaryDACorner n ω).toProbabilityMeasure) (tendsto_map_boundaryDACorner_embedOrbitalRow ω)
  refine ⟨μ, hμ.congr (fun n => ?_), h0, hM⟩
  apply ProbabilityMeasure.toMeasure_injective
  rw [Measure.coe_toProbabilityMeasure, signedBoundaryApproxPathKernel_apply]

private noncomputable def signedBoundaryPointPath (ω : Omega) : ProbabilityMeasure (Path Omega) :=
  Classical.choose (exists_signedBoundaryPointPath Pn hP Fn Qn C hC ω)

private theorem signedBoundaryPointPath_spec (ω : Omega) :
    Tendsto (fun n => (signedBoundaryApproxPathKernel Pn Qn n ω).toProbabilityMeasure) atTop
      (𝓝 (signedBoundaryPointPath Pn hP Fn Qn C hC ω)) ∧
    timeLaw (signedBoundaryPointPath Pn hP Fn Qn C hC ω) 0 = diracProba ω ∧
    MarkovOnPathPast P∞ (signedBoundaryPointPath Pn hP Fn Qn C hC ω).toMeasure :=
  Classical.choose_spec (exists_signedBoundaryPointPath Pn hP Fn Qn C hC ω)

private noncomputable def signedBoundaryPathKernel : Kernel Omega (Path Omega) :=
  let _ := polishSpace_path Omega
  weakKernelLimit (signedBoundaryApproxPathKernel Pn Qn)
    (signedBoundaryApproxPathKernel_isMarkov Pn Qn)
    (signedBoundaryPointPath Pn hP Fn Qn C hC)
    (fun ω => (signedBoundaryPointPath_spec Pn hP Fn Qn C hC ω).1)

private instance signedBoundaryPathKernel_isMarkov :
    IsMarkovKernel (signedBoundaryPathKernel Pn hP Fn Qn C hC) :=
  ⟨fun ω => (signedBoundaryPointPath Pn hP Fn Qn C hC ω).property⟩

private theorem signedBoundaryPathKernel_apply (ω : Omega) :
    signedBoundaryPathKernel Pn hP Fn Qn C hC ω =
      (signedBoundaryPointPath Pn hP Fn Qn C hC ω).toMeasure := rfl

/-- The canonical continuous strong Markov realization of the signed
boundary semigroup, from the finite graph cores. -/
noncomputable def signedOrbitalBoundaryPathFamily : PathFamily P∞ where
  kernel := signedBoundaryPathKernel Pn hP Fn Qn C hC
  markov := inferInstance
  starts ω := congrArg ProbabilityMeasure.toMeasure
    (signedBoundaryPointPath_spec Pn hP Fn Qn C hC ω).2.1
  strongMarkov ν := by
    have h := MarkovOnPathPast.mix (signedBoundaryPathKernel Pn hP Fn Qn C hC)
      ν.toMeasure fun ω => (signedBoundaryPointPath_spec Pn hP Fn Qn C hC ω).2.2
    exact h.strongMarkov F∞.continuous_integral_bounded_continuous

local notation "Q∞" => signedOrbitalBoundaryPathFamily Pn hP Fn Qn C hC

/-- The signed continuous-path limit for every weakly convergent sequence
of embedded initial probability laws. -/
theorem tendsto_signedEmbeddedFinitePathLaw (ν : ∀ n, ProbabilityMeasure (Row (n+1)))
    {m : ProbabilityMeasure Omega}
    (hm : Tendsto (fun n => (ν n).map (e n)) atTop (𝓝 m)) :
    Tendsto (embeddedFinitePathLaw Qn e ν) atTop (𝓝 (pathLaw Q∞ m)) := by
  obtain ⟨μ, hμ, h0, hM⟩ := exists_embeddedFinitePathLimit_of_semigroupApproximation
    F∞ Fn Qn e π (fun _ _ _ => rfl) (signed_uniformSemigroupApproximation Pn hP Fn C hC) ν hm
  have hQ := (Q∞.strongMarkov m).markovOnPathPast F∞
  have he : μ = pathLaw Q∞ m := pathProbability_eq_of_markovOnPathPast F∞ hM hQ
    (h0.trans (timeLaw_zero_of_pathLaw Q∞ m).symm)
  rw [← he]
  exact hμ

/-- The point-start convergence and the literal two-sided cubic coupling
in Theorem 5.3, given the finite signed dynamics and core inputs. -/
theorem tendsto_signedEmbeddedPointLaws_and_cubicCoupling
    (ω : Omega) (x : ∀ n, Row (n+1)) (hx : Tendsto (fun n => embedOrbitalRow n (x n)) atTop (𝓝 ω)) :
    let ν := fun n => (pointLaw (Qn n) (x n)).map (embeddedPath (e n))
    let μ := pointLaw Q∞ ω
    Tendsto ν atTop (𝓝 μ) ∧ ∃ c : ProbabilityMeasure ((ℕ → Path Omega) × Path Omega),
      (∀ n, c.map (fun p => p.1 n) = ν n) ∧ c.map Prod.snd = μ ∧
      ∀ᵐ p ∂c.toMeasure, ∀ T : Time,
        Tendsto (fun n => sSup ((fun t => orbitalCubicDistance (p.1 n t) (p.2 t)) '' Icc 0 T))
          atTop (𝓝 0) := by
  have hStart : Tendsto (fun n => (diracProba (x n)).map (e n)) atTop (𝓝 (diracProba ω)) := by
    have he (n : ℕ) : (diracProba (x n)).map (e n) = diracProba (e n (x n)) :=
      diracProba_map_of_measurable _ (e n).continuous.measurable _
    have ht : Tendsto (fun n => e n (x n)) atTop (𝓝 ω) := hx
    simpa only [he, Function.comp_def] using (continuous_diracProba.tendsto ω).comp ht
  have h := tendsto_signedEmbeddedFinitePathLaw Pn hP Fn Qn C hC _ hStart
  have hDirac {S : Type} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
      [MetrizableSpace S] [SecondCountableTopology S] {P : MarkovSemigroup S}
      (Q : PathFamily P) (a : S) : pathLaw Q (diracProba a) = pointLaw Q a := by
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.dirac_bind Q.kernel.measurable a
  change Tendsto (fun n => (pathLaw (Qn n) (diracProba (x n))).map (embeddedPath (e n)))
    atTop (𝓝 (pathLaw Q∞ (diracProba ω))) at h
  have hFin (n : ℕ) : pathLaw (Qn n) (diracProba (x n)) = pointLaw (Qn n) (x n) :=
    hDirac (Qn n) (x n)
  have hLim : pathLaw Q∞ (diracProba ω) = pointLaw Q∞ ω := hDirac Q∞ ω
  have hc : Tendsto (fun n => (pointLaw (Qn n) (x n)).map (embeddedPath (e n)))
      atTop (𝓝 (pointLaw Q∞ ω)) := by
    rw [← hLim]
    exact h.congr (fun n => congrArg (fun p => p.map (embeddedPath (e n))) (hFin n))
  exact ⟨hc, exists_coupling_orbitalCubicDistance_of_weak_tendsto _ _ hc⟩

end ISDE
