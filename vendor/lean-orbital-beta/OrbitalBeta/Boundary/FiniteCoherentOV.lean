module

public import OrbitalBeta.Boundary.ConditionalBottomLaw
public import OrbitalBeta.Foundations.RandomWeakConvergence
public import OrbitalBeta.Draft.Consumer

/-! Almost-sure O-V recovery for every finite-positive coherent array law.
The mixing law here is the law of the recovered parameter; no pure-family
existence, classification or prescribed-mixture decomposition is assumed. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BoundedContinuousFunction
namespace OrbitalBeta
open Draft Foundations

/-- The actual bottom orbital laws converge almost surely to the regular
conditional bottom distribution given the raw intersection tail sigma algebra. -/
theorem coherent_bottomLaw_ae_tendsto_conditional (θ : Theta) (M : Draft.Law)
    (hM : Coherent (dixonAnderson θ) M) :
    ∀ᵐ a ∂(M : Measure Draft.Array),
      Tendsto (fun n => (finiteBottomKernel θ n (a n)).toProbabilityMeasure)
        atTop (𝓝 (tailConditionalBottomLaw M a)) := by
  apply ae_tendsto_probabilityMeasure_random_of_forall_integral_separable
  intro f
  simpa only [Measure.coe_toProbabilityMeasure] using
    coherent_bottomIntegral_ae_tendsto_conditional θ M hM f

/-- The O-V conditions hold almost surely for every finite-positive coherent
law, using the all-rank bottom identity and scalar convergence necessity. -/
theorem coherent_finite_ae_hasOVLimit (t : PositiveTheta) (M : Draft.Law)
    (hM : Coherent (dixonAnderson (.finite t)) M) :
    ∀ᵐ a ∂(M : Measure Draft.Array), HasOVLimit a := by
  filter_upwards [coherent_bottomLaw_ae_tendsto_conditional (.finite t) M hM] with a ha
  simp only [finiteBottomKernel_dirichlet] at ha
  obtain ⟨ω, hω, _⟩ := exists_ovLimit_of_weightedTraceLaw_convergence t a
    (tailConditionalBottomLaw M a) ha
  exact ⟨ω, hω⟩

/-- The same deterministic measurable extractor works for every coherent law. -/
theorem coherent_finite_ae_ovBoundary (t : PositiveTheta) (M : Draft.Law)
    (hM : Coherent (dixonAnderson (.finite t)) M) :
    ∀ᵐ a ∂(M : Measure Draft.Array), OVLimit a (ovBoundary a) := by
  filter_upwards [coherent_finite_ae_hasOVLimit t M hM] with a ha
  obtain ⟨ω, hω⟩ := ha
  rwa [ovBoundary_eq_of_ovLimit hω]



theorem almostSureOV : Draft.AlmostSureOVExport := by
  intro t K hK M hM
  have hKeq : K = dixonAnderson (.finite t) :=
    isDixonAnderson_unique hK (dixonAnderson_spec (.finite t))
  subst K
  refine ⟨(Measure.map ovBoundary (M : Measure Draft.Array)).toProbabilityMeasure,
    ovBoundary, measurable_ovBoundary, ?_, coherent_finite_ae_ovBoundary t M hM⟩
  exact (Measure.coe_toProbabilityMeasure _).symm

end OrbitalBeta
