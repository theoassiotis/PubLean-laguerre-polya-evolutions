import GLNSpde.Entire.HuaPickrellISDESPDE
import GLNSpde.Stochastic.HomeomorphMarkov
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Topology.UniformSpace.CompactConvergence





noncomputable section

open Filter Set MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde
open Draft

/-- The actual Cauchy entire path family, indexed by its initial entire
function rather than its equivalent enhanced signed state. -/
def huaPickrellISDEEntireFamily (s : ℂ) : PathFamily (LP (1/2)) :=
  fun f => huaPickrellISDEEntirePointLaw s (signedCanonicalHomeomorph.symm f)

/-- Local uniform convergence of initial reverse characteristic
polynomials is exactly convergence in the inherited LP topology. -/
theorem huaPickrell_initialPolynomial_tendsto_iff (f : LP (1/2))
    (a : (n : ℕ) → W (n+1)) :
    polynomialConverges (fun x => x.1) a f.1 ↔
      Tendsto (fun n => finiteSignedPolynomial (n+1) (a n)) atTop (𝓝 f) := by
  change (∀ K : Set ℂ, IsCompact K → TendstoUniformlyOn
    (fun n => reversePolynomial (scaledRow (a n).1)) f.1.1 atTop K) ↔ _
  rw [Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff,
    Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff,
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  rfl

/-- The literal finite reverse-polynomial path laws converge to the
actual canonical Cauchy entire law whenever their initial polynomials
converge locally uniformly. Paths carry the compact-open topology. -/
theorem tendsto_huaPickrellISDEPolynomialPaths (s : ℂ) (f : LP (1/2))
    (a : (n : ℕ) → W (n+1))
    (ha : polynomialConverges (fun x => x.1) a f.1) :
    Tendsto (fun n => finiteSignedPolynomialLaw (huaPickrellISDEFinitePointLaw s n (a n)))
      atTop (𝓝 (huaPickrellISDEEntireFamily s f)) := by
  let v := signedCanonicalHomeomorph.symm f
  have hp : Tendsto (fun n => finiteSignedPolynomial (n+1) (a n))
      atTop (𝓝 (signedCanonicalHomeomorph v)) := by
    simpa only [v, Homeomorph.apply_symm_apply] using
      (huaPickrell_initialPolynomial_tendsto_iff f a).mp ha
  have he := (finiteSignedPolynomial_tendsto_iff_enhanced a v).mp hp
  have hv : Tendsto (fun n => finiteSignedState (a n)) atTop (𝓝 v) := by
    rw [Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff]
    simpa only [Function.comp_def, finiteSignedState_data] using he
  exact (finiteSignedPolynomialLaw_tendsto_iff_enhanced
    (fun n => huaPickrellISDEFinitePointLaw s n (a n))
    (fun n => finiteSignedEnhancedLaw (huaPickrellISDEFinitePointLaw s n (a n)))
    (huaPickrellISDEEnhancedPointLaw s v)
    (fun n => finiteSignedEnhancedLaw_graph _)).mpr
      (tendsto_huaPickrellISDEEnhancedPointPaths s a v hv)

/-- The exact source-facing path-limit component of Theorem 1.6 for the
actual finite and limiting Cauchy processes. -/
theorem huaPickrellISDEEntireFamily_entirePathLimit (s : ℂ) :
    entirePathLimit Subtype.val (fun x => x.1) (huaPickrellISDEFinitePointLaw s)
      (huaPickrellISDEEntireFamily s) := by
  intro f a ha
  exact ⟨fun n => finiteSignedPolynomialLaw (huaPickrellISDEFinitePointLaw s n (a n)),
    fun n => finiteSignedPolynomialLaw_graph _, tendsto_huaPickrellISDEPolynomialPaths s f a ha⟩

theorem huaPickrellISDEEntireFamily_startsAt (s : ℂ) (f : LP (1/2)) :
    startsAt (huaPickrellISDEEntireFamily s f) f := by
  simpa only [huaPickrellISDEEntireFamily, Homeomorph.apply_symm_apply] using
    huaPickrellISDEEntirePointLaw_startsAt s (signedCanonicalHomeomorph.symm f)

theorem huaPickrellISDEEntireFamily_solvesSPDE (s : ℂ) (f : LP (1/2)) :
    solvesSPDE Subtype.val (huaPickrellISDEEntireFamily s f) (hpDrift s) 2 :=
  huaPickrellISDEEntirePointLaw_solvesSPDE s (signedCanonicalHomeomorph.symm f)

private theorem isdeMarkovPast_eq {S : Type} [TopologicalSpace S] [MeasurableSpace S]
    [BorelSpace S] [MetrizableSpace S] [SecondCountableTopology S] (s : Time) :
    ISDE.pathFiltration (E := S) s = Draft.pathFiltration (S := S) s := by
  change (⨆ j, ⨆ _ : j ≤ s, MeasurableSpace.comap (fun p : Path S => p j) inferInstance) =
    ⨆ j : Iic s, MeasurableSpace.comap (fun p : Path S => p j.val) inferInstance
  apply le_antisymm
  · refine iSup₂_le fun j hj => ?_
    exact le_iSup (fun r : Iic s => MeasurableSpace.comap (fun p : Path S => p r.val) inferInstance) ⟨j, hj⟩
  · refine iSup_le fun j => ?_
    exact le_iSup_of_le j.val (le_iSup (fun _ : j.val ≤ s =>
      MeasurableSpace.comap (fun p : Path S => p j.val) inferInstance) j.property)

/-- The ISDE past-event transition measure identity gives the receiving
conditional-expectation identity for all bounded Borel observations. -/
theorem isMarkovLaw_of_isdeMarkovOnPathPast {S : Type} [TopologicalSpace S] [MeasurableSpace S]
    [BorelSpace S] [MetrizableSpace S] [SecondCountableTopology S]
    {P : ISDE.MarkovSemigroup S} {μ : PathLaw S}
    (h : ISDE.MarkovOnPathPast P (μ : Measure (Path S))) : isMarkovLaw P.kernel μ := by
  intro s t f hf hbound
  obtain ⟨C, hC⟩ := hbound
  let := P.markov t
  let κ := (P.kernel t).comap (fun p : Path S => p s) (ContinuousMap.measurable_eval s)
  let Q : Measure (Path S) := μ
  let G (p : Path S) := ∫ y, f y ∂P.kernel t (p s)
  have hGa : StronglyMeasurable[Draft.pathFiltration s] G :=
    (hf.stronglyMeasurable.integral_kernel (κ := P.kernel t)).comp_measurable
      (pathFiltration_measurable_eval s s le_rfl)
  have hGi : Integrable G Q := (integrable_const C).mono'
    (hGa.mono (Draft.pathFiltration.le s)).aestronglyMeasurable (ae_of_all _ fun p => by
      exact (norm_integral_le_of_norm_le_const (ae_of_all _ hC)).trans_eq (by simp))
  have hI : Integrable (fun p : Path S => f (p (s+t))) Q := (integrable_const C).mono'
    (hf.comp (ContinuousMap.measurable_eval _)).aestronglyMeasurable
    (ae_of_all _ fun p => hC (p (s+t)))
  apply (ae_eq_condExp_of_forall_setIntegral_eq (Draft.pathFiltration.le s) hI
    (fun _ _ _ => hGi.integrableOn) _ hGa.aestronglyMeasurable).symm
  intro A hA _
  have hA' : MeasurableSet[ISDE.pathFiltration s] A := by
    rw [isdeMarkovPast_eq]
    exact hA
  have hm : (Q.restrict A).map (fun p => p (s+t)) = κ ∘ₘ Q.restrict A := by
    rw [h s t A hA']
    exact Measure.bind_map (ContinuousMap.measurable_eval s).aemeasurable (P.kernel t).aemeasurable
  have hi : Integrable f (κ ∘ₘ Q.restrict A) :=
    (integrable_const C).mono' hf.aestronglyMeasurable (ae_of_all _ hC)
  calc
    _ = ∫ y, f y ∂(κ ∘ₘ Q.restrict A) := by
      rw [Measure.comp_eq_comp_const_apply] at hi ⊢
      exact (Kernel.integral_comp hi).symm
    _ = ∫ y, f y ∂(Q.restrict A).map (fun p => p (s+t)) := by rw [hm]
    _ = _ := integral_map (ContinuousMap.measurable_eval (s+t)).aemeasurable hf.aestronglyMeasurable

private theorem huaPickrellISDEPointLaw_markov (s : ℂ) (x : OrbitalBeta.Draft.Omega) :
    isMarkovLaw (ISDE.huaPickrellBoundarySemigroup s).kernel
      (ISDE.pointLaw (ISDE.huaPickrellCanonicalBoundaryPathFamily s) x) := by
  let Q := ISDE.huaPickrellCanonicalBoundaryPathFamily s
  have hpoint : ISDE.pathLaw Q (diracProba x) = ISDE.pointLaw Q x := by
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.dirac_bind Q.kernel.measurable x
  apply isMarkovLaw_of_isdeMarkovOnPathPast
  change ISDE.MarkovOnPathPast _ (ISDE.pointLaw Q x).toMeasure
  rw [← hpoint]
  exact (Q.strongMarkov (diracProba x)).markovOnPathPast (ISDE.huaPickrellBoundary_isFeller s)

/-- Transition kernel on the entire functions obtained by the actual signed
state and canonical-product homeomorphisms. -/
def huaPickrellISDEEntireKernel (s : ℂ) (t : Time) : Kernel (LP (1/2)) (LP (1/2)) :=
  transportKernel signedCanonicalHomeomorph
    (transportKernel signedISDEOmegaHomeomorph.symm ((ISDE.huaPickrellBoundarySemigroup s).kernel t))

theorem huaPickrellISDEEntireKernel_markov (s : ℂ) (t : Time) :
    IsMarkovKernel (huaPickrellISDEEntireKernel s t) := by
  let := (ISDE.huaPickrellBoundarySemigroup s).markov t
  let := isMarkovKernel_transportKernel signedISDEOmegaHomeomorph.symm
    ((ISDE.huaPickrellBoundarySemigroup s).kernel t)
  exact isMarkovKernel_transportKernel signedCanonicalHomeomorph _

/-- The actual entire path law has the same transition kernel for every
initial entire function in its own raw canonical filtration. -/
theorem huaPickrellISDEEntireFamily_isMarkov (s : ℂ) (f : LP (1/2)) :
    isMarkovLaw (huaPickrellISDEEntireKernel s) (huaPickrellISDEEntireFamily s f) := by
  let v := signedCanonicalHomeomorph.symm f
  have h := huaPickrellISDEPointLaw_markov s (signedISDEOmegaHomeomorph v)
  have h' := isMarkovLaw_map_homeomorph signedISDEOmegaHomeomorph.symm h
  have h'' := isMarkovLaw_map_homeomorph signedCanonicalHomeomorph h'
  exact h''

/-- Every actual finite Cauchy point law enters the strict chamber at all
positive times on one event, including from tied initial rows. -/
theorem huaPickrellISDEFinitePointLaw_interior (s : ℂ) :
    finiteCauchyInterior (huaPickrellISDEFinitePointLaw s) := by
  intro n a
  change ∀ᵐ p ∂ISDE.huaPickrellFinitePathKernel s n (signedISDERowHomeomorph (n+1) a),
    ∀ t : Time, 0 < t → StrictAnti (p t).1
  exact ISDE.ae_strictAnti_huaPickrellFinitePathKernel s (signedISDERowHomeomorph (n+1) a)

/-- Entire path convergence, initial values, Markov property and the
limiting SPDE in the dynamical Cauchy conclusions of Theorem 1.6. -/
theorem huaPickrellISDEEntireFamily_dynamics (s : ℂ) :
    entirePathLimit Subtype.val (fun x => x.1) (huaPickrellISDEFinitePointLaw s)
      (huaPickrellISDEEntireFamily s) ∧
    ∃ K : Time → Kernel (LP (1/2)) (LP (1/2)), (∀ t, IsMarkovKernel (K t)) ∧
      ∀ f, startsAt (huaPickrellISDEEntireFamily s f) f ∧
        isMarkovLaw K (huaPickrellISDEEntireFamily s f) ∧
        solvesSPDE Subtype.val (huaPickrellISDEEntireFamily s f) (hpDrift s) 2 :=
  ⟨huaPickrellISDEEntireFamily_entirePathLimit s,
    huaPickrellISDEEntireKernel s, huaPickrellISDEEntireKernel_markov s,
    fun f => ⟨huaPickrellISDEEntireFamily_startsAt s f, huaPickrellISDEEntireFamily_isMarkov s f,
      huaPickrellISDEEntireFamily_solvesSPDE s f⟩⟩

end GLNSpde
