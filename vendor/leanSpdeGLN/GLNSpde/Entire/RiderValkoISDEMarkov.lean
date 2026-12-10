import GLNSpde.Entire.RiderValkoISDESPDE
import GLNSpde.Entire.HuaPickrellISDEPathLimit

/-! The actual RV canonical dynamics, using the checked generic native
Markov adapter and the two exact state homeomorphisms. -/

noncomputable section
open Filter Set MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology

namespace GLNSpde
open Draft

theorem riderValkoISDEEnhancedPointLaw_startsAt (ν : ℝ) (v : UpsilonPlus) :
    startsAt (riderValkoISDEEnhancedPointLaw ν v) v := by
  let Q := ISDE.pointLaw (riderValkoISDENativePathFamily ν) (positiveISDEOmegaHomeomorph v)
  have h0 : (Q : Measure (Path ISDE.OmegaPlus)).map (fun p => p 0) =
      Measure.dirac (positiveISDEOmegaHomeomorph v) :=
    (riderValkoISDENativePathFamily ν).starts (positiveISDEOmegaHomeomorph v)
  have ha : ∀ᵐ p ∂(Q : Measure (Path ISDE.OmegaPlus)), p 0 = positiveISDEOmegaHomeomorph v := by
    have hh : ∀ᵐ w ∂(Q : Measure (Path ISDE.OmegaPlus)).map (fun p => p 0),
        w = positiveISDEOmegaHomeomorph v := by rw [h0]; simp
    exact (ae_map_iff (ContinuousMap.measurable_eval 0).aemeasurable
      (measurableSet_eq_fun measurable_id measurable_const)).mp hh
  change ∀ᵐ p ∂(Q : Measure (Path ISDE.OmegaPlus)).map positiveISDEPathHomeomorph.symm, p 0 = v
  have hSet : MeasurableSet {p : Path UpsilonPlus | p 0 = v} :=
    (isClosed_eq (continuous_eval_const 0) (continuous_const (y := v))).measurableSet
  rw [ae_map_iff positiveISDEPathHomeomorph.symm.measurable.aemeasurable hSet]
  filter_upwards [ha] with p hp
  change positiveISDEOmegaHomeomorph.symm (p 0) = v
  rw [hp,Homeomorph.symm_apply_apply]

theorem riderValkoISDEEntirePointLaw_startsAt (ν : ℝ) (v : UpsilonPlus) :
    startsAt (riderValkoISDEEntirePointLaw ν v) (positiveCanonicalHomeomorph v) := by
  change ∀ᵐ p ∂(riderValkoISDEEnhancedPointLaw ν v : Measure (Path UpsilonPlus)).map
    positiveCanonicalPathHomeomorph, p 0 = positiveCanonicalHomeomorph v
  have hSet : MeasurableSet {p : Path LPPlus | p 0 = positiveCanonicalHomeomorph v} :=
    (isClosed_eq (continuous_eval_const 0) (continuous_const (y := positiveCanonicalHomeomorph v))).measurableSet
  rw [ae_map_iff positiveCanonicalPathHomeomorph.measurable.aemeasurable hSet]
  filter_upwards [riderValkoISDEEnhancedPointLaw_startsAt ν v] with p hp
  change positiveCanonicalHomeomorph (p 0) = positiveCanonicalHomeomorph v
  rw [hp]

private theorem riderValkoISDEPointLaw_markov (ν : ℝ) (a : ISDE.OmegaPlus) :
    isMarkovLaw (ISDE.inverseLaguerreBoundarySemigroup ν).kernel
      (ISDE.pointLaw (riderValkoISDENativePathFamily ν) a) := by
  let Q := riderValkoISDENativePathFamily ν
  have hpoint : ISDE.pathLaw Q (diracProba a) = ISDE.pointLaw Q a := by
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.dirac_bind Q.kernel.measurable a
  apply isMarkovLaw_of_isdeMarkovOnPathPast
  change ISDE.MarkovOnPathPast _ (ISDE.pointLaw Q a).toMeasure
  rw [← hpoint]
  exact (Q.strongMarkov (diracProba a)).markovOnPathPast (ISDE.isFeller_inverseLaguerreBoundarySemigroup ν)

/-- The same actual transition kernel for every entire-function initial state. -/
def riderValkoISDEEntireKernel (ν : ℝ) (t : Time) : Kernel LPPlus LPPlus :=
  transportKernel positiveCanonicalHomeomorph
    (transportKernel positiveISDEOmegaHomeomorph.symm ((ISDE.inverseLaguerreBoundarySemigroup ν).kernel t))

theorem riderValkoISDEEntireKernel_markov (ν : ℝ) (t : Time) :
    IsMarkovKernel (riderValkoISDEEntireKernel ν t) := by
  let := (ISDE.inverseLaguerreBoundarySemigroup ν).markov t
  let := isMarkovKernel_transportKernel positiveISDEOmegaHomeomorph.symm
    ((ISDE.inverseLaguerreBoundarySemigroup ν).kernel t)
  exact isMarkovKernel_transportKernel positiveCanonicalHomeomorph _

def riderValkoISDEEntireFamily (ν : ℝ) (f : LPPlus) : PathLaw LPPlus :=
  riderValkoISDEEntirePointLaw ν (positiveCanonicalHomeomorph.symm f)

theorem riderValkoISDEEntireFamily_isMarkov (ν : ℝ) (f : LPPlus) :
    isMarkovLaw (riderValkoISDEEntireKernel ν) (riderValkoISDEEntireFamily ν f) := by
  let v := positiveCanonicalHomeomorph.symm f
  have h := riderValkoISDEPointLaw_markov ν (positiveISDEOmega v)
  have h' := isMarkovLaw_map_homeomorph positiveISDEOmegaHomeomorph.symm h
  exact isMarkovLaw_map_homeomorph positiveCanonicalHomeomorph h'

 
theorem riderValkoISDEEntireFamily_solvesSPDE (ν : ℝ) (f : LPPlus) :
    solvesSPDE Subtype.val (riderValkoISDEEntireFamily ν f) (rvDrift ν) 1 :=
  riderValkoISDEEntirePointLaw_solvesSPDE ν (positiveCanonicalHomeomorph.symm f)

theorem riderValkoISDEEntireFamily_startsAt (ν : ℝ) (f : LPPlus) :
    startsAt (riderValkoISDEEntireFamily ν f) f := by
  simpa only [riderValkoISDEEntireFamily,Homeomorph.apply_symm_apply] using
    riderValkoISDEEntirePointLaw_startsAt ν (positiveCanonicalHomeomorph.symm f)

/-- Local uniform initial polynomial convergence is the exact LP+ topology. -/
theorem riderValko_initialPolynomial_tendsto_iff (f : LPPlus)
    (a : (n : ℕ) → WPlus (n+1)) :
    polynomialConverges (fun x => x.1) a f.1 ↔
      Tendsto (fun n => finiteGLPolynomial (n+1) (a n)) atTop (𝓝 f) := by
  change (∀ K : Set ℂ, IsCompact K → TendstoUniformlyOn
    (fun n => reversePolynomial (scaledRow (a n).1)) f.1.1 atTop K) ↔ _
  rw [Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff,
    Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff,
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  rfl

theorem riderValkoISDEEntireFamily_entirePathLimit (ν : ℝ) :
    entirePathLimit Subtype.val (fun x => x.1) (fun _ => riderValkoISDEFiniteLaw ν)
      (riderValkoISDEEntireFamily ν) := by
  intro f a ha
  refine ⟨fun n => finiteGLPolynomialLaw (riderValkoISDEFiniteLaw ν (a n)),
    fun n => finiteGLPolynomialLaw_graph _,?_⟩
  apply tendsto_riderValkoISDEFinitePolynomials_of_initialPolynomial ν (positiveCanonicalHomeomorph.symm f) a
  simpa only [Homeomorph.apply_symm_apply] using (riderValko_initialPolynomial_tendsto_iff f a).mp ha

/-- Native instantaneous entrance supplies the exact finite RV interior clause. -/
theorem riderValkoISDEFiniteLaw_interior (ν : ℝ) :
    finiteRiderValkoInterior (fun _ => riderValkoISDEFiniteLaw ν) := by
  intro n x
  let U : Set (ISDE.WFin (n+1)) := {y | StrictAnti y.val ∧ ∀ i, 0 < y.val i}
  have hU : IsOpen U := by
    apply IsOpen.inter
    · change IsOpen {y : ISDE.WFin (n+1) | StrictAnti y.val}
      unfold StrictAnti
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
        isOpen_iInter_of_finite fun _ =>
          isOpen_lt ((continuous_apply j).comp continuous_subtype_val) ((continuous_apply i).comp continuous_subtype_val)
    · change IsOpen {y : ISDE.WFin (n+1) | ∀ i, 0 < y.val i}
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)
  apply ISDE.Finite.ae_pathStaysIn_of_pathLaw_eq_finiteMatrixSpectralPathKernel ν x id measurable_id
    Measure.map_id hU
  filter_upwards [ISDE.Finite.ae_finiteMatrixSpectralPath_strict_positive_times ν x,
    ISDE.Finite.ae_finiteMatrixSpectralPath_positive ν x] with ω hs hp t ht
  exact ⟨hs t ht,hp t ht⟩

/-- The full canonical dynamic part of Theorem1.6, with no equilibrium input. -/
theorem riderValkoISDEEntireFamily_dynamics (ν : ℝ) :
    entirePathLimit Subtype.val (fun x => x.1) (fun _ => riderValkoISDEFiniteLaw ν)
      (riderValkoISDEEntireFamily ν) ∧
    ∃ K : Time → Kernel LPPlus LPPlus, (∀ t, IsMarkovKernel (K t)) ∧
      ∀ f, startsAt (riderValkoISDEEntireFamily ν f) f ∧
        isMarkovLaw K (riderValkoISDEEntireFamily ν f) ∧
        solvesSPDE Subtype.val (riderValkoISDEEntireFamily ν f) (rvDrift ν) 1 :=
  ⟨riderValkoISDEEntireFamily_entirePathLimit ν,riderValkoISDEEntireKernel ν,
    riderValkoISDEEntireKernel_markov ν,fun f => ⟨riderValkoISDEEntireFamily_startsAt ν f,
      riderValkoISDEEntireFamily_isMarkov ν f,riderValkoISDEEntireFamily_solvesSPDE ν f⟩⟩

end GLNSpde
