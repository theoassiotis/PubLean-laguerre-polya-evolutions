module

public import HuaPickrell.Prerequisites
public import HuaPickrell.BoundaryTopology
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.Normed.Group.Submodule
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

/-! The probability-theoretic part of the boundary lifting argument in §2. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ProbabilityTheory Topology ZeroAtInfty CompactlySupported

namespace HuaPickrell

namespace BoundaryLift

/-- The finite marginals of a boundary probability. -/
noncomputable def projections (links : BoundaryLinks)
    (hlinks : ∀ k, IsMarkovKernel (links k))
    (μ : ProbabilityMeasure Boundary) : LevelLaws := fun k => by
  let := hlinks k
  exact ⟨(links k) ∘ₘ (μ : Measure Boundary), inferInstance⟩

theorem projections_coherent {K : AdjacentLinks} {links : BoundaryLinks}
    (h : HasFellerBoundary K links) (μ : ProbabilityMeasure Boundary) :
    Coherent K (projections links (fun k => (h.2.1 k).1) μ) := by
  intro k
  change (K k) ∘ₘ ((links (k + 1)) ∘ₘ (μ : Measure Boundary)) =
    (links k) ∘ₘ (μ : Measure Boundary)
  rw [Measure.comp_assoc, h.2.2.1 k]

/-- The classification assumption separates boundary probabilities by their projections. -/
theorem probability_ext {K : AdjacentLinks} {links : BoundaryLinks}
    (h : HasFellerBoundary K links) {μ ν : ProbabilityMeasure Boundary}
    (hmarg : ∀ k, (links k) ∘ₘ (μ : Measure Boundary) =
      (links k) ∘ₘ (ν : Measure Boundary)) : μ = ν := by
  obtain ⟨ρ, _, hρ⟩ := h.2.2.2 _ (projections_coherent h μ)
  have hμ : ProjectsTo links μ (projections links (fun k => (h.2.1 k).1) μ) :=
    fun _ => rfl
  have hν : ProjectsTo links ν (projections links (fun k => (h.2.1 k).1) μ) :=
    fun k => (hmarg k).symm
  exact (hρ μ hμ).trans (hρ ν hν).symm

/-- Evolution of a coherent system at every finite level. -/
noncomputable def evolve (P : FiniteFamily) (t : Time) (ν : LevelLaws) : LevelLaws :=
  fun k => by
    let := (P k).isMarkov t
    exact ⟨((P k).kernel t) ∘ₘ (ν k : Measure (Chamber (k + 1))), inferInstance⟩

theorem evolve_coherent {K : AdjacentLinks} {P : FiniteFamily}
    (hP : FiniteCompatible K P) {ν : LevelLaws} (hν : Coherent K ν) (t : Time) :
    Coherent K (evolve P t ν) := by
  intro k
  change (K k) ∘ₘ (((P (k + 1)).kernel t) ∘ₘ
    (ν (k + 1) : Measure (Chamber (k + 2)))) =
    ((P k).kernel t) ∘ₘ (ν k : Measure (Chamber (k + 1)))
  rw [Measure.comp_assoc, hP k t, ← Measure.comp_assoc, hν k]

/-- Each coherently evolved system has exactly one probability lift. -/
theorem existsUnique_lift_evolve {K : AdjacentLinks} {links : BoundaryLinks}
    {P : FiniteFamily} (h : HasFellerBoundary K links) (hP : FiniteCompatible K P)
    {ν : LevelLaws} (hν : Coherent K ν) (t : Time) :
    ∃! μ : ProbabilityMeasure Boundary, ProjectsTo links μ (evolve P t ν) :=
  h.2.2.2 _ (evolve_coherent hP hν t)

/-- The probability obtained by evolving the finite projections of a boundary law. -/
noncomputable def liftEvolution {K : AdjacentLinks} {links : BoundaryLinks}
    {P : FiniteFamily} (h : HasFellerBoundary K links) (hP : FiniteCompatible K P)
    (t : Time) (μ : ProbabilityMeasure Boundary) : ProbabilityMeasure Boundary :=
  (existsUnique_lift_evolve h hP (projections_coherent h μ) t).exists.choose

theorem liftEvolution_projects {K : AdjacentLinks} {links : BoundaryLinks}
    {P : FiniteFamily} (h : HasFellerBoundary K links) (hP : FiniteCompatible K P)
    (t : Time) (μ : ProbabilityMeasure Boundary) (k : ℕ) :
    (links k) ∘ₘ (liftEvolution h hP t μ : Measure Boundary) =
      ((P k).kernel t) ∘ₘ ((links k) ∘ₘ (μ : Measure Boundary)) :=
  (existsUnique_lift_evolve h hP (projections_coherent h μ) t).exists.choose_spec k

theorem liftEvolution_zero {K : AdjacentLinks} {links : BoundaryLinks}
    {P : FiniteFamily} (h : HasFellerBoundary K links) (hP : FiniteCompatible K P)
    (μ : ProbabilityMeasure Boundary) : liftEvolution h hP 0 μ = μ := by
  apply probability_ext h
  intro k
  rw [liftEvolution_projects, (P k).zero, Measure.id_comp]

theorem liftEvolution_add {K : AdjacentLinks} {links : BoundaryLinks}
    {P : FiniteFamily} (h : HasFellerBoundary K links) (hP : FiniteCompatible K P)
    (t u : Time) (μ : ProbabilityMeasure Boundary) :
    liftEvolution h hP (t + u) μ = liftEvolution h hP u (liftEvolution h hP t μ) := by
  apply probability_ext h
  intro k
  rw [liftEvolution_projects, liftEvolution_projects, liftEvolution_projects,
    (P k).add]
  simp only [Measure.comp_assoc, Kernel.comp_assoc]

/-- The pointwise transition probability before proving its measurability. -/
noncomputable def transitionProbability {K : AdjacentLinks} {links : BoundaryLinks}
    {P : FiniteFamily} (h : HasFellerBoundary K links) (hP : FiniteCompatible K P)
    (t : Time) (w : Boundary) : ProbabilityMeasure Boundary :=
  liftEvolution h hP t ⟨Measure.dirac w, inferInstance⟩

theorem transitionProbability_projects {K : AdjacentLinks} {links : BoundaryLinks}
    {P : FiniteFamily} (h : HasFellerBoundary K links) (hP : FiniteCompatible K P)
    (t : Time) (w : Boundary) (k : ℕ) :
    (links k) ∘ₘ (transitionProbability h hP t w : Measure Boundary) =
      (((P k).kernel t).comp (links k)) w := by
  change (links k) ∘ₘ (liftEvolution h hP t
    (⟨Measure.dirac w, inferInstance⟩ : ProbabilityMeasure Boundary) : Measure Boundary) = _
  refine (liftEvolution_projects h hP t
    (⟨Measure.dirac w, inferInstance⟩ : ProbabilityMeasure Boundary) k).trans ?_
  change ((P k).kernel t) ∘ₘ ((links k) ∘ₘ Measure.dirac w) = _
  simp only [Measure.dirac_bind (links k).measurable, Kernel.comp_apply]

/-- Projection injectivity also separates Markov kernels with arbitrary source. -/
theorem kernel_ext {X : Type*} [MeasurableSpace X]
    {K : AdjacentLinks} {links : BoundaryLinks} (h : HasFellerBoundary K links)
    {L M : Kernel X Boundary} [IsMarkovKernel L] [IsMarkovKernel M]
    (hmarg : ∀ k, (links k).comp L = (links k).comp M) : L = M := by
  ext x s hs
  have hx : (⟨L x, inferInstance⟩ : ProbabilityMeasure Boundary) =
      ⟨M x, inferInstance⟩ := by
    apply probability_ext h
    intro k
    exact congrArg (fun κ : Kernel X (Chamber (k + 1)) => κ x) (hmarg k)
  exact congrArg (fun μ : ProbabilityMeasure Boundary => (μ : Measure Boundary) s) hx

/-- Once measurability is established, semigroup identities follow solely from projections. -/
noncomputable def semigroupOfCompatibleKernels {K : AdjacentLinks} {links : BoundaryLinks}
    {P : FiniteFamily} (h : HasFellerBoundary K links)
    (q : Time → Kernel Boundary Boundary) (hq : ∀ t, IsMarkovKernel (q t))
    (hinter : ∀ k t, (links k).comp (q t) = ((P k).kernel t).comp (links k)) :
    MarkovSemigroup Boundary where
  kernel := q
  isMarkov := hq
  zero := by
    let := hq 0
    apply kernel_ext h
    intro k
    rw [hinter, (P k).zero, Kernel.id_comp, Kernel.comp_id]
  add := by
    intro t u
    let := hq (t + u)
    let := hq t
    let := hq u
    apply kernel_ext h
    intro k
    rw [hinter, (P k).add]
    simp only [← Kernel.comp_assoc, hinter]
    simp only [Kernel.comp_assoc, hinter]

theorem compatible_semigroup_unique {K : AdjacentLinks} {links : BoundaryLinks}
    {P : FiniteFamily} (h : HasFellerBoundary K links)
    {Q R : MarkovSemigroup Boundary}
    (hQ : ∀ k t, (links k).comp (Q.kernel t) = ((P k).kernel t).comp (links k))
    (hR : ∀ k t, (links k).comp (R.kernel t) = ((P k).kernel t).comp (links k)) :
    Q = R := by
  have hker : Q.kernel = R.kernel := by
    funext t
    let := Q.isMarkov t
    let := R.isMarkov t
    apply kernel_ext h
    intro k
    rw [hQ, hR]
  cases Q
  cases R
  cases hker
  rfl

theorem compatible_evolution_projects {links : BoundaryLinks} {P : FiniteFamily}
    {Q : MarkovSemigroup Boundary}
    (hQ : ∀ k t, (links k).comp (Q.kernel t) = ((P k).kernel t).comp (links k))
    (μ : ProbabilityMeasure Boundary) (t : Time) (k : ℕ) :
    (links k) ∘ₘ ((Q.kernel t) ∘ₘ (μ : Measure Boundary)) =
      ((P k).kernel t) ∘ₘ ((links k) ∘ₘ (μ : Measure Boundary)) := by
  rw [Measure.comp_assoc, hQ, ← Measure.comp_assoc]

/-- Invariance is detected at the finite levels. -/
theorem invariant_iff_projections {K : AdjacentLinks} {links : BoundaryLinks}
    {P : FiniteFamily} (h : HasFellerBoundary K links) {Q : MarkovSemigroup Boundary}
    (hQ : ∀ k t, (links k).comp (Q.kernel t) = ((P k).kernel t).comp (links k))
    (μ : ProbabilityMeasure Boundary) :
    IsInvariant Q μ ↔
      ∀ k, IsInvariant (P k) (projections links (fun j => (h.2.1 j).1) μ k) := by
  constructor
  · intro hμ k t
    change ((P k).kernel t) ∘ₘ ((links k) ∘ₘ (μ : Measure Boundary)) =
      (links k) ∘ₘ (μ : Measure Boundary)
    rw [← compatible_evolution_projects hQ, hμ t]
  · intro hμ t
    let := Q.isMarkov t
    have heq : (⟨(Q.kernel t) ∘ₘ (μ : Measure Boundary), inferInstance⟩ :
        ProbabilityMeasure Boundary) = μ := by
      apply probability_ext h
      intro k
      change (links k) ∘ₘ ((Q.kernel t) ∘ₘ (μ : Measure Boundary)) = _
      rw [compatible_evolution_projects hQ]
      exact hμ k t
    exact congrArg ProbabilityMeasure.toMeasure heq

/-- Finite uniqueness implies uniqueness of an invariant boundary law. -/
theorem invariant_unique_of_finite {K : AdjacentLinks} {links : BoundaryLinks}
    {P : FiniteFamily} (h : HasFellerBoundary K links) {Q : MarkovSemigroup Boundary}
    (hQ : ∀ k t, (links k).comp (Q.kernel t) = ((P k).kernel t).comp (links k))
    (ν : LevelLaws) (hν : ∀ k, IsUniqueInvariant (P k) (ν k))
    {μ : ProbabilityMeasure Boundary} (hμ : ProjectsTo links μ ν) :
    IsUniqueInvariant Q μ := by
  have hμinv : IsInvariant Q μ := by
    apply (invariant_iff_projections h hQ μ).2
    intro k t
    change ((P k).kernel t) ∘ₘ ((links k) ∘ₘ (μ : Measure Boundary)) =
      (links k) ∘ₘ (μ : Measure Boundary)
    rw [hμ k]
    exact (hν k).1 t
  refine ⟨hμinv, ?_⟩
  intro ρ hρ
  apply probability_ext h
  intro k
  have hρk := (invariant_iff_projections h hQ ρ).1 hρ k
  have heq := (hν k).2 _ hρk
  exact (congrArg ProbabilityMeasure.toMeasure heq).trans (hμ k).symm

/-- Intertwining and finite invariant uniqueness make the invariant laws coherent. -/
theorem invariant_laws_coherent {K : AdjacentLinks} {P : FiniteFamily}
    (hK : ∀ k, IsMarkovKernel (K k)) (hP : FiniteCompatible K P)
    (ν : LevelLaws) (hν : ∀ k, IsUniqueInvariant (P k) (ν k)) : Coherent K ν := by
  intro k
  let := hK k
  let ρ : ProbabilityMeasure (Chamber (k + 1)) :=
    ⟨(K k) ∘ₘ (ν (k + 1) : Measure (Chamber (k + 2))), inferInstance⟩
  have hρ : IsInvariant (P k) ρ := by
    intro t
    change ((P k).kernel t) ∘ₘ
      ((K k) ∘ₘ (ν (k + 1) : Measure (Chamber (k + 2)))) =
      (K k) ∘ₘ (ν (k + 1) : Measure (Chamber (k + 2)))
    rw [Measure.comp_assoc, ← hP k t, ← Measure.comp_assoc, (hν (k + 1)).1 t]
  exact congrArg ProbabilityMeasure.toMeasure ((hν k).2 ρ hρ)

/-- A compatible boundary semigroup inherits existence and uniqueness of invariant laws. -/
theorem existsUnique_invariant {K : AdjacentLinks} {links : BoundaryLinks}
    {P : FiniteFamily} (h : HasFellerBoundary K links) (hP : FiniteCompatible K P)
    {Q : MarkovSemigroup Boundary}
    (hQ : ∀ k t, (links k).comp (Q.kernel t) = ((P k).kernel t).comp (links k))
    (ν : LevelLaws) (hν : ∀ k, IsUniqueInvariant (P k) (ν k)) :
    ∃! μ : ProbabilityMeasure Boundary, IsInvariant Q μ := by
  obtain ⟨μ, hμ, _⟩ := h.2.2.2 ν
    (invariant_laws_coherent (fun k => (h.1 k).1) hP ν hν)
  have huniq := invariant_unique_of_finite h hQ ν hν hμ
  exact ⟨μ, huniq.1, huniq.2⟩

section C0Action

variable {X Y Z : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]

/-- A Feller kernel acts on the Banach space of continuous functions vanishing at infinity. -/
noncomputable def c0Action {κ : Kernel X Y} (hκ : MapsC0 κ)
    (f : C₀(Y, ℝ)) : C₀(X, ℝ) := (hκ f).choose

omit [OpensMeasurableSpace Y] in
theorem c0Action_apply {κ : Kernel X Y} (hκ : MapsC0 κ)
    (f : C₀(Y, ℝ)) (x : X) : c0Action hκ f x = kernelAction κ f x :=
  (hκ f).choose_spec x

omit [TopologicalSpace X] in
theorem norm_kernelAction_le {κ : Kernel X Y} [IsMarkovKernel κ]
    (f : C₀(Y, ℝ)) (x : X) : ‖kernelAction κ f x‖ ≤ ‖f‖ := by
  simpa [kernelAction, measureReal_def,
    ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] using
    f.toBCF.norm_integral_le_mul_norm (μ := κ x)

theorem norm_c0Action_le {κ : Kernel X Y} [IsMarkovKernel κ] (hκ : MapsC0 κ)
    (f : C₀(Y, ℝ)) : ‖c0Action hκ f‖ ≤ ‖f‖ := by
  apply (BoundedContinuousFunction.norm_le (norm_nonneg f)).2
  intro x
  exact (c0Action_apply hκ f x) ▸ norm_kernelAction_le f x

noncomputable def c0ActionLinear {κ : Kernel X Y} [IsMarkovKernel κ]
    (hκ : MapsC0 κ) : C₀(Y, ℝ) →ₗ[ℝ] C₀(X, ℝ) where
  toFun := c0Action hκ
  map_add' f g := by
    ext x
    simp only [c0Action_apply, ZeroAtInftyContinuousMap.add_apply, kernelAction]
    exact integral_add (f.toBCF.integrable (κ x)) (g.toBCF.integrable (κ x))
  map_smul' a f := by
    ext x
    simp only [c0Action_apply, ZeroAtInftyContinuousMap.smul_apply, kernelAction,
      RingHom.id_apply]
    exact integral_smul a _

/-- The finite-level link operator is a contraction. -/
noncomputable def c0Operator {κ : Kernel X Y} [IsMarkovKernel κ]
    (hκ : MapsC0 κ) : C₀(Y, ℝ) →L[ℝ] C₀(X, ℝ) :=
  (c0ActionLinear hκ).mkContinuous 1 (by
    intro f
    simpa only [one_mul, c0ActionLinear, LinearMap.coe_mk, AddHom.coe_mk] using
      norm_c0Action_le hκ f)

theorem c0Operator_apply {κ : Kernel X Y} [IsMarkovKernel κ]
    (hκ : MapsC0 κ) (f : C₀(Y, ℝ)) (x : X) :
    c0Operator hκ f x = kernelAction κ f x := c0Action_apply hκ f x

omit [TopologicalSpace X] [TopologicalSpace Y] [OpensMeasurableSpace Y] in
theorem kernelAction_comp {κ : Kernel X Y} {η : Kernel Y Z}
    [IsMarkovKernel κ] [IsMarkovKernel η] (f : C₀(Z, ℝ)) (x : X) :
    kernelAction (η.comp κ) f x = kernelAction κ (kernelAction η f) x := by
  exact Kernel.integral_comp (f.toBCF.integrable ((η.comp κ) x))

omit [OpensMeasurableSpace Y] in
theorem mapsC0_comp {κ : Kernel X Y} {η : Kernel Y Z}
    [IsMarkovKernel κ] [IsMarkovKernel η] (hκ : MapsC0 κ) (hη : MapsC0 η) :
    MapsC0 (η.comp κ) := by
  intro f
  refine ⟨c0Action hκ (c0Action hη f), ?_⟩
  intro x
  rw [c0Action_apply, kernelAction_comp]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (c0Action_apply hη f)

end C0Action

/-- The link at level `k + 1`, regarded as a bounded linear operator. -/
noncomputable def linkOperator {K : AdjacentLinks} {links : BoundaryLinks}
    (h : HasFellerBoundary K links) (k : ℕ) :
    C₀(Chamber (k + 1), ℝ) →L[ℝ] C₀(Boundary, ℝ) := by
  let := (h.2.1 k).1
  exact c0Operator (h.2.1 k).2

theorem linkOperator_apply {K : AdjacentLinks} {links : BoundaryLinks}
    (h : HasFellerBoundary K links) (k : ℕ) (f : C₀(Chamber (k + 1), ℝ))
    (w : Boundary) : linkOperator h k f w = kernelAction (links k) f w :=
  c0Action_apply (h.2.1 k).2 f w

noncomputable def adjacentOperator {K : AdjacentLinks} {links : BoundaryLinks}
    (h : HasFellerBoundary K links) (k : ℕ) :
    C₀(Chamber (k + 1), ℝ) →L[ℝ] C₀(Chamber (k + 2), ℝ) := by
  let := (h.1 k).1
  exact c0Operator (h.1 k).2

theorem adjacentOperator_apply {K : AdjacentLinks} {links : BoundaryLinks}
    (h : HasFellerBoundary K links) (k : ℕ) (f : C₀(Chamber (k + 1), ℝ))
    (x : Chamber (k + 2)) : adjacentOperator h k f x = kernelAction (K k) f x :=
  c0Action_apply (h.1 k).2 f x

theorem linkOperator_adjacent {K : AdjacentLinks} {links : BoundaryLinks}
    (h : HasFellerBoundary K links) (k : ℕ) (f : C₀(Chamber (k + 1), ℝ)) :
    linkOperator h (k + 1) (adjacentOperator h k f) = linkOperator h k f := by
  let := (h.1 k).1
  let := (h.2.1 (k + 1)).1
  ext w
  rw [linkOperator_apply, linkOperator_apply]
  calc
    kernelAction (links (k + 1)) (adjacentOperator h k f) w =
        kernelAction (links (k + 1)) (kernelAction (K k) f) w := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (adjacentOperator_apply h k f)
    _ = kernelAction ((K k).comp (links (k + 1))) f w :=
      (kernelAction_comp f w).symm
    _ = kernelAction (links k) f w := by rw [h.2.2.1 k]

/-- The nested finite-level subspaces used in the density argument. -/
noncomputable def liftedSubspace {K : AdjacentLinks} {links : BoundaryLinks}
    (h : HasFellerBoundary K links) (k : ℕ) : Submodule ℝ C₀(Boundary, ℝ) :=
  LinearMap.range (linkOperator h k).toLinearMap

theorem liftedSubspace_mono {K : AdjacentLinks} {links : BoundaryLinks}
    (h : HasFellerBoundary K links) : Monotone (liftedSubspace h) := by
  apply monotone_nat_of_le_succ
  intro k f hf
  obtain ⟨g, rfl⟩ := hf
  exact ⟨adjacentOperator h k g, linkOperator_adjacent h k g⟩

/-- Integrating a finite-level test against a measure agrees with integrating its link lift. -/
theorem integral_link {K : AdjacentLinks} {links : BoundaryLinks}
    (h : HasFellerBoundary K links) (μ : ProbabilityMeasure Boundary)
    (k : ℕ) (f : C₀(Chamber (k + 1), ℝ)) :
    (∫ x, f x ∂((links k) ∘ₘ (μ : Measure Boundary))) =
      ∫ w, linkOperator h k f w ∂(μ : Measure Boundary) := by
  let := (h.2.1 k).1
  rw [Measure.comp_eq_comp_const_apply]
  have hf : Integrable (f : Chamber (k + 1) → ℝ)
      (((links k).comp (Kernel.const Unit (μ : Measure Boundary))) ()) :=
    f.toBCF.integrable _
  rw [Kernel.integral_comp hf]
  exact integral_congr_ae (Filter.Eventually.of_forall fun w =>
    (linkOperator_apply h k f w).symm)

theorem transitionProbability_integral_link {K : AdjacentLinks} {links : BoundaryLinks}
    {P : FiniteFamily} (h : HasFellerBoundary K links) (hP : FiniteCompatible K P)
    (t : Time) (w : Boundary) (k : ℕ) (f : C₀(Chamber (k + 1), ℝ)) :
    (∫ z, linkOperator h k f z ∂(transitionProbability h hP t w : Measure Boundary)) =
      kernelAction (links k) (kernelAction ((P k).kernel t) f) w := by
  let := (h.2.1 k).1
  let := (P k).isMarkov t
  rw [← integral_link h, transitionProbability_projects]
  exact kernelAction_comp f w

/-- Strong continuity is already available on each finite-level lifted subspace. -/
theorem feller_on_link_range {K : AdjacentLinks} {links : BoundaryLinks}
    {P : FiniteFamily} (h : HasFellerBoundary K links) (hP : FiniteCompatible K P)
    (hF : ∀ k, IsFeller (P k)) (k : ℕ) (f : C₀(Chamber (k + 1), ℝ)) :
    ∃ u : Time → C₀(Boundary, ℝ),
      (∀ t w, u t w =
        ∫ z, linkOperator h k f z ∂(transitionProbability h hP t w : Measure Boundary)) ∧
      Tendsto u (𝓝 0) (𝓝 (linkOperator h k f)) := by
  obtain ⟨v, hv, hlim⟩ := hF k f
  refine ⟨fun t => linkOperator h k (v t), ?_, ?_⟩
  · intro t w
    rw [linkOperator_apply, transitionProbability_integral_link]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (hv t)
  · exact (linkOperator h k).continuous.tendsto _ |>.comp hlim

section DenseExtension

variable {X Y : Type*} [TopologicalSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]

/-- Integration against a probability is a continuous functional on `C₀`. -/
noncomputable def integralFunctional (μ : ProbabilityMeasure Y) : C₀(Y, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ y, f y ∂(μ : Measure Y)
      map_add' := fun f g => integral_add (f.toBCF.integrable _) (g.toBCF.integrable _)
      map_smul' := fun a f => integral_smul a _ }
    1 (by
      intro f
      change ‖∫ y, f y ∂(μ : Measure Y)‖ ≤ 1 * ‖f‖
      simpa only [one_mul, ZeroAtInftyContinuousMap.toBCF_apply,
        ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] using
        f.toBCF.norm_integral_le_norm (μ := (μ : Measure Y)))

theorem integralFunctional_apply (μ : ProbabilityMeasure Y) (f : C₀(Y, ℝ)) :
    integralFunctional μ f = ∫ y, f y ∂(μ : Measure Y) := rfl

/-- The domain on which a pointwise probability family already preserves `C₀`. -/
noncomputable def preservationDomain (p : X → ProbabilityMeasure Y) : Submodule ℝ C₀(Y, ℝ) where
  carrier := {f | ∃ g : C₀(X, ℝ), ∀ x, g x = ∫ y, f y ∂(p x : Measure Y)}
  zero_mem' := ⟨0, fun _ => by simp⟩
  add_mem' := by
    rintro f g ⟨f', hf'⟩ ⟨g', hg'⟩
    refine ⟨f' + g', ?_⟩
    intro x
    change f' x + g' x = ∫ y, f y + g y ∂(p x : Measure Y)
    rw [hf', hg']
    exact (integral_add (f.toBCF.integrable _) (g.toBCF.integrable _)).symm
  smul_mem' := by
    rintro a f ⟨g, hg⟩
    refine ⟨a • g, ?_⟩
    intro x
    change a • g x = ∫ y, a • f y ∂(p x : Measure Y)
    rw [hg, integral_smul]

noncomputable def preservationValue (p : X → ProbabilityMeasure Y)
    (f : preservationDomain p) : C₀(X, ℝ) := f.property.choose

theorem preservationValue_apply (p : X → ProbabilityMeasure Y)
    (f : preservationDomain p) (x : X) :
    preservationValue p f x = ∫ y, (f : C₀(Y, ℝ)) y ∂(p x : Measure Y) :=
  f.property.choose_spec x

noncomputable def preservationLinear (p : X → ProbabilityMeasure Y) :
    preservationDomain p →ₗ[ℝ] C₀(X, ℝ) where
  toFun := preservationValue p
  map_add' f g := by
    ext x
    simp only [preservationValue_apply, ZeroAtInftyContinuousMap.add_apply]
    exact integral_add ((f : C₀(Y, ℝ)).toBCF.integrable _)
      ((g : C₀(Y, ℝ)).toBCF.integrable _)
  map_smul' a f := by
    ext x
    simp only [preservationValue_apply, ZeroAtInftyContinuousMap.smul_apply,
      RingHom.id_apply]
    exact integral_smul a _

theorem norm_preservationValue_le (p : X → ProbabilityMeasure Y)
    (f : preservationDomain p) : ‖preservationValue p f‖ ≤ ‖f‖ := by
  apply (BoundedContinuousFunction.norm_le (norm_nonneg f)).2
  intro x
  change ‖preservationValue p f x‖ ≤ ‖f‖
  rw [preservationValue_apply]
  exact (f : C₀(Y, ℝ)).toBCF.norm_integral_le_norm (μ := (p x : Measure Y))

noncomputable def preservationOperator (p : X → ProbabilityMeasure Y) :
    C₀(Y, ℝ) →L[ℝ] C₀(X, ℝ) := by
  exact LinearMap.extendOfNorm (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := preservationDomain p) (Eₗ := C₀(Y, ℝ)) (F := C₀(X, ℝ))
    (preservationLinear p) (preservationDomain p).subtype

/-- A dense collection of preserved tests suffices for preservation of all `C₀` functions.
No measurability of the pointwise probability family is needed for this extension step. -/
theorem preservationOperator_apply (p : X → ProbabilityMeasure Y)
    (hdense : Dense (preservationDomain p : Set C₀(Y, ℝ))) (f : C₀(Y, ℝ)) (x : X) :
    preservationOperator p f x = ∫ y, f y ∂(p x : Measure Y) := by
  let E := preservationOperator p
  have hbound (f : preservationDomain p) :
      ‖preservationLinear p f‖ ≤ 1 * ‖(preservationDomain p).subtype f‖ := by
    change ‖preservationValue p f‖ ≤ 1 * ‖f‖
    simpa only [one_mul] using norm_preservationValue_le p f
  have hext (f : preservationDomain p) : E f = preservationLinear p f :=
    LinearMap.extendOfNorm_eq hdense.denseRange_val ⟨1, hbound⟩ f
  have heval : Continuous (fun g : C₀(X, ℝ) => g x) :=
    (BoundedContinuousFunction.lipschitz_eval_const x).continuous.comp
      ZeroAtInftyContinuousMap.isometry_toBCF.continuous
  apply isClosed_property hdense.denseRange_val
    (isClosed_eq (heval.comp E.continuous) (integralFunctional (p x)).continuous) _ f
  intro g
  change E (g : C₀(Y, ℝ)) x = integralFunctional (p x) (g : C₀(Y, ℝ))
  rw [hext]
  exact preservationValue_apply p g x

theorem preservesC0_of_dense (p : X → ProbabilityMeasure Y)
    (hdense : Dense (preservationDomain p : Set C₀(Y, ℝ))) :
    ∀ f : C₀(Y, ℝ), ∃ g : C₀(X, ℝ), ∀ x, g x = ∫ y, f y ∂(p x : Measure Y) :=
  fun f => ⟨preservationOperator p f, preservationOperator_apply p hdense f⟩

theorem norm_preservationOperator_le (p : X → ProbabilityMeasure Y)
    (hdense : Dense (preservationDomain p : Set C₀(Y, ℝ))) (f : C₀(Y, ℝ)) :
    ‖preservationOperator p f‖ ≤ ‖f‖ := by
  apply (BoundedContinuousFunction.norm_le (norm_nonneg f)).2
  intro x
  change ‖preservationOperator p f x‖ ≤ ‖f‖
  rw [preservationOperator_apply p hdense]
  exact f.toBCF.norm_integral_le_norm (μ := (p x : Measure Y))

end DenseExtension

/-- Strong convergence of contractions is determined on a dense set. -/
theorem tendsto_contractions_of_dense {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (A : ι → E →L[ℝ] E) (l : Filter ι)
    (hA : ∀ i f, ‖A i f‖ ≤ ‖f‖) {D : Set E} (hD : Dense D)
    (hlim : ∀ f ∈ D, Tendsto (fun i => A i f) l (𝓝 f)) (f : E) :
    Tendsto (fun i => A i f) l (𝓝 f) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g, hg, hfg⟩ := hD.exists_dist_lt f (show 0 < ε / 3 by positivity)
  have hgg := (Metric.tendsto_nhds.1 (hlim g hg)) (ε / 3) (by positivity)
  filter_upwards [hgg] with i hi
  have hcontract : dist (A i f) (A i g) ≤ dist f g := by
    simpa only [dist_eq_norm, ← map_sub] using hA i (f - g)
  calc
    dist (A i f) f ≤ dist (A i f) (A i g) + dist (A i g) g + dist g f :=
      dist_triangle4 _ _ _ _
    _ ≤ dist f g + dist (A i g) g + dist g f := by gcongr
    _ < ε := by rw [dist_comm g f]; linarith

/-- The union appearing in Borodin–Olshanski's density argument. -/
noncomputable def liftedUnion {K : AdjacentLinks} {links : BoundaryLinks}
    (h : HasFellerBoundary K links) : Set C₀(Boundary, ℝ) :=
  ⋃ k, (liftedSubspace h k : Set C₀(Boundary, ℝ))

theorem transition_preservationDomain_dense {K : AdjacentLinks} {links : BoundaryLinks}
    {P : FiniteFamily} (h : HasFellerBoundary K links) (hP : FiniteCompatible K P)
    (hF : ∀ k, IsFeller (P k)) (hdense : Dense (liftedUnion h)) (t : Time) :
    Dense (preservationDomain (transitionProbability h hP t) : Set C₀(Boundary, ℝ)) := by
  apply Dense.mono (s₁ := liftedUnion h) _ hdense
  intro g hg
  obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hg
  obtain ⟨f, rfl⟩ := hk
  obtain ⟨u, hu, _⟩ := feller_on_link_range h hP hF k f
  exact ⟨u t, hu t⟩

/-- Dense finite-level tests give a strongly continuous `C₀` action for the pointwise lift. -/
theorem feller_of_dense_liftedUnion {K : AdjacentLinks} {links : BoundaryLinks}
    {P : FiniteFamily} (h : HasFellerBoundary K links) (hP : FiniteCompatible K P)
    (hF : ∀ k, IsFeller (P k)) (hdense : Dense (liftedUnion h)) :
    ∀ f : C₀(Boundary, ℝ), ∃ u : Time → C₀(Boundary, ℝ),
      (∀ t w, u t w = ∫ z, f z ∂(transitionProbability h hP t w : Measure Boundary)) ∧
      Tendsto u (𝓝 0) (𝓝 f) := by
  let A := fun t => preservationOperator (transitionProbability h hP t)
  have hAdense := transition_preservationDomain_dense h hP hF hdense
  have hA (t : Time) (f : C₀(Boundary, ℝ)) (w : Boundary) :
      A t f w = ∫ z, f z ∂(transitionProbability h hP t w : Measure Boundary) :=
    preservationOperator_apply _ (hAdense t) f w
  intro f
  refine ⟨fun t => A t f, fun t w => hA t f w, ?_⟩
  apply tendsto_contractions_of_dense A (𝓝 0)
    (fun t g => norm_preservationOperator_le _ (hAdense t) g) hdense _ f
  intro g hg
  obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hg
  obtain ⟨v, rfl⟩ := hk
  obtain ⟨u, hu, hlim⟩ := feller_on_link_range h hP hF k v
  have heq : (fun t => A t (linkOperator h k v)) = u := by
    funext t
    ext w
    exact (hA t _ w).trans (hu t w).symm
  change Tendsto (fun t => A t (linkOperator h k v)) (𝓝 0) (𝓝 (linkOperator h k v))
  rw [heq]
  exact hlim

/-- The remaining measurability condition needed to turn the pointwise lift into a kernel. -/
def TransitionMeasurable {K : AdjacentLinks} {links : BoundaryLinks} {P : FiniteFamily}
    (h : HasFellerBoundary K links) (hP : FiniteCompatible K P) : Prop :=
  ∀ t, Measurable (fun w => (transitionProbability h hP t w : Measure Boundary))

noncomputable def transitionKernel {K : AdjacentLinks} {links : BoundaryLinks}
    {P : FiniteFamily} (h : HasFellerBoundary K links) (hP : FiniteCompatible K P)
    (hm : TransitionMeasurable h hP) (t : Time) : Kernel Boundary Boundary where
  toFun w := (transitionProbability h hP t w : Measure Boundary)
  measurable' := hm t

instance transitionKernel_isMarkov {K : AdjacentLinks} {links : BoundaryLinks}
    {P : FiniteFamily} (h : HasFellerBoundary K links) (hP : FiniteCompatible K P)
    (hm : TransitionMeasurable h hP) (t : Time) :
    IsMarkovKernel (transitionKernel h hP hm t) where
  isProbabilityMeasure w := (transitionProbability h hP t w).property

theorem transitionKernel_intertwines {K : AdjacentLinks} {links : BoundaryLinks}
    {P : FiniteFamily} (h : HasFellerBoundary K links) (hP : FiniteCompatible K P)
    (hm : TransitionMeasurable h hP) (k : ℕ) (t : Time) :
    (links k).comp (transitionKernel h hP hm t) = ((P k).kernel t).comp (links k) := by
  ext w s hs
  exact congrArg (fun μ : Measure (Chamber (k + 1)) => μ s)
    (transitionProbability_projects h hP t w k)

/-- The measurable pointwise lift has the required semigroup laws. -/
noncomputable def liftedSemigroup {K : AdjacentLinks} {links : BoundaryLinks}
    {P : FiniteFamily} (h : HasFellerBoundary K links) (hP : FiniteCompatible K P)
    (hm : TransitionMeasurable h hP) : MarkovSemigroup Boundary :=
  semigroupOfCompatibleKernels h (transitionKernel h hP hm)
    (fun t => transitionKernel_isMarkov h hP hm t) (transitionKernel_intertwines h hP hm)

/-- Borodin–Olshanski lifting after the density and measurability steps. -/
theorem existsUnique_feller_lift_of_dense_measurable
    {K : AdjacentLinks} {links : BoundaryLinks} {P : FiniteFamily}
    (h : HasFellerBoundary K links) (hP : FiniteCompatible K P)
    (hF : ∀ k, IsFeller (P k)) (hdense : Dense (liftedUnion h))
    (hm : TransitionMeasurable h hP) :
    ∃! Q : MarkovSemigroup Boundary,
      IsFeller Q ∧ ∀ k t, (links k).comp (Q.kernel t) = ((P k).kernel t).comp (links k) := by
  refine ⟨liftedSemigroup h hP hm, ⟨?_, transitionKernel_intertwines h hP hm⟩, ?_⟩
  · intro f
    obtain ⟨u, hu, hlim⟩ := feller_of_dense_liftedUnion h hP hF hdense f
    exact ⟨u, hu, hlim⟩
  · intro Q hQ
    exact compatible_semigroup_unique h hQ.2 (transitionKernel_intertwines h hP hm)

section KernelMeasurability

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y]
  [LocallyCompactSpace Y] [PseudoMetrizableSpace Y] [SigmaCompactSpace Y]

/-- Compact support supplies tests approximating an open-set probability from below. -/
theorem exists_c0_integral_gt_of_lt_open (μ : ProbabilityMeasure Y) {U : Set Y}
    (hU : IsOpen U) {a : ℝ} (ha : a < (μ : Measure Y).real U) :
    ∃ f : C₀(Y, ℝ), a < ∫ y, f y ∂(μ : Measure Y) ∧
      ∀ ν : ProbabilityMeasure Y, (∫ y, f y ∂(ν : Measure Y)) ≤ (ν : Measure Y).real U := by
  by_cases ha0 : a < 0
  · exact ⟨0, by simpa using ha0, fun ν => by simp⟩
  have hapos : 0 ≤ a := le_of_not_gt ha0
  have ha' : ENNReal.ofReal a < (μ : Measure Y) U :=
    (ENNReal.ofReal_lt_iff_lt_toReal hapos (measure_ne_top _ _)).2 ha
  obtain ⟨C, hCU, hC, haC⟩ := hU.exists_lt_isCompact ha'
  obtain ⟨g, hgC, hgcompact, hgU, hg01⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hC hU hCU
  let f : C₀(Y, ℝ) := ⟨g, (show HasCompactSupport (g : Y → ℝ) from hgcompact).is_zero_at_infty⟩
  have hflower (y : Y) : C.indicator (fun _ => (1 : ℝ)) y ≤ f y := by
    change C.indicator (fun _ => (1 : ℝ)) y ≤ g y
    by_cases hy : y ∈ C
    · simpa only [Set.indicator_of_mem hy, Pi.one_apply] using (hgC hy).ge
    · simpa only [Set.indicator_of_notMem hy] using (hg01 y).1
  have hfupper (y : Y) : f y ≤ U.indicator (fun _ => (1 : ℝ)) y := by
    change g y ≤ U.indicator (fun _ => (1 : ℝ)) y
    by_cases hy : y ∈ tsupport (g : Y → ℝ)
    · simpa only [Set.indicator_of_mem (hgU hy)] using (hg01 y).2
    · rw [image_eq_zero_of_notMem_tsupport hy]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  refine ⟨f, ?_, ?_⟩
  · have haCreal : a < (μ : Measure Y).real C :=
      (ENNReal.ofReal_lt_iff_lt_toReal hapos (measure_ne_top _ _)).1 haC
    apply haCreal.trans_le
    rw [← integral_indicator_one hC.measurableSet]
    exact integral_mono ((integrable_const (1 : ℝ)).indicator hC.measurableSet)
      (f.toBCF.integrable _) hflower
  · intro ν
    rw [← integral_indicator_one hU.measurableSet]
    exact integral_mono (f.toBCF.integrable _)
      ((integrable_const (1 : ℝ)).indicator hU.measurableSet) hfupper

/-- Continuous integrals of `C₀` tests force the pointwise probability family to be a kernel. -/
theorem measurable_of_continuous_c0_integrals (p : X → ProbabilityMeasure Y)
    (hp : ∀ f : C₀(Y, ℝ), Continuous (fun x => ∫ y, f y ∂(p x : Measure Y))) :
    Measurable (fun x => (p x : Measure Y)) := by
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    BorelSpace.measurable_eq isPiSystem_isOpen
  intro U hU
  have hlsc : LowerSemicontinuous (fun x => (p x : Measure Y).real U) := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro a
    apply isOpen_iff_mem_nhds.2
    intro x hx
    obtain ⟨f, hf, hfU⟩ := exists_c0_integral_gt_of_lt_open (p x) hU hx
    have hlocal := (hp f).continuousAt.eventually (IsOpen.mem_nhds isOpen_Ioi hf)
    filter_upwards [hlocal] with z hz
    exact hz.trans_le (hfU (p z))
  have heq : (fun x => (p x : Measure Y) U) =
      (fun x => ENNReal.ofReal ((p x : Measure Y).real U)) := by
    funext x
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  rw [heq]
  exact hlsc.measurable.ennreal_ofReal

end KernelMeasurability

theorem transitionMeasurable_of_dense {K : AdjacentLinks} {links : BoundaryLinks}
    {P : FiniteFamily} (h : HasFellerBoundary K links) (hP : FiniteCompatible K P)
    (hF : ∀ k, IsFeller (P k)) (hdense : Dense (liftedUnion h)) :
    TransitionMeasurable h hP := by
  intro t
  apply measurable_of_continuous_c0_integrals (transitionProbability h hP t)
  intro f
  obtain ⟨u, hu, _⟩ := feller_of_dense_liftedUnion h hP hF hdense f
  have heq : (fun w => ∫ z, f z ∂(transitionProbability h hP t w : Measure Boundary)) =
      u t := funext (fun w => (hu t w).symm)
  rw [heq]
  exact (u t).continuous

/-- Only the finite-level density argument remains to obtain the exact lifting input. -/
theorem existsUnique_feller_lift_of_dense
    {K : AdjacentLinks} {links : BoundaryLinks} {P : FiniteFamily}
    (h : HasFellerBoundary K links) (hP : FiniteCompatible K P)
    (hF : ∀ k, IsFeller (P k)) (hdense : Dense (liftedUnion h)) :
    ∃! Q : MarkovSemigroup Boundary,
      IsFeller Q ∧ ∀ k t, (links k).comp (Q.kernel t) = ((P k).kernel t).comp (links k) :=
  existsUnique_feller_lift_of_dense_measurable h hP hF hdense
    (transitionMeasurable_of_dense h hP hF hdense)

section SignedRepresentation

variable {X : Type*} [TopologicalSpace X]

/-- The positive part, with its vanishing-at-infinity proof. -/
noncomputable def maxPart (f : C₀(X, ℝ)) : C₀(X, ℝ) where
  toFun x := max (f x) 0
  continuous_toFun := f.continuous.max continuous_const
  zero_at_infty' := by
    have h0 : Tendsto (fun _ : X => (0 : ℝ)) (cocompact X) (𝓝 0) := tendsto_const_nhds
    simpa only [max_self] using (zero_at_infty f).max h0

theorem norm_maxPart_le (f : C₀(X, ℝ)) : ‖maxPart f‖ ≤ ‖f‖ := by
  apply (BoundedContinuousFunction.norm_le (norm_nonneg f)).2
  intro x
  change |max (f x) 0| ≤ ‖f‖
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le ((le_abs_self _).trans (f.toBCF.norm_coe_le_norm x)) (norm_nonneg _)

theorem le_norm_maxPart (f : C₀(X, ℝ)) (x : X) : f x ≤ ‖maxPart f‖ :=
  (le_max_left _ _).trans ((le_abs_self _).trans ((maxPart f).toBCF.norm_coe_le_norm x))

theorem norm_maxPart_add_le (f g : C₀(X, ℝ)) :
    ‖maxPart (f + g)‖ ≤ ‖maxPart f‖ + ‖maxPart g‖ := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro x
  change |max (f x + g x) 0| ≤ _
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le (add_le_add (le_norm_maxPart f x) (le_norm_maxPart g x)) (by positivity)

theorem norm_le_maxParts (f : C₀(X, ℝ)) :
    ‖f‖ ≤ ‖maxPart f‖ + ‖maxPart (-f)‖ := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro x
  change |f x| ≤ _
  apply abs_le.2
  constructor
  · have h := le_norm_maxPart (-f) x
    change -f x ≤ _ at h
    linarith [norm_nonneg (maxPart f)]
  · exact (le_norm_maxPart f x).trans (le_add_of_nonneg_right (norm_nonneg _))

theorem maxPart_smul (a : ℝ) (ha : 0 ≤ a) (f : C₀(X, ℝ)) :
    maxPart (a • f) = a • maxPart f := by
  ext x
  change max (a * f x) 0 = a * max (f x) 0
  simpa only [mul_zero] using (mul_max_of_nonneg (f x) 0 ha).symm

private def antiDiagonal : Submodule ℝ (C₀(X, ℝ) × C₀(X, ℝ)) where
  carrier := {p | p.2 = -p.1}
  zero_mem' := by simp
  add_mem' := by
    rintro p q hp hq
    change p.2 = -p.1 at hp
    change q.2 = -q.1 at hq
    change p.2 + q.2 = -(p.1 + q.1)
    rw [hp, hq, neg_add]
  smul_mem' := by
    rintro a p hp
    change p.2 = -p.1 at hp
    change a • p.2 = -(a • p.1)
    rw [hp]
    ext x
    change a * (-p.1 x) = -(a * p.1 x)
    ring

/-- Every continuous real functional on `C₀` is a difference of two positive continuous
functionals. The proof applies the sublinear Hahn–Banach theorem on two copies of `C₀`. -/
theorem exists_positive_functionals (L : C₀(X, ℝ) →L[ℝ] ℝ) :
    ∃ A B : C₀(X, ℝ) →L[ℝ] ℝ,
      (∀ f, (∀ x, 0 ≤ f x) → 0 ≤ A f) ∧
      (∀ f, (∀ x, 0 ≤ f x) → 0 ≤ B f) ∧ ∀ f, L f = A f - B f := by
  let d : (C₀(X, ℝ) × C₀(X, ℝ)) →ₗ.[ℝ] ℝ :=
    { domain := antiDiagonal
      toFun := { toFun := fun p => L p.val.1
                 map_add' := fun _ _ => L.map_add _ _
                 map_smul' := fun _ _ => L.map_smul _ _ } }
  let P : (C₀(X, ℝ) × C₀(X, ℝ)) → ℝ := fun p =>
    ‖L‖ * (‖maxPart p.1‖ + ‖maxPart p.2‖)
  have Phom (a : ℝ) (ha : 0 < a) (p : C₀(X, ℝ) × C₀(X, ℝ)) :
      P (a • p) = a * P p := by
    simp only [P, Prod.smul_fst, Prod.smul_snd, maxPart_smul a ha.le, norm_smul,
      Real.norm_eq_abs, abs_of_pos ha]
    ring
  have Padd (p q : C₀(X, ℝ) × C₀(X, ℝ)) : P (p + q) ≤ P p + P q := by
    calc
      P (p + q) ≤ ‖L‖ * ((‖maxPart p.1‖ + ‖maxPart q.1‖) +
          (‖maxPart p.2‖ + ‖maxPart q.2‖)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (norm_maxPart_add_le _ _) (norm_maxPart_add_le _ _)) (norm_nonneg L)
      _ = P p + P q := by dsimp [P]; ring
  have hd (p : d.domain) : d p ≤ P p := by
    have hp : p.val.2 = -p.val.1 := p.property
    change L p.val.1 ≤ ‖L‖ * (‖maxPart p.val.1‖ + ‖maxPart p.val.2‖)
    rw [hp]
    exact (le_abs_self _).trans ((L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_le_maxParts _) (norm_nonneg _)))
  obtain ⟨H, hHd, hHP⟩ := exists_extension_of_le_sublinear d P Phom Padd hd
  have Hpos (p : C₀(X, ℝ) × C₀(X, ℝ))
      (hp : ∀ x, 0 ≤ p.1 x) (hq : ∀ x, 0 ≤ p.2 x) : 0 ≤ H p := by
    have hzero₁ : maxPart (-p.1) = 0 := by
      ext x
      change max (-p.1 x) 0 = 0
      exact max_eq_right (neg_nonpos.mpr (hp x))
    have hzero₂ : maxPart (-p.2) = 0 := by
      ext x
      change max (-p.2 x) 0 = 0
      exact max_eq_right (neg_nonpos.mpr (hq x))
    have hneg := hHP (-p)
    simpa only [map_neg, P, Prod.fst_neg, Prod.snd_neg, hzero₁, hzero₂,
      norm_zero, add_zero, mul_zero, neg_nonpos] using hneg
  have hnorm₁ (f : C₀(X, ℝ)) : ‖H (f, 0)‖ ≤ ‖L‖ * ‖f‖ := by
    have hz : maxPart (0 : C₀(X, ℝ)) = 0 := by ext x; change max (0 : ℝ) 0 = 0; exact max_self 0
    have hup : H (f, 0) ≤ ‖L‖ * ‖f‖ := by
      apply (hHP (f, 0)).trans
      simpa only [P, hz, norm_zero, add_zero] using
        mul_le_mul_of_nonneg_left (norm_maxPart_le f) (norm_nonneg L)
    have hdown : H (-f, 0) ≤ ‖L‖ * ‖f‖ := by
      apply (hHP (-f, 0)).trans
      simpa only [P, hz, norm_zero, add_zero, norm_neg] using
        mul_le_mul_of_nonneg_left (norm_maxPart_le (-f)) (norm_nonneg L)
    have hn : H (-f, 0) = -H (f, 0) := by simpa using H.map_neg (f, 0)
    rw [Real.norm_eq_abs]
    exact abs_le.2 ⟨by linarith, hup⟩
  have hnorm₂ (f : C₀(X, ℝ)) : ‖H (0, f)‖ ≤ ‖L‖ * ‖f‖ := by
    have hz : maxPart (0 : C₀(X, ℝ)) = 0 := by ext x; change max (0 : ℝ) 0 = 0; exact max_self 0
    have hup : H (0, f) ≤ ‖L‖ * ‖f‖ := by
      apply (hHP (0, f)).trans
      simpa only [P, hz, norm_zero, zero_add] using
        mul_le_mul_of_nonneg_left (norm_maxPart_le f) (norm_nonneg L)
    have hdown : H (0, -f) ≤ ‖L‖ * ‖f‖ := by
      apply (hHP (0, -f)).trans
      simpa only [P, hz, norm_zero, zero_add, norm_neg] using
        mul_le_mul_of_nonneg_left (norm_maxPart_le (-f)) (norm_nonneg L)
    have hn : H (0, -f) = -H (0, f) := by simpa using H.map_neg (0, f)
    rw [Real.norm_eq_abs]
    exact abs_le.2 ⟨by linarith, hup⟩
  let A : C₀(X, ℝ) →L[ℝ] ℝ :=
    (H.comp (LinearMap.inl ℝ _ _)).mkContinuous ‖L‖ hnorm₁
  let B : C₀(X, ℝ) →L[ℝ] ℝ :=
    (H.comp (LinearMap.inr ℝ _ _)).mkContinuous ‖L‖ hnorm₂
  refine ⟨A, B, ?_, ?_, ?_⟩
  · intro f hf
    exact Hpos (f, 0) hf (fun _ => le_rfl)
  · intro f hf
    exact Hpos (0, f) (fun _ => le_rfl) hf
  · intro f
    have hfd : (f, -f) ∈ d.domain := rfl
    have heq := hHd ⟨(f, -f), hfd⟩
    have hsplit : H (f, -f) = H (f, 0) - H (0, f) := by
      rw [← H.map_sub]
      simp
    exact heq.symm.trans hsplit

end SignedRepresentation

section CompactlySupportedDensity

variable {X : Type*} [TopologicalSpace X]

noncomputable def compactToC0 (f : C_c(X, ℝ)) : C₀(X, ℝ) :=
  ⟨f.toContinuousMap, f.hasCompactSupport.is_zero_at_infty⟩

theorem compactToC0_apply (f : C_c(X, ℝ)) (x : X) : compactToC0 f x = f x := rfl

noncomputable def compactToC0Linear : C_c(X, ℝ) →ₗ[ℝ] C₀(X, ℝ) where
  toFun := compactToC0
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

theorem denseRange_compactToC0 [T2Space X] [LocallyCompactSpace X] :
    DenseRange (compactToC0 : C_c(X, ℝ) → C₀(X, ℝ)) := by
  rw [Metric.denseRange_iff]
  intro f ε hε
  have hsmall := (zero_at_infty f) (Metric.ball_mem_nhds (0 : ℝ) (half_pos hε))
  obtain ⟨K, hK, hKsmall⟩ := Filter.mem_cocompact.1 hsmall
  obtain ⟨χ, hχK, hχcompact, _, hχ01⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK isOpen_univ (Set.subset_univ K)
  let g : C_c(X, ℝ) :=
    ⟨f.toContinuousMap * χ, (show HasCompactSupport (χ : X → ℝ) from hχcompact).mul_left⟩
  refine ⟨g, ?_⟩
  have hnorm : ‖f - compactToC0 g‖ ≤ ε / 2 := by
    apply (BoundedContinuousFunction.norm_le (by positivity)).2
    intro x
    change |f x - f x * χ x| ≤ ε / 2
    by_cases hx : x ∈ K
    · rw [hχK hx]
      simp only [Pi.one_apply, mul_one, sub_self, abs_zero]
      positivity
    · have hfx : |f x| < ε / 2 := by
        have := hKsmall hx
        simpa only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using this
      calc
        |f x - f x * χ x| = |f x| * |1 - χ x| := by rw [← abs_mul]; congr 1; ring
        _ ≤ |f x| * 1 := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          rw [abs_of_nonneg (sub_nonneg.mpr (hχ01 x).2)]
          linarith [(hχ01 x).1]
        _ ≤ ε / 2 := by simpa only [mul_one] using hfx.le
  exact (show dist f (compactToC0 g) ≤ ε / 2 by simpa only [dist_eq_norm] using hnorm).trans_lt
    (half_lt_self hε)

end CompactlySupportedDensity

section RieszRepresentation

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] [LocallyCompactSpace X]

noncomputable def finiteIntegralFunctional (μ : Measure X) [IsFiniteMeasure μ] :
    C₀(X, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x, f x ∂μ
      map_add' := fun f g => integral_add (f.toBCF.integrable _) (g.toBCF.integrable _)
      map_smul' := fun a f => integral_smul a _ }
    (μ.real Set.univ) (by
      intro f
      change ‖∫ x, f x ∂μ‖ ≤ μ.real Set.univ * ‖f‖
      simpa only [ZeroAtInftyContinuousMap.toBCF_apply,
        ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] using f.toBCF.norm_integral_le_mul_norm μ)

/-- Positive functionals on `C₀` are represented by finite regular Borel measures. -/
theorem exists_measure_of_positive_functional (L : C₀(X, ℝ) →L[ℝ] ℝ)
    (hL : ∀ f, (∀ x, 0 ≤ f x) → 0 ≤ L f) :
    ∃ μ : Measure X, IsFiniteMeasure μ ∧ ∀ f : C₀(X, ℝ), L f = ∫ x, f x ∂μ := by
  let Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀
    (L.toLinearMap.comp compactToC0Linear) (fun f hf => hL (compactToC0 f) (fun x => hf x))
  let μ := RealRMK.rieszMeasure Λ
  have hmass : μ Set.univ ≤ ENNReal.ofReal ‖L‖ := by
    rw [isOpen_univ.measure_eq_iSup_isCompact μ]
    refine iSup_le fun K => iSup_le fun _ => iSup_le fun hK => ?_
    obtain ⟨g, hgK, hgc, _, hg01⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hK isOpen_univ (Set.subset_univ K)
    let f : C_c(X, ℝ) := ⟨g, hgc⟩
    have hf01 (x : X) : 0 ≤ f x ∧ f x ≤ 1 := hg01 x
    have hfnorm : ‖compactToC0 f‖ ≤ 1 := by
      apply (BoundedContinuousFunction.norm_le zero_le_one).2
      intro x
      change |f x| ≤ 1
      rw [abs_of_nonneg (hf01 x).1]
      exact (hf01 x).2
    calc
      μ K ≤ ENNReal.ofReal (Λ f) :=
        RealRMK.rieszMeasure_le_of_eq_one Λ (fun x => (hf01 x).1) hK hgK
      _ ≤ ENNReal.ofReal ‖L‖ := by
        apply ENNReal.ofReal_le_ofReal
        change L (compactToC0 f) ≤ ‖L‖
        exact (le_abs_self _).trans ((L.le_opNorm _).trans
          (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hfnorm (norm_nonneg L)))
  have hfinite : IsFiniteMeasure μ := ⟨hmass.trans_lt ENNReal.ofReal_lt_top⟩
  let := hfinite
  refine ⟨μ, hfinite, ?_⟩
  have heq : ∀ f : C₀(X, ℝ), L f = finiteIntegralFunctional μ f := by
    apply isClosed_property denseRange_compactToC0
      (isClosed_eq L.continuous (finiteIntegralFunctional μ).continuous)
    intro f
    exact (RealRMK.integral_rieszMeasure Λ f).symm
  exact heq

/-- Signed Riesz representation, in the form needed for the Hahn–Banach density argument. -/
theorem exists_signed_measure_representation (L : C₀(X, ℝ) →L[ℝ] ℝ) :
    ∃ μ ν : Measure X, IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
      ∀ f : C₀(X, ℝ), L f = (∫ x, f x ∂μ) - ∫ x, f x ∂ν := by
  obtain ⟨A, B, hA, hB, hL⟩ := exists_positive_functionals L
  obtain ⟨μ, hμ, hAμ⟩ := exists_measure_of_positive_functional A hA
  obtain ⟨ν, hν, hBν⟩ := exists_measure_of_positive_functional B hB
  exact ⟨μ, ν, hμ, hν, fun f => (hL f).trans (by rw [hAμ, hBν])⟩

end RieszRepresentation

/-- Classification also separates finite measures, after recovering their common mass. -/
theorem finiteMeasure_ext {K : AdjacentLinks} {links : BoundaryLinks}
    (h : HasFellerBoundary K links) {μ ν : Measure Boundary}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hmarg : ∀ k, (links k) ∘ₘ μ = (links k) ∘ₘ ν) : μ = ν := by
  have hmass : μ Set.univ = ν Set.univ := by
    let := (h.2.1 0).1
    simpa only [Measure.comp_apply_univ] using congrArg (fun ρ : Measure (Chamber 1) =>
      ρ Set.univ) (hmarg 0)
  by_cases hμ : μ = 0
  · have hν : ν = 0 := (Measure.measure_univ_eq_zero).1 (by rw [← hmass, hμ]; simp)
    rw [hμ, hν]
  have hc0 : μ Set.univ ≠ 0 := fun hz => hμ (Measure.measure_univ_eq_zero.mp hz)
  have hctop : μ Set.univ ≠ ⊤ := measure_ne_top _ _
  let μp : ProbabilityMeasure Boundary :=
    ⟨(μ Set.univ)⁻¹ • μ, by
      constructor
      change (μ Set.univ)⁻¹ * μ Set.univ = 1
      exact ENNReal.inv_mul_cancel hc0 hctop⟩
  let νp : ProbabilityMeasure Boundary :=
    ⟨(μ Set.univ)⁻¹ • ν, by
      constructor
      change (μ Set.univ)⁻¹ * ν Set.univ = 1
      rw [← hmass]
      exact ENNReal.inv_mul_cancel hc0 hctop⟩
  have hp : μp = νp := by
    apply probability_ext h
    intro k
    change (links k) ∘ₘ ((μ Set.univ)⁻¹ • μ) =
      (links k) ∘ₘ ((μ Set.univ)⁻¹ • ν)
    rw [Measure.comp_smul, Measure.comp_smul, hmarg k]
  have hscaled := congrArg (fun ρ : ProbabilityMeasure Boundary =>
    (μ Set.univ) • (ρ : Measure Boundary)) hp
  change (μ Set.univ) • ((μ Set.univ)⁻¹ • μ) =
    (μ Set.univ) • ((μ Set.univ)⁻¹ • ν) at hscaled
  simpa only [smul_smul, ENNReal.mul_inv_cancel hc0 hctop, one_smul] using hscaled

theorem integral_link_finite {K : AdjacentLinks} {links : BoundaryLinks}
    (h : HasFellerBoundary K links) (μ : Measure Boundary) [IsFiniteMeasure μ]
    (k : ℕ) (f : C₀(Chamber (k + 1), ℝ)) :
    (∫ x, f x ∂((links k) ∘ₘ μ)) = ∫ w, linkOperator h k f w ∂μ := by
  let := (h.2.1 k).1
  rw [Measure.comp_eq_comp_const_apply]
  have hf : Integrable (f : Chamber (k + 1) → ℝ)
      (((links k).comp (Kernel.const Unit μ)) ()) := f.toBCF.integrable _
  rw [Kernel.integral_comp hf]
  exact integral_congr_ae (Filter.Eventually.of_forall fun w =>
    (linkOperator_apply h k f w).symm)

/-- Hahn–Banach detects density by the annihilator of a linear subspace. -/
theorem submodule_dense_of_annihilator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Submodule ℝ E)
    (hS : ∀ L : E →L[ℝ] ℝ, (∀ x ∈ S, L x = 0) → L = 0) : Dense (S : Set E) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  apply top_unique
  intro x _
  by_contra hx
  let C := S.topologicalClosure
  let : IsClosed (C : Set E) := S.isClosed_topologicalClosure
  have hqx : C.mkQ x ≠ 0 := by
    intro hz
    exact hx ((Submodule.Quotient.mk_eq_zero C).mp hz)
  obtain ⟨L, _, hL⟩ := exists_dual_vector ℝ (C.mkQ x) (norm_ne_zero_iff.mpr hqx)
  have hzero : L.comp C.mkQL = 0 := by
    apply hS
    intro y hy
    have hqy : C.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero C).mpr (S.le_topologicalClosure hy)
    simp only [ContinuousLinearMap.comp_apply, Submodule.mkQL_apply, hqy, map_zero]
  have heq : L (C.mkQ x) = 0 := congrArg (fun A : E →L[ℝ] ℝ => A x) hzero
  exact hqx (norm_eq_zero.mp (hL.symm.trans heq))

instance chamber_locallyCompactSpace (n : ℕ) : LocallyCompactSpace (Chamber n) :=
  (isClosed_monotone (α := ℝ) (β := Fin n)).locallyCompactSpace

/-- The nested finite-level lifted spaces are dense in the boundary `C₀` space. -/
theorem liftedUnion_dense {K : AdjacentLinks} {links : BoundaryLinks}
    (h : HasFellerBoundary K links) : Dense (liftedUnion h) := by
  let S := ⨆ k, liftedSubspace h k
  have hSset : (S : Set C₀(Boundary, ℝ)) = liftedUnion h :=
    Submodule.coe_iSup_of_directed _ (liftedSubspace_mono h).directed_le
  rw [← hSset]
  apply submodule_dense_of_annihilator S
  intro L hL
  obtain ⟨μ, ν, hμ, hν, hrep⟩ := exists_signed_measure_representation L
  let := hμ
  let := hν
  have hmarg : ∀ k, (links k) ∘ₘ μ = (links k) ∘ₘ ν := by
    intro k
    let := (h.2.1 k).1
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    have hgmem : linkOperator h k (compactToC0 f) ∈ S :=
      (le_iSup (liftedSubspace h) k) ⟨compactToC0 f, rfl⟩
    have hz := hL _ hgmem
    have heq := sub_eq_zero.mp ((hrep (linkOperator h k (compactToC0 f))).symm.trans hz)
    exact (integral_link_finite h μ k (compactToC0 f)).trans
      (heq.trans (integral_link_finite h ν k (compactToC0 f)).symm)
  have hμν := finiteMeasure_ext h hmarg
  ext f
  rw [hrep, hμν, sub_self]
  rfl

/-- The Borodin–Olshanski specialization, with all lifting steps discharged. -/
theorem boundaryLiftingInput : BoundaryLiftingInput := by
  intro K links P h hP hF
  exact existsUnique_feller_lift_of_dense h hP hF (liftedUnion_dense h)

end BoundaryLift

end HuaPickrell
