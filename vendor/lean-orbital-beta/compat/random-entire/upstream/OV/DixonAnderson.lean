module

public import OV.DirichletWeights
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-!
# The Dixon–Anderson link

The link is the law of the ordered roots of the weighted delete-one polynomial,
with symmetric Dirichlet(theta,...,theta) weights constructed from independent
Gamma(theta,1) variables. In the entire-functions paper theta = beta / 2.
No distinctness of the top row is assumed. The density formula is not used.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace OV.Orbital

/-- Root law for any fixed probability measure on the closed weight simplex. -/
noncomputable def rootKernel {N : ℕ} (ν : ProbabilityMeasure (Weights N)) :
    Kernel (Tuple (N + 1)) (Tuple N) :=
  ((Kernel.id : Kernel (Tuple (N + 1)) (Tuple (N + 1))).prod
    (Kernel.const _ (ν : Measure (Weights N)))).map
      (fun p => interlacingRoots p.1 p.2)

instance rootKernel_isMarkovKernel {N : ℕ} (ν : ProbabilityMeasure (Weights N)) :
    IsMarkovKernel (rootKernel ν) := by
  unfold rootKernel
  exact Kernel.IsMarkovKernel.map _ (measurable_interlacingRoots N)

/-- At a fixed top row the kernel is exactly the pushforward under the ordered-root map. -/
theorem rootKernel_apply {N : ℕ} (ν : ProbabilityMeasure (Weights N)) (y : Tuple (N + 1)) :
    rootKernel ν y = (ν : Measure (Weights N)).map (interlacingRoots y) := by
  rw [rootKernel, Kernel.map_apply _ (measurable_interlacingRoots N), Kernel.prod_apply,
    Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (measurable_interlacingRoots N) measurable_prodMk_left]
  rfl

theorem isClosed_interlaces_right {N : ℕ} (y : Tuple (N + 1)) :
    IsClosed {x : Tuple N | Interlaces x y} := by
  simp only [Interlaces, Set.ofPred_forall]
  apply isClosed_iInter
  intro i
  exact (isClosed_le (Tuple.continuous_entry i) continuous_const).inter
    (isClosed_le continuous_const (Tuple.continuous_entry i))

/-- The root law is concentrated on rows interlacing the supplied top row. -/
theorem rootKernel_interlaces {N : ℕ} (ν : ProbabilityMeasure (Weights N)) (y : Tuple (N + 1)) :
    rootKernel ν y {x | Interlaces x y} = 1 := by
  have hm : Measurable (interlacingRoots y) := (measurable_interlacingRoots N).comp measurable_prodMk_left
  rw [rootKernel_apply, Measure.map_apply hm (isClosed_interlaces_right y).measurableSet]
  have he : interlacingRoots y ⁻¹' {x | Interlaces x y} = Set.univ := by
    ext d
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact (interlacingRoots_spec y d).1
  rw [he, measure_univ]

/-- Probability-measure-valued version, for the weak topology. -/
noncomputable def rootProbability {N : ℕ} (ν : ProbabilityMeasure (Weights N)) (y : Tuple (N + 1)) :
    ProbabilityMeasure (Tuple N) :=
  ((diracProba y).prod ν).map (fun p => interlacingRoots p.1 p.2)

theorem rootProbability_toMeasure {N : ℕ} (ν : ProbabilityMeasure (Weights N)) (y : Tuple (N + 1)) :
    (rootProbability ν y : Measure (Tuple N)) = rootKernel ν y := by
  rw [rootKernel_apply]
  change Measure.map (fun p => interlacingRoots p.1 p.2)
    ((Measure.dirac y).prod (ν : Measure (Weights N))) = _
  rw [Measure.dirac_prod, Measure.map_map (measurable_interlacingRoots N) measurable_prodMk_left]
  rfl

/-- Weak continuity of the root law; bounded continuous test integrals are continuous.
This includes all top-row collisions. -/
theorem continuous_rootProbability {N : ℕ} (ν : ProbabilityMeasure (Weights N)) :
    Continuous (rootProbability ν) :=
  (ProbabilityMeasure.continuous_map (continuous_interlacingRoots N)).comp
    (ProbabilityMeasure.continuous_prod.comp (continuous_diracProba.prodMk continuous_const))

/-- The symmetric Dirichlet probability measure at positive theta. -/
noncomputable def dirichletProbability (N : ℕ) (θ : ℝ) (hθ : 0 < θ) : ProbabilityMeasure (Weights N) :=
  ⟨symmetricDirichlet N θ, symmetricDirichlet_isProbabilityMeasure N hθ⟩

/-- AN Definition 1.1: the Dixon–Anderson Markov link from level N+1 to N. -/
noncomputable def dixonAndersonKernel (N : ℕ) (θ : ℝ) (hθ : 0 < θ) :
    Kernel (Tuple (N + 1)) (Tuple N) := rootKernel (dirichletProbability N θ hθ)

instance dixonAndersonKernel_isMarkovKernel (N : ℕ) (θ : ℝ) (hθ : 0 < θ) :
    IsMarkovKernel (dixonAndersonKernel N θ hθ) := rootKernel_isMarkovKernel _

theorem dixonAndersonKernel_apply (N : ℕ) (θ : ℝ) (hθ : 0 < θ) (y : Tuple (N + 1)) :
    dixonAndersonKernel N θ hθ y = (symmetricDirichlet N θ).map (interlacingRoots y) :=
  rootKernel_apply _ _

/-- Direct sampling formula using the independent Gamma vector. -/
theorem dixonAndersonKernel_gamma_sampling (N : ℕ) (θ : ℝ) (hθ : 0 < θ) (y : Tuple (N + 1)) :
    dixonAndersonKernel N θ hθ y =
      (gammaVector N θ).map (fun u => interlacingRoots y (normalizeGammaVector u)) := by
  have hm : Measurable (interlacingRoots y) :=
    (measurable_interlacingRoots N).comp measurable_prodMk_left
  rw [dixonAndersonKernel_apply, symmetricDirichlet,
    Measure.map_map hm (measurable_normalizeGammaVector N)]
  rfl

theorem dixonAndersonKernel_interlaces (N : ℕ) (θ : ℝ) (hθ : 0 < θ) (y : Tuple (N + 1)) :
    dixonAndersonKernel N θ hθ y {x | Interlaces x y} = 1 := rootKernel_interlaces _ _

/-- Continuity in the top row in the topology of weak convergence of probability measures. -/
theorem continuous_dixonAndersonProbability (N : ℕ) (θ : ℝ) (hθ : 0 < θ) :
    Continuous (rootProbability (dirichletProbability N θ hθ)) := continuous_rootProbability _

/-- The convention used in Assiotis Theorem 4.3: theta is beta/2. -/
noncomputable def betaLink (N : ℕ) (β : ℝ) (hβ : 0 < β) :
    Kernel (Tuple (N + 1)) (Tuple N) :=
  dixonAndersonKernel N (β / 2) (div_pos hβ (by norm_num))

end OV.Orbital
