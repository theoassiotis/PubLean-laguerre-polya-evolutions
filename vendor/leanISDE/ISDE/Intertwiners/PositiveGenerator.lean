import ISDE.Approximation.UniformSplineProof
import ISDE.Intertwiners.GeneratorCore
import ISDE.Intertwiners.LinkDensity
import ISDE.Intertwiners.PositiveFiniteLinks
import ISDE.Intertwiners.FellerNormContinuity
import ISDE.Intertwiners.SemigroupApproximation

/-! Apply the generator approximation of Proposition 2.28 to the
positive-chamber links and the unscaled embedding of arXiv:2408.00717v2. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ZeroAtInfty ProbabilityTheory

namespace ISDE

open Approximation

variable (P : ∀ n, MarkovSemigroup (WFin (n+1)))
variable (hP : ∀ n t, positiveDALink n ∘ₖ (P (n+1)).kernel t =
    (P n).kernel t ∘ₖ positiveDALink n)

/-- The positive-boundary semigroup attached to the coherent finite family. -/
noncomputable def positiveBoundarySemigroup : MarkovSemigroup OmegaPlus :=
  positiveOrbitalProbabilityBoundary.boundaryMarkovSemigroup P hP

theorem positiveBoundarySemigroup_isFeller (hF : ∀ n, IsFeller (P n)) :
    IsFeller (positiveBoundarySemigroup P hP) :=
  positiveOrbitalProbabilityBoundary.boundaryMarkovSemigroup_isFeller_of_dense hP
    preservesC0_positiveBoundaryLink hF dense_positiveBoundaryLinkTests

variable (hF : ∀ n, IsFeller (P n))

local notation "H" => positiveBoundarySemigroup_isFeller P hP hF

/-- The core in (30) on the positive boundary, once the finite and
boundary generator resolvents are available. -/
theorem positiveBoundarySemigroup_generator_core_of_resolvents
    (C : ∀ n, Submodule ℝ C₀(WFin (n+1), ℝ))
    (hC : ∀ n, IsGeneratorCore (hF n).operator (C n)) {c : ℝ}
    (R : GeneratorResolvent (H).operator c)
    (Rn : ∀ n, GeneratorResolvent (hF n).operator c) :
    IsGeneratorCore (H).operator
      (linkedCore (fun n => c0Kernel (positiveBoundaryLink n) (preservesC0_positiveBoundaryLink n)) C) := by
  apply isGeneratorCore_linkedCore_of_resolvents (fun n => (hF n).operator) (H).operator _ C
    (fun n t => (hF n).operator_intertwines H (positiveBoundaryLink n)
      (preservesC0_positiveBoundaryLink n) t
      (positiveOrbitalProbabilityBoundary.boundaryMarkovSemigroup_intertwines P hP t n))
    dense_positiveBoundaryLinkTests hC R Rn

/-- Lemma 2.9 for the positive boundary. The Feller assumptions supply
the norm continuity and the resolvents at parameter one. -/
theorem positiveBoundarySemigroup_generator_core
    (C : ∀ n, Submodule ℝ C₀(WFin (n+1), ℝ))
    (hC : ∀ n, IsGeneratorCore (hF n).operator (C n)) :
    IsGeneratorCore (H).operator
      (linkedCore (fun n => c0Kernel (positiveBoundaryLink n) (preservesC0_positiveBoundaryLink n)) C) :=
  positiveBoundarySemigroup_generator_core_of_resolvents P hP hF C hC
    (H).generatorResolvent_one (fun n => (hF n).generatorResolvent_one)

/-- The two sup-norm limits in Proposition 2.28 for a single linked
finite-level generator value. The same corner is applied to the test
and its generator value, along the cofinal ranks `n+k+1`. -/
theorem positive_linked_generator_approximation
    (hfinite : FiniteOrderedWindowSplineIdentity) (hboundary : GaussianBoundaryOrderedSplineIdentity)
    (k : ℕ) {f g : C₀(WFin (k+1), ℝ)} (hf : HasGeneratorValue (hF k).operator f g) :
    let J := c0Kernel (positiveBoundaryLink k) (preservesC0_positiveBoundaryLink k)
    let Jn := fun n => c0Kernel (positiveFiniteDACorner k (n+k) (Nat.le_add_left k n))
      (preservesC0_positiveFiniteDACorner k (n+k) (Nat.le_add_left k n))
    HasGeneratorValue (H).operator (J f) (J g) ∧
      (∀ n, HasGeneratorValue (hF (n+k)).operator (Jn n f) (Jn n g)) ∧
      Tendsto (fun n => ‖Jn n f - pullbackUnscaled (Nat.succ_pos (n+k)) (J f)‖) atTop (𝓝 0) ∧
      Tendsto (fun n => ‖Jn n g - pullbackUnscaled (Nat.succ_pos (n+k)) (J g)‖) atTop (𝓝 0) := by
  dsimp only
  refine ⟨hf.intertwine _ (fun t => (hF k).operator_intertwines H _ _ t
    (positiveOrbitalProbabilityBoundary.boundaryMarkovSemigroup_intertwines P hP t k)), ?_, ?_, ?_⟩
  · intro n
    exact hf.intertwine _ (fun t => (hF k).operator_intertwines (hF (n+k)) _ _ t
      (positiveFiniteDACorner_intertwines P hP k (n+k) (Nat.le_add_left k n) t))
  · exact tendsto_positiveDACorner_c0_norm_of_densities hfinite hboundary k f
  · exact tendsto_positiveDACorner_c0_norm_of_densities hfinite hboundary k g

include hP in
/-- Corollary 2.29 for a linked finite test, including replacement by
elements of the finite cores along the same ranks. -/
theorem positive_linked_generator_core_approximation
    (hfinite : FiniteOrderedWindowSplineIdentity) (hboundary : GaussianBoundaryOrderedSplineIdentity)
    (C : ∀ n, Submodule ℝ C₀(WFin (n+1), ℝ))
    (hC : ∀ n, IsGeneratorCore (hF n).operator (C n))
    (k : ℕ) {f g : C₀(WFin (k+1), ℝ)} (hf : HasGeneratorValue (hF k).operator f g) :
    let J := c0Kernel (positiveBoundaryLink k) (preservesC0_positiveBoundaryLink k)
    ApproximatesGeneratorGraph (fun n => (hF (n+k)).operator) (fun n => C (n+k))
      (fun n => pullbackUnscaledCLM (Nat.succ_pos (n+k))) (J f) (J g) := by
  obtain ⟨_, hgen, hfun, hlim⟩ := positive_linked_generator_approximation P hP hF hfinite hboundary k hf
  exact approximatesGeneratorGraph_of_domain (fun n => hC (n+k)) _ _ hgen hfun hlim

include hP in
private theorem positive_linked_generator_core_approximation_all_levels
    (hfinite : FiniteOrderedWindowSplineIdentity) (hboundary : GaussianBoundaryOrderedSplineIdentity)
    (C : ∀ n, Submodule ℝ C₀(WFin (n+1), ℝ))
    (hC : ∀ n, IsGeneratorCore (hF n).operator (C n))
    (k : ℕ) {f g : C₀(WFin (k+1), ℝ)} (hf : HasGeneratorValue (hF k).operator f g) :
    let J := c0Kernel (positiveBoundaryLink k) (preservesC0_positiveBoundaryLink k)
    ApproximatesGeneratorGraph (fun n => (hF n).operator) C
      (fun n => pullbackUnscaledCLM (Nat.succ_pos n)) (J f) (J g) := by
  let J := c0Kernel (positiveBoundaryLink k) (preservesC0_positiveBoundaryLink k)
  let A (u : C₀(WFin (k+1), ℝ)) (N : ℕ) : C₀(WFin (N+1), ℝ) :=
    if hk : k ≤ N then
      c0Kernel (positiveFiniteDACorner k N hk) (preservesC0_positiveFiniteDACorner k N hk) u
    else 0
  have hA (N : ℕ) : HasGeneratorValue (hF N).operator (A f N) (A g N) := by
    by_cases h : k ≤ N
    · simp only [A, dite_eq_left h]
      exact hf.intertwine _ (fun t => (hF k).operator_intertwines (hF N) _ _ t
        (positiveFiniteDACorner_intertwines P hP k N h t))
    · simp only [A, dite_eq_right h]
      exact HasGeneratorValue.zero (hF N).operator
  have hlim (u : C₀(WFin (k+1), ℝ)) :
      Tendsto (fun N => ‖A u N - pullbackUnscaledCLM (Nat.succ_pos N) (J u)‖) atTop (𝓝 0) := by
    apply (tendsto_add_atTop_iff_nat k).mp
    simpa only [A, J, dite_eq_left (Nat.le_add_left k _), pullbackUnscaledCLM_apply] using
      tendsto_positiveDACorner_c0_norm_of_densities hfinite hboundary k u
  exact approximatesGeneratorGraph_of_domain hC (A f) (A g) hA (hlim f) (hlim g)

/-- The positive generator graph is approximated on the full span of
linked core tests, with an approximant in the finite core at every level.
The finite cores are the additional premise of Corollary 2.29. -/
theorem positive_generator_approximation_on_linkedCore
    (hfinite : FiniteOrderedWindowSplineIdentity) (hboundary : GaussianBoundaryOrderedSplineIdentity)
    (C : ∀ n, Submodule ℝ C₀(WFin (n+1), ℝ))
    (hC : ∀ n, IsGeneratorCore (hF n).operator (C n))
    {f g : C₀(OmegaPlus, ℝ)}
    (hf : f ∈ linkedCore (fun n => c0Kernel (positiveBoundaryLink n) (preservesC0_positiveBoundaryLink n)) C)
    (hgen : HasGeneratorValue (H).operator f g) :
    ApproximatesGeneratorGraph (fun n => (hF n).operator) C
      (fun n => pullbackUnscaledCLM (Nat.succ_pos n)) f g := by
  suffices ∃ v, HasGeneratorValue (H).operator f v ∧
      ApproximatesGeneratorGraph (fun n => (hF n).operator) C
        (fun n => pullbackUnscaledCLM (Nat.succ_pos n)) f v by
    obtain ⟨v, hv, h⟩ := this
    exact (hv.unique hgen) ▸ h
  clear hgen
  induction hf using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨k, a, ha, rfl⟩ := hu
    obtain ⟨b, hb⟩ := mem_generatorDomain_iff.mp ((hC k).1 ha)
    have h := (positive_linked_generator_approximation P hP hF hfinite hboundary k hb).1
    exact ⟨_, h, positive_linked_generator_core_approximation_all_levels P hP hF hfinite hboundary C hC k hb⟩
  | zero =>
    exact ⟨0, HasGeneratorValue.zero _, ApproximatesGeneratorGraph.zero _ _ _⟩
  | add u v _ _ hu hv =>
    obtain ⟨a, ha, hra⟩ := hu
    obtain ⟨b, hb, hrb⟩ := hv
    exact ⟨a+b, ha.add hb, hra.add hrb⟩
  | smul r u _ hu =>
    obtain ⟨a, ha, hra⟩ := hu
    exact ⟨r • a, ha.smul r, hra.smul r⟩

set_option maxHeartbeats 1200000 in
/-- The shift-one resolvents converge uniformly after pulling tests back
to the finite positive chambers. -/
theorem positive_generator_resolvent_tendsto
    (hfinite : FiniteOrderedWindowSplineIdentity) (hboundary : GaussianBoundaryOrderedSplineIdentity)
    (C : ∀ n, Submodule ℝ C₀(WFin (n+1), ℝ))
    (hC : ∀ n, IsGeneratorCore (hF n).operator (C n)) (f : C₀(OmegaPlus, ℝ)) :
    let π := fun n => pullbackUnscaledCLM (Nat.succ_pos n)
    Tendsto (fun n => ‖(hF n).generatorResolvent_one.map (π n f) -
      π n ((H).generatorResolvent_one.map f)‖) atTop (𝓝 0) := by
  dsimp only
  exact tendsto_resolvent_of_approximatesGeneratorCore
    (π := fun n => pullbackUnscaledCLM (Nat.succ_pos n)) (H).generatorResolvent_one
    (fun n => (hF n).generatorResolvent_one) (H).norm_generatorResolvent_one_apply_le
    (fun n => (hF n).norm_generatorResolvent_one_apply_le) (fun n => norm_pullbackUnscaled_le (Nat.succ_pos n))
    (positiveBoundarySemigroup_generator_core P hP hF C hC)
    (fun _ hf _ hg => positive_generator_approximation_on_linkedCore P hP hF hfinite hboundary C hC hf hg) f

set_option maxHeartbeats 1200000 in
/-- The semigroup limit in Corollary 2.29 for the positive chambers.
For each time and test, convergence is uniform over the unscaled rows. -/
theorem positive_semigroup_tendsto
    (hfinite : FiniteOrderedWindowSplineIdentity) (hboundary : GaussianBoundaryOrderedSplineIdentity)
    (C : ∀ n, Submodule ℝ C₀(WFin (n+1), ℝ))
    (hC : ∀ n, IsGeneratorCore (hF n).operator (C n)) (f : C₀(OmegaPlus, ℝ)) (t : Time) :
    let π := fun n => pullbackUnscaledCLM (Nat.succ_pos n)
    Tendsto (fun n => ‖(hF n).operator t (π n f) - π n ((H).operator t f)‖) atTop (𝓝 0) := by
  dsimp only
  exact tendsto_semigroup_of_resolvent
    (π := fun n => pullbackUnscaledCLM (Nat.succ_pos n))
    (H).norm_operator_apply_le (fun n => (hF n).norm_operator_apply_le)
    (H).continuous_operator (fun n => (hF n).continuous_operator)
    (H).operator_add (fun n => (hF n).operator_add)
    (H).operator_zero (fun n => (hF n).operator_zero)
    (fun n => norm_pullbackUnscaled_le (Nat.succ_pos n))
    (H).generatorResolvent_one (fun n => (hF n).generatorResolvent_one)
    (H).norm_generatorResolvent_one_apply_le (fun n => (hF n).norm_generatorResolvent_one_apply_le)
    (positive_generator_resolvent_tendsto P hP hF hfinite hboundary C hC) f t

/-- The fixed-time positive semigroup limit with the corner density
inputs discharged. The finite Feller semigroups must intertwine along the
theta-one links, and their generators must have the specified cores. -/
theorem positive_semigroup_tendsto_of_finite_core
    (C : ∀ n, Submodule ℝ C₀(WFin (n+1), ℝ))
    (hC : ∀ n, IsGeneratorCore (hF n).operator (C n)) (f : C₀(OmegaPlus, ℝ)) (t : Time) :
    let π := fun n => pullbackUnscaledCLM (Nat.succ_pos n)
    Tendsto (fun n => ‖(hF n).operator t (π n f) - π n ((H).operator t f)‖) atTop (𝓝 0) :=
  positive_semigroup_tendsto P hP hF finiteOrderedWindowSplineIdentity
    gaussianBoundaryOrderedSplineIdentity C hC f t

end ISDE
