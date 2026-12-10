import ISDE.Intertwiners.SignedOrbitalGenerator
import ISDE.Intertwiners.SignedBoundaryLinkEscape
import ISDE.Intertwiners.BoundaryEquilibrium
import ISDE.Theorem1_3Reduction

/-! The coherent equilibrium and its attraction in Theorems 5.1 and
5.3, consuming the finite signed equilibrium conclusions. -/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory ZeroAtInfty

namespace ISDE

open OrbitalBeta OrbitalBeta.Draft OrbitalBeta.Foundations

variable (Pn : ∀ n, MarkovSemigroup (Row (n + 1)))
  (hP : ∀ n t, dixonAnderson (.finite Approximation.thetaOne) n ∘ₖ (Pn (n + 1)).kernel t =
    (Pn n).kernel t ∘ₖ dixonAnderson (.finite Approximation.thetaOne) n)

local notation "P∞" => signedBoundarySemigroup Pn hP

/-- The intertwining comparison determines every signed boundary
transition kernel. This uniqueness scope is that of Theorem 5.1. -/
theorem signedBoundarySemigroup_kernel_unique (P : MarkovSemigroup Omega)
    (hQ : ∀ n t, boundaryDACorner n ∘ₖ P.kernel t = (Pn n).kernel t ∘ₖ boundaryDACorner n)
    (t : Time) :
    P.kernel t = P∞.kernel t :=
  signedOrbitalProbabilityBoundary.boundaryMarkovSemigroup_unique Pn hP P hQ t

variable (Fn : ∀ n, IsFeller (Pn n))
  (m : CoherentFamily (E := fun n => Row (n + 1))
    (fun n => dixonAnderson (.finite Approximation.thetaOne) n))

local notation "μ∞" => signedOrbitalProbabilityBoundary.identify.symm m

/-- The exact finite marginals of the coherent signed equilibrium. -/
theorem signedCoherentEquilibrium_marginal (n : ℕ) :
    boundaryDACorner n ∘ₘ μ∞.toMeasure = (m.val n).toMeasure := by
  have h := signedOrbitalProbabilityBoundary.identify_apply μ∞ n
  rw [MeasurableEquiv.apply_symm_apply] at h
  exact h.symm

variable (hFinite : ∀ n (ρ : ProbabilityMeasure (Row (n+1))),
  Tendsto ((Pn n).lawAfter ρ) atTop (𝓝 (m.val n)))

include Fn hFinite in
/-- The coherent signed law is invariant and is the unique invariant
probability. It attracts every initial signed boundary probability. -/
theorem signedCoherentEquilibrium_isInvariant_and_attracts :
    P∞.IsInvariant μ∞ ∧
      (∀ ρ, P∞.IsInvariant ρ → ρ = μ∞) ∧
      ∀ ρ, Tendsto (P∞.lawAfter ρ) atTop (𝓝 μ∞) := by
  obtain ⟨⟨a, ha, hUnique⟩, hConv⟩ :=
    signedOrbitalProbabilityBoundary.boundary_equilibrium Pn hP preservesC0_boundaryDACorner Fn m
      (fun ν n => hFinite n (ν.val n))
  have hConst (t : Time) : P∞.lawAfter a t = a :=
    ha t
  have hSame : a = μ∞ := by
    have hF : Tendsto (fun t => P∞.lawAfter a t) atTop (𝓝 a) := by
      simp_rw [hConst]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hF (hConv a)
  refine ⟨hSame ▸ ha, fun ρ hρ => (hUnique ρ hρ).trans hSame, hConv⟩

include Fn hFinite in
/-- The equilibrium assertion of Theorem 5.3 transported to actual
canonical continuous-path time marginals. -/
theorem tendsto_signedTimeLaw_coherentEquilibrium (Q : PathFamily P∞) (ρ : ProbabilityMeasure Omega) :
    Tendsto (fun t => timeLaw (pathLaw Q ρ) t) atTop (𝓝 μ∞) := by
  simp_rw [timeLaw_eq_lawAfter (signedBoundarySemigroup_isFeller Pn hP preservesC0_boundaryDACorner Fn) Q]
  exact (signedCoherentEquilibrium_isInvariant_and_attracts Pn hP Fn m hFinite).2.2 ρ

include Fn in
/-- The signed equilibrium adapter can consume finite convergence stated
from deterministic rows. The initial boundary probability is arbitrary. -/
theorem tendsto_signedTimeLaw_coherentEquilibrium_of_point_tendsto
    (hPoint : ∀ n (x : Row (n+1)), Tendsto (fun t : Time =>
      let _ := (Pn n).markov t
      ((Pn n).kernel t x).toProbabilityMeasure) atTop (𝓝 (m.val n)))
    (Q : PathFamily P∞) (ρ : ProbabilityMeasure Omega) :
    Tendsto (fun t => timeLaw (pathLaw Q ρ) t) atTop (𝓝 μ∞) :=
  tendsto_signedTimeLaw_coherentEquilibrium Pn hP Fn m
    (fun n => lawAfter_tendsto_of_point_tendsto (Fn n) (m.val n) (hPoint n)) Q ρ

end ISDE
