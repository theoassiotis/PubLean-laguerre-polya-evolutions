import ISDE.Intertwiners.HuaPickrellFinite
import ISDE.Intertwiners.SignedOrbitalEquilibrium

/-! The spectral-corner Feller semigroup and coherent invariant law of
Theorem 5.1 in arXiv:2408.00717v2. -/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace ISDE

open OrbitalBeta OrbitalBeta.Draft OrbitalBeta.Foundations

/-- The boundary Hua–Pickrell semigroup on the full signed state space. -/
noncomputable def huaPickrellBoundarySemigroup (s : ℂ) : MarkovSemigroup Omega :=
  signedBoundarySemigroup (huaPickrellFiniteSemigroup s) (huaPickrellFinite_intertwines s)

theorem huaPickrellBoundary_isFeller (s : ℂ) : IsFeller (huaPickrellBoundarySemigroup s) :=
  signedBoundarySemigroup_isFeller (huaPickrellFiniteSemigroup s) (huaPickrellFinite_intertwines s)
    preservesC0_boundaryDACorner (huaPickrellFinite_isFeller s)

theorem huaPickrellBoundary_intertwines (s : ℂ) (t : Time) (n : ℕ) :
    boundaryDACorner n ∘ₖ (huaPickrellBoundarySemigroup s).kernel t =
      (huaPickrellFiniteSemigroup s n).kernel t ∘ₖ boundaryDACorner n :=
  signedOrbitalProbabilityBoundary.boundaryMarkovSemigroup_intertwines
    (huaPickrellFiniteSemigroup s) (huaPickrellFinite_intertwines s) t n

/-- The boundary semigroup is determined by its corner intertwinings at
every finite level and time. -/
theorem huaPickrellBoundary_unique (s : ℂ) (Q : MarkovSemigroup Omega)
    (hQ : ∀ n t, boundaryDACorner n ∘ₖ Q.kernel t =
      (huaPickrellFiniteSemigroup s n).kernel t ∘ₖ boundaryDACorner n) :
    Q = huaPickrellBoundarySemigroup s := by
  have hk : Q.kernel = (huaPickrellBoundarySemigroup s).kernel :=
    funext (signedBoundarySemigroup_kernel_unique (huaPickrellFiniteSemigroup s)
      (huaPickrellFinite_intertwines s) Q hQ)
  suffices h : ∀ A B : MarkovSemigroup Omega, A.kernel = B.kernel → A = B from
    h Q (huaPickrellBoundarySemigroup s) hk
  intro A B
  cases A
  cases B
  intro h
  cases h
  rfl

/-- The invariant law of Theorem 5.1, specified by its finite spectral corners. -/
noncomputable def huaPickrellBoundaryEquilibrium (s : ℂ) (hs : (-1 / 2 : ℝ) < s.re) :
    ProbabilityMeasure Omega :=
  signedOrbitalProbabilityBoundary.identify.symm (huaPickrellCoherentEquilibrium s hs)

theorem huaPickrellBoundaryEquilibrium_marginal (s : ℂ) (hs : (-1 / 2 : ℝ) < s.re) (n : ℕ) :
    boundaryDACorner n ∘ₘ (huaPickrellBoundaryEquilibrium s hs : Measure Omega) =
      (huaPickrellSignedRow s hs n : Measure (Row (n + 1))) :=
  signedCoherentEquilibrium_marginal (huaPickrellCoherentEquilibrium s hs) n

theorem huaPickrellBoundaryEquilibrium_uniqueInvariant (s : ℂ) (hs : (-1 / 2 : ℝ) < s.re) :
    (huaPickrellBoundarySemigroup s).IsInvariant (huaPickrellBoundaryEquilibrium s hs) ∧
      ∀ ν : ProbabilityMeasure Omega, (huaPickrellBoundarySemigroup s).IsInvariant ν →
        ν = huaPickrellBoundaryEquilibrium s hs := by
  let Q := huaPickrellBoundarySemigroup s
  let μ := huaPickrellBoundaryEquilibrium s hs
  have hCorner (ν : ProbabilityMeasure Omega) (t : Time) (n : ℕ) :
      boundaryDACorner n ∘ₘ (Q.lawAfter ν t : Measure Omega) =
        (huaPickrellFiniteSemigroup s n).kernel t ∘ₘ (boundaryDACorner n ∘ₘ (ν : Measure Omega)) := by
    let := Q.markov t
    let := (huaPickrellFiniteSemigroup s n).markov t
    rw [MarkovSemigroup.coe_lawAfter, Measure.comp_assoc,
      huaPickrellBoundary_intertwines, ← Measure.comp_assoc]
  constructor
  · intro t
    apply signedOrbitalProbabilityBoundary.probabilityMeasure_ext
    intro n
    change boundaryDACorner n ∘ₘ (Q.lawAfter μ t : Measure Omega) =
      boundaryDACorner n ∘ₘ (huaPickrellBoundaryEquilibrium s hs : Measure Omega)
    rw [hCorner, huaPickrellBoundaryEquilibrium_marginal]
    exact congrArg ProbabilityMeasure.toMeasure ((huaPickrellFinite_uniqueInvariant s hs n).1 t)
  · intro ν hν
    apply signedOrbitalProbabilityBoundary.probabilityMeasure_ext
    intro n
    change boundaryDACorner n ∘ₘ (ν : Measure Omega) =
      boundaryDACorner n ∘ₘ (huaPickrellBoundaryEquilibrium s hs : Measure Omega)
    rw [huaPickrellBoundaryEquilibrium_marginal]
    let m := (boundaryDACorner n ∘ₘ (ν : Measure Omega)).toProbabilityMeasure
    have hm : (huaPickrellFiniteSemigroup s n).IsInvariant m := by
      intro t
      apply ProbabilityMeasure.toMeasure_injective
      rw [MarkovSemigroup.coe_lawAfter]
      exact (hCorner ν t n).symm.trans
        (congrArg (fun a : ProbabilityMeasure Omega => boundaryDACorner n ∘ₘ (a : Measure Omega))
          (hν t))
    exact congrArg ProbabilityMeasure.toMeasure ((huaPickrellFinite_uniqueInvariant s hs n).2 m hm)

end ISDE
