import ISDE.Finite.HuaPickrellFiniteGenerator
import ISDE.Intertwiners.HuaPickrellBoundary
import ISDE.Intertwiners.HuaPickrellFinitePath
import ISDE.Intertwiners.SignedOrbitalPathFamily

/-! The continuous dynamical Cauchy process and the convergence assertions
of Theorem 5.3 in arXiv:2408.00717v2. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory Topology ZeroAtInfty

namespace ISDE

open OrbitalBeta.Draft
open ISDE.Finite (huaPickrellSymmetricTests)

/-- Theorem 5.1 together with the continuous realization of its associated
process. Uniqueness of the Feller semigroup is among semigroups satisfying
the stated corner intertwinings. -/
def Theorem5_1 : Prop :=
  ∀ s : ℂ,
    (∀ n t, OrbitalBeta.dixonAnderson (.finite Approximation.thetaOne) n ∘ₖ
      (huaPickrellFiniteSemigroup s (n + 1)).kernel t =
        (huaPickrellFiniteSemigroup s n).kernel t ∘ₖ
          OrbitalBeta.dixonAnderson (.finite Approximation.thetaOne) n) ∧
    ∃ P : MarkovSemigroup Omega, IsFeller P ∧
      (∀ n t, boundaryDACorner n ∘ₖ P.kernel t =
        (huaPickrellFiniteSemigroup s n).kernel t ∘ₖ boundaryDACorner n) ∧
      (∀ P' : MarkovSemigroup Omega, IsFeller P' →
        (∀ n t, boundaryDACorner n ∘ₖ P'.kernel t =
          (huaPickrellFiniteSemigroup s n).kernel t ∘ₖ boundaryDACorner n) → P' = P) ∧
      Nonempty (PathFamily P) ∧
      ∀ hs : (-1 / 2 : ℝ) < s.re, ∃ μ : ProbabilityMeasure Omega,
        (∀ n, boundaryDACorner n ∘ₘ (μ : Measure Omega) =
          (huaPickrellSignedRow s hs n : Measure (Row (n + 1)))) ∧
        P.IsInvariant μ ∧ (∀ ν : ProbabilityMeasure Omega, P.IsInvariant ν → ν = μ) ∧
        ∀ ν : ProbabilityMeasure Omega, (∀ n, boundaryDACorner n ∘ₘ (ν : Measure Omega) =
          (huaPickrellSignedRow s hs n : Measure (Row (n + 1)))) → ν = μ

/-- The path-space and equilibrium conclusions of Theorem 5.3. The finite
path law uses (140) and the embedding (40), with no change of time. -/
def Theorem5_3 : Prop :=
  ∀ s : ℂ, ∃ Q : PathFamily (huaPickrellBoundarySemigroup s),
    (∀ (ω : Omega) (x : ∀ n, Row (n + 1)),
      Tendsto (fun n => embedOrbitalRow n (x n)) atTop (𝓝 ω) →
      let ν := fun n => (pointLaw (huaPickrellFinitePathFamily s n) (x n)).map
        (embeddedPath (embedOrbitalRowMap n))
      let μ := pointLaw Q ω
      Tendsto ν atTop (𝓝 μ) ∧ ∃ c : ProbabilityMeasure ((ℕ → Path Omega) × Path Omega),
        (∀ n, c.map (fun p => p.1 n) = ν n) ∧ c.map Prod.snd = μ ∧
        ∀ᵐ p ∂c.toMeasure, ∀ T : Time,
          Tendsto (fun n => sSup ((fun t => orbitalCubicDistance (p.1 n t) (p.2 t)) '' Icc 0 T))
            atTop (𝓝 0)) ∧
    ∀ (hs : (-1 / 2 : ℝ) < s.re) (ρ : ProbabilityMeasure Omega),
      Tendsto (fun t => timeLaw (pathLaw Q ρ) t) atTop (𝓝 (huaPickrellBoundaryEquilibrium s hs))

variable (s : ℂ)
  (hCore : ∀ n, IsGeneratorCore (huaPickrellFinite_isFeller s n).operator (huaPickrellSymmetricTests (n + 1)))

/-- The continuous strong Markov realization of the semigroup in Theorem 5.1. -/
noncomputable def huaPickrellBoundaryPathFamily : PathFamily (huaPickrellBoundarySemigroup s) :=
  signedOrbitalBoundaryPathFamily (huaPickrellFiniteSemigroup s) (huaPickrellFinite_intertwines s)
    (huaPickrellFinite_isFeller s) (huaPickrellFinitePathFamily s)
    (fun n => huaPickrellSymmetricTests (n + 1)) hCore

/-- A probability law of continuous paths with the prescribed initial law
and the boundary Markov transitions is uniquely determined on that path space. -/
theorem huaPickrellBoundaryPathLaw_unique (ρ : ProbabilityMeasure Omega)
    {μ : ProbabilityMeasure (Path Omega)} (hStart : timeLaw μ 0 = ρ)
    (hMarkov : MarkovOnPathPast (huaPickrellBoundarySemigroup s) μ.toMeasure) :
    μ = pathLaw (huaPickrellBoundaryPathFamily s hCore) ρ := by
  let Q := huaPickrellBoundaryPathFamily s hCore
  let F := huaPickrellBoundary_isFeller s
  exact pathProbability_eq_of_markovOnPathPast F hMarkov
    ((Q.strongMarkov ρ).markovOnPathPast F) (hStart.trans (timeLaw_zero_of_pathLaw Q ρ).symm)

/-- Theorem 2.30 for the actual Hua–Pickrell paths, in the compact-open
continuous topology and from weakly convergent embedded initial laws. -/
theorem tendsto_huaPickrellBoundaryPaths_of_initial_laws
    (ρN : ∀ n, ProbabilityMeasure (Row (n + 1))) {ρ : ProbabilityMeasure Omega}
    (hρ : Tendsto (fun n => (ρN n).map (embedOrbitalRowMap n)) atTop (𝓝 ρ)) :
    Tendsto (embeddedFinitePathLaw (huaPickrellFinitePathFamily s) embedOrbitalRowMap ρN)
      atTop (𝓝 (pathLaw (huaPickrellBoundaryPathFamily s hCore) ρ)) :=
  tendsto_signedEmbeddedFinitePathLaw (huaPickrellFiniteSemigroup s) (huaPickrellFinite_intertwines s)
    (huaPickrellFinite_isFeller s) (huaPickrellFinitePathFamily s)
    (fun n => huaPickrellSymmetricTests (n + 1)) hCore ρN hρ

/-- The point-start limit in Theorem 5.3, with a single coupling giving the
two-sided cubic convergence simultaneously on every compact time interval. -/
theorem tendsto_huaPickrellBoundaryPointPaths_and_cubicCoupling
    (ω : Omega) (x : ∀ n, Row (n + 1))
    (hx : Tendsto (fun n => embedOrbitalRow n (x n)) atTop (𝓝 ω)) :
    let ν := fun n => (pointLaw (huaPickrellFinitePathFamily s n) (x n)).map
      (embeddedPath (embedOrbitalRowMap n))
    let μ := pointLaw (huaPickrellBoundaryPathFamily s hCore) ω
    Tendsto ν atTop (𝓝 μ) ∧ ∃ c : ProbabilityMeasure ((ℕ → Path Omega) × Path Omega),
      (∀ n, c.map (fun p => p.1 n) = ν n) ∧ c.map Prod.snd = μ ∧
      ∀ᵐ p ∂c.toMeasure, ∀ T : Time,
        Tendsto (fun n => sSup ((fun t => orbitalCubicDistance (p.1 n t) (p.2 t)) '' Icc 0 T))
          atTop (𝓝 0) :=
  tendsto_signedEmbeddedPointLaws_and_cubicCoupling
    (huaPickrellFiniteSemigroup s) (huaPickrellFinite_intertwines s)
    (huaPickrellFinite_isFeller s) (huaPickrellFinitePathFamily s)
    (fun n => huaPickrellSymmetricTests (n + 1)) hCore ω x hx

/-- For every admissible equilibrium parameter, deterministic finite attraction
suffices for the convergence from arbitrary initial boundary laws in Theorem 5.3. -/
theorem tendsto_huaPickrellBoundaryTimeLaw_of_finite_point_tendsto
    (hs : (-1 / 2 : ℝ) < s.re)
    (hPoint : ∀ n (x : Row (n + 1)), Tendsto (fun t : Time =>
      let _ := (huaPickrellFiniteSemigroup s n).markov t
      ((huaPickrellFiniteSemigroup s n).kernel t x).toProbabilityMeasure) atTop
        (𝓝 (huaPickrellSignedRow s hs n)))
    (Q : PathFamily (huaPickrellBoundarySemigroup s)) (ρ : ProbabilityMeasure Omega) :
    Tendsto (fun t => timeLaw (pathLaw Q ρ) t) atTop (𝓝 (huaPickrellBoundaryEquilibrium s hs)) :=
  tendsto_signedTimeLaw_coherentEquilibrium_of_point_tendsto
    (huaPickrellFiniteSemigroup s) (huaPickrellFinite_intertwines s)
    (huaPickrellFinite_isFeller s) (huaPickrellCoherentEquilibrium s hs) hPoint Q ρ

/-- Theorem 5.1 and the continuous path realization from the finite cores. -/
theorem theorem5_1_of_finite_cores
    (hCore : ∀ (s : ℂ) n, IsGeneratorCore (huaPickrellFinite_isFeller s n).operator
      (huaPickrellSymmetricTests (n + 1))) :
    Theorem5_1 := by
  intro s
  refine ⟨huaPickrellFinite_intertwines s, huaPickrellBoundarySemigroup s, huaPickrellBoundary_isFeller s,
    fun n t => huaPickrellBoundary_intertwines s t n, fun P' _ hP' => huaPickrellBoundary_unique s P' hP',
    ⟨huaPickrellBoundaryPathFamily s (hCore s)⟩, fun hs => ?_⟩
  have hInv := huaPickrellBoundaryEquilibrium_uniqueInvariant s hs
  refine ⟨huaPickrellBoundaryEquilibrium s hs, huaPickrellBoundaryEquilibrium_marginal s hs,
    hInv.1, hInv.2, fun ν hν => ?_⟩
  apply signedOrbitalProbabilityBoundary.probabilityMeasure_ext
  intro n
  exact (hν n).trans (huaPickrellBoundaryEquilibrium_marginal s hs n).symm

/-- The source's Theorem 5.3 follows from the finite symmetric cores and the
finite matrix convergence to equilibrium. -/
theorem theorem5_3_of_finite_inputs
    (hCore : ∀ (s : ℂ) n, IsGeneratorCore (huaPickrellFinite_isFeller s n).operator
      (huaPickrellSymmetricTests (n + 1)))
    (hPoint : ∀ (s : ℂ) (hs : (-1 / 2 : ℝ) < s.re) n (x : Row (n + 1)),
      Tendsto (fun t : Time =>
        let _ := (huaPickrellFiniteSemigroup s n).markov t
        ((huaPickrellFiniteSemigroup s n).kernel t x).toProbabilityMeasure) atTop
        (𝓝 (huaPickrellSignedRow s hs n))) :
    Theorem5_3 := by
  intro s
  refine ⟨huaPickrellBoundaryPathFamily s (hCore s),
    tendsto_huaPickrellBoundaryPointPaths_and_cubicCoupling s (hCore s), fun hs ρ => ?_⟩
  exact tendsto_huaPickrellBoundaryTimeLaw_of_finite_point_tendsto s hs (hPoint s hs)
    (huaPickrellBoundaryPathFamily s (hCore s)) ρ

/-- The actual continuous dynamical Cauchy process on the full signed
orbital boundary, for all complex parameters. -/
noncomputable def huaPickrellCanonicalBoundaryPathFamily (s : ℂ) :
    PathFamily (huaPickrellBoundarySemigroup s) :=
  huaPickrellBoundaryPathFamily s (Finite.huaPickrellFinite_isGeneratorCore s)

theorem huaPickrellCanonicalBoundaryPathLaw_unique (s : ℂ) (ρ : ProbabilityMeasure Omega)
    {μ : ProbabilityMeasure (Path Omega)} (hStart : timeLaw μ 0 = ρ)
    (hMarkov : MarkovOnPathPast (huaPickrellBoundarySemigroup s) μ.toMeasure) :
    μ = pathLaw (huaPickrellCanonicalBoundaryPathFamily s) ρ :=
  huaPickrellBoundaryPathLaw_unique s (Finite.huaPickrellFinite_isGeneratorCore s) ρ hStart hMarkov

/-- For arbitrary varying finite initial laws, weak convergence of the
embedded starts implies weak convergence of the actual embedded paths. -/
theorem tendsto_huaPickrellCanonicalBoundaryPaths_of_initial_laws (s : ℂ)
    (ρN : ∀ n, ProbabilityMeasure (Row (n + 1))) {ρ : ProbabilityMeasure Omega}
    (hρ : Tendsto (fun n => (ρN n).map (embedOrbitalRowMap n)) atTop (𝓝 ρ)) :
    Tendsto (embeddedFinitePathLaw (huaPickrellFinitePathFamily s) embedOrbitalRowMap ρN)
      atTop (𝓝 (pathLaw (huaPickrellCanonicalBoundaryPathFamily s) ρ)) :=
  tendsto_huaPickrellBoundaryPaths_of_initial_laws s (Finite.huaPickrellFinite_isGeneratorCore s) ρN hρ

theorem tendsto_huaPickrellCanonicalBoundaryTimeLaw (s : ℂ)
    (hs : (-1 / 2 : ℝ) < s.re) (ρ : ProbabilityMeasure Omega) :
    Tendsto (fun t => timeLaw (pathLaw (huaPickrellCanonicalBoundaryPathFamily s) ρ) t)
      atTop (𝓝 (huaPickrellBoundaryEquilibrium s hs)) :=
  tendsto_huaPickrellBoundaryTimeLaw_of_finite_point_tendsto s hs
    (Finite.huaPickrellFinite_tendsto_equilibrium s hs) (huaPickrellCanonicalBoundaryPathFamily s) ρ

theorem theorem5_1 : Theorem5_1 :=
  theorem5_1_of_finite_cores Finite.huaPickrellFinite_isGeneratorCore

theorem theorem5_3 : Theorem5_3 :=
  theorem5_3_of_finite_inputs Finite.huaPickrellFinite_isGeneratorCore
    Finite.huaPickrellFinite_tendsto_equilibrium

end ISDE
