module

public import HuaPickrell.FiniteFellerTheorem
public import HuaPickrell.FiniteInvariantTheorem
public import HuaPickrell.FiniteLawIdentification
public import HuaPickrell.BoundaryMatrixRealisation

/-! The source intertwining and its boundary Feller and invariant-law conclusions. -/

@[expose] public section

namespace HuaPickrell

universe u

/-- Theorem 5.1, including all closed-chamber starts. -/
theorem theorem51 : Theorem51.{u} :=
  ScalarGauge.theorem51_of_finiteFeller lemma43

 
theorem corollary53 : Corollary53.{u} :=
  BoundaryMatrix.corollary53_of_finite lemma43 proposition44 theorem51

/-- Realized finite Hua–Pickrell semigroups at all positive levels. -/
noncomputable def canonicalFiniteFamily (s : ℂ) : FiniteFamily :=
  fun k => hpMarkovSemigroup s (k + 1) (Nat.succ_pos k)

theorem canonicalFiniteFamily_isFinite (s : ℂ) (k : ℕ) :
    IsFiniteHPSemigroup.{u} s (k + 1) (canonicalFiniteFamily s k) :=
  ⟨_, _, ScalarGauge.isScalarDiffusion_primal s (k + 1),
    canonical_hasHPInteriorDensity s (k + 1) (Nat.succ_pos k),
    realizes_hpMarkovSemigroup s (k + 1) (Nat.succ_pos k)⟩

/-- The actual finite SDE family and the orbital links define the unique
boundary Feller semigroup and the invariant law in the admitted range. -/
theorem canonicalBoundaryHP (s : ℂ) :
    ∃ Q : MarkovSemigroup Boundary,
      IsFeller Q ∧ BoundaryCompatible OrbitalBoundary.orbitalLink (canonicalFiniteFamily s) Q ∧
      (∀ Q' : MarkovSemigroup Boundary,
        IsFeller Q' → BoundaryCompatible OrbitalBoundary.orbitalLink (canonicalFiniteFamily s) Q' → Q' = Q) ∧
      (-(1 / 2 : ℝ) < s.re →
        ∃ μ : MeasureTheory.ProbabilityMeasure Boundary,
          IsBoundaryHPLaw s OrbitalBoundary.orbitalLink μ ∧ IsUniqueInvariant Q μ) :=
  corollary53.{0} s (canonicalFiniteFamily s) OrbitalBoundary.orbitalLink
    (canonicalFiniteFamily_isFinite.{0} s) BoundaryMatrix.orbitalLink_isBoundaryLink

end HuaPickrell
