module

public import InverseWishart.Kernels

 

@[expose] public section

open scoped ENNReal
open MeasureTheory ProbabilityTheory

namespace InverseWishart.Draft

/-- Proposition 2.3, with both ranks positive. -/
def MatrixCornerConsistency : Prop :=
  ∀ ν : ℝ, -1 < ν → ∀ N : ℕ, 0 < N →
    (finiteInverseWishart ν (N + 1)).map (restrictCorner (Nat.le_succ N)) =
      finiteInverseWishart ν N

/-- Proposition 2.3 and its projective-limit construction in Section 1.3. -/
def InverseWishartExistence : Prop :=
  ∀ ν : ℝ, -1 < ν → ∃! M : ProbabilityMeasure InfiniteHermitian, IsInverseWishart ν M

/-- Theorem 1.1, in a measurable-kernel formulation. -/
def OVClassification : Prop :=
  (∃! κ : Kernel Omega InfiniteHermitian, IsOVFamily κ) ∧
  ∀ κ : Kernel Omega InfiniteHermitian, IsOVFamily κ →
    ∀ μ : Measure InfiniteHermitian, IsProbabilityMeasure μ → UnitarilyInvariant μ → Ergodic μ →
      ∃! ω : Omega, κ ω = μ

/-- The existence, uniqueness and recovery assertions of Theorem 3.2.
Weak convergence of the finite-rank pushforwards is a separate consequence. -/
def OVErgodicApproximation : Prop :=
  ∀ (κ : Kernel Omega InfiniteHermitian), IsOVFamily κ →
    ∀ M : ProbabilityMeasure InfiniteHermitian, UnitarilyInvariant (M : Measure InfiniteHermitian) →
      ∃ m : ProbabilityMeasure Omega, IsSpectralMixing κ M m ∧
        (∀ m', IsSpectralMixing κ M m' → m' = m) ∧
        ∃ r : InfiniteHermitian → Omega, Measurable r ∧
          (∀ᵐ A ∂(M : Measure InfiniteHermitian), Recovers A (r A)) ∧
          (M : Measure InfiniteHermitian).map r = (m : Measure Omega)

/-- Theorem 1.6, including the witness that the identified measure mixes to the inverse Wishart law. -/
def Theorem1_6 : Prop :=
  ∀ ν : ℝ, -1 < ν →
    ∃ M : ProbabilityMeasure InfiniteHermitian, IsInverseWishart ν M ∧
      ∃ κ : Kernel Omega InfiniteHermitian, IsOVFamily κ ∧
        ∃ m : ProbabilityMeasure Omega, IsSpectralMixing κ M m ∧
          (∀ m', IsSpectralMixing κ M m' → m' = m) ∧
          (m : Measure Omega) omegaPlusZero = 1 ∧
          HasDeterminantalPositiveSpectrum m (inverseBesselKernel ν)

end InverseWishart.Draft
