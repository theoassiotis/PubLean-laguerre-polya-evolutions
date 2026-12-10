import ISDE.Equilibrium




open Filter MeasureTheory
open scoped Topology

namespace ISDE

/-- Theorem 1.3. Uniqueness is of the Feller semigroup with the stated approximation. -/
def Theorem1_3 : Prop :=
  ∀ (η : ℝ) (F : FiniteSystem η), ∃! P : MarkovSemigroup OmegaPlus,
    IsFeller P ∧ ∃ Q : PathFamily P, IsScalingLimit F Q

/-- Theorem 1.4. Uniqueness of continuity of the total mass is within the family
of projections from admissible gamma lifts of the fixed labelled configuration. -/
def Theorem1_4 : Prop :=
  ∀ (η : ℝ) (F : FiniteSystem η) (P : MarkovSemigroup OmegaPlus) (Q : PathFamily P),
    IsFeller P → IsScalingLimit F Q →
    ∀ a : OmegaPlus, IsStrict (particles a) →
      let ν := projectedLaw (pointLaw Q a)
      IsISDELaw η ν ∧
      (∀ b : OmegaPlus, particles b = particles a → gamma b ≠ gamma a →
        projectedLaw (pointLaw Q b) ≠ ν) ∧
      ((∀ᵐ p ∂(ν : Measure (Path WPlus)), Continuous (fun t : Time => mass (p t))) ↔ MassIsExact a) ∧
      (MassIsExact a → HasProjectedMarkovProperty ν)

/-- Theorem 1.7. The initial probability law is arbitrary on the enhanced state. -/
def Theorem1_7 : Prop :=
  ∀ (η : ℝ), -1 < η →
    ∀ (F : FiniteSystem η) (P : MarkovSemigroup OmegaPlus) (Q : PathFamily P),
      IsFeller P → IsScalingLimit F Q → ∀ M : BesselEquilibrium η,
        (∀ κ : ProbabilityMeasure OmegaPlus,
          Tendsto (fun t => timeLaw (pathLaw Q κ) t) atTop (𝓝 M.enhanced)) ∧
        IsInvariant P M.enhanced ∧
        ∀ μ : ProbabilityMeasure OmegaPlus, IsInvariant P μ → μ = M.enhanced

/-- Theorem 1.9. The marginal condition at all times singles out one initial
enhanced law among lifts of the ordered inverse-Bessel law. -/
def Theorem1_9 : Prop :=
  ∀ (η : ℝ), -1 < η →
    ∀ (F : FiniteSystem η) (P : MarkovSemigroup OmegaPlus) (Q : PathFamily P),
      IsFeller P → IsScalingLimit F Q → ∀ (M : BesselEquilibrium η)
        (m : ProbabilityMeasure OmegaPlus), particleLaw m = M.inverseBessel →
          let ν := projectedLaw (pathLaw Q m)
          timeLaw ν 0 = M.inverseBessel ∧ IsISDELaw η ν ∧
            ((∀ t : Time, timeLaw ν t = M.inverseBessel) ↔ m = M.enhanced)

end ISDE
