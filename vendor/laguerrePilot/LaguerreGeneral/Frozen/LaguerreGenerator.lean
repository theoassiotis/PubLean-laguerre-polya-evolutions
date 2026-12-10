module

public import LaguerreGeneral.Imports
public import LaguerreGeneral.Frozen.Partial

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace LaguerreGeneral

noncomputable def laguerreGeneratorExpr (n : ℕ) (d θ : ℝ)
    (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, 2 * x i * partialExpr n i (partialExpr n i f) x) +
    2 * θ * ∑ i : Fin n,
      (d / 2 + ∑ j ∈ Finset.univ.erase i, 2 * x i / (x i - x j)) *
        partialExpr n i f x

end LaguerreGeneral
