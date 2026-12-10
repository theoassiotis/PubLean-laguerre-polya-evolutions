module

public import LaguerreGeneral.Imports
public import LaguerreGeneral.Frozen.Partial

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace LaguerreGeneral

noncomputable def jacobiGeneratorExpr (n : ℕ) (a b θ : ℝ)
    (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, 2 * x i * (1 - x i) *
      partialExpr n i (partialExpr n i f) x) +
    2 * θ * ∑ i : Fin n,
      (a - (a + b) * x i +
        ∑ j ∈ Finset.univ.erase i, 2 * x i * (1 - x i) / (x i - x j)) *
        partialExpr n i f x

end LaguerreGeneral
