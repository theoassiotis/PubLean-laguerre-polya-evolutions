module

public import LaguerreGeneral.Imports
public import LaguerreGeneral.Frozen.Partial

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace LaguerreGeneral

noncomputable def jackDifferentialExpr (n : ℕ) (θ : ℝ)
    (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, (x i) ^ (2 : ℕ) * partialExpr n i (partialExpr n i f) x) +
    2 * θ * ∑ i : Fin n,
      (∑ j ∈ Finset.univ.erase i, (x i) ^ (2 : ℕ) / (x i - x j)) *
        partialExpr n i f x

end LaguerreGeneral
