module

public import LaguerreGeneral.Imports

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace LaguerreGeneral

noncomputable def dixonAndersonDensityExpr (n : ℕ) (θ : ℝ)
    (x : Fin (n + 1) → ℝ) (y : Fin n → ℝ) : ℝ :=
  (Real.Gamma (θ * ((n : ℝ) + 1)) / Real.Gamma θ ^ (n + 1)) *
    (∏ i : Fin (n + 1), ∏ j ∈ Finset.univ.filter (fun j => i < j),
      (x j - x i) ^ (1 - 2 * θ)) *
    (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j), (y j - y i)) *
    (∏ i : Fin n, ∏ j : Fin (n + 1), |y i - x j| ^ (θ - 1))

end LaguerreGeneral
