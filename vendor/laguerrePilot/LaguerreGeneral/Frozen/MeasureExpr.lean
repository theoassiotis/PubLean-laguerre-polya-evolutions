module

public import LaguerreGeneral.Imports
public import LaguerreGeneral.Frozen.DensityExpr
public import LaguerreGeneral.Frozen.InterlacingRegion

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace LaguerreGeneral

noncomputable def dixonAndersonMeasureExpr (n : ℕ) (θ : ℝ)
    (x : Fin (n + 1) → ℝ) : Measure (Fin n → ℝ) :=
  ((volume : Measure (Fin n → ℝ)).restrict (interlacingRegion n x)).withDensity
    (fun y => ENNReal.ofReal (dixonAndersonDensityExpr n θ x y))

end LaguerreGeneral
