module

public import OV.BoundaryInputs
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
public import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter

/-! Definition-only interface for the Random-entire matrix model. The original matrix-law
results are not imported or claimed. The declarations specify the matrix-law interface. 


-/
@[expose] public section
open MeasureTheory ProbabilityTheory
namespace OV.Tuple
theorem continuous_sum (N : ℕ) : Continuous (@Tuple.sum N) :=
  continuous_finsetSum _ (fun i _ => continuous_entry i)

theorem measurable_sum (N : ℕ) : Measurable (@Tuple.sum N) :=
  (continuous_sum N).measurable


end OV.Tuple

namespace OV
/-- AN Definition 1.11, indexed from zero. The empty zeroth row makes the
first increment equal to the unique entry in the first row. -/
def arrayDiagonal (a : InterlacingArray) (n : ℕ) : ℝ :=
  (a.row (n + 1)).sum - (a.row n).sum

theorem measurable_arrayDiagonal : Measurable arrayDiagonal :=
  Measurable.of_eval (fun n =>
    ((Tuple.measurable_sum (n + 1)).comp (InterlacingArray.measurable_row (n + 1))).sub
      ((Tuple.measurable_sum n).comp (InterlacingArray.measurable_row n)))

namespace MatrixModel
noncomputable def gammaSequenceLaw : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => gammaMeasure 1 1)

instance gammaSequenceLaw_probability : IsProbabilityMeasure gammaSequenceLaw := by
  have : IsProbabilityMeasure (gammaMeasure 1 1) := isProbabilityMeasure_gammaMeasure zero_lt_one zero_lt_one
  unfold gammaSequenceLaw
  infer_instance

noncomputable def centeredGammaSeries (a : ℕ → ℝ) (u : ℕ → ℝ) : ℝ :=
  ∑'[SummationFilter.conditional ℕ] k, a k * (u k - 1)

theorem measurable_centeredGammaSeries (a : ℕ → ℝ) : Measurable (centeredGammaSeries a) := by
  apply StronglyMeasurable.measurable
  exact StronglyMeasurable.tsum (fun k => by fun_prop)


noncomputable def diagonalInputLaw : Measure (ℝ × ((ℕ → ℝ) × (ℕ → ℝ))) :=
  (gaussianReal 0 1).prod (gammaSequenceLaw.prod gammaSequenceLaw)

instance diagonalInputLaw_probability : IsProbabilityMeasure diagonalInputLaw := by
  unfold diagonalInputLaw
  infer_instance

noncomputable def diagonalSeries (ω : Parameters) (s : ℝ × ((ℕ → ℝ) × (ℕ → ℝ))) : ℝ :=
  ω.gamma1 + Real.sqrt ω.gamma2 * s.1 +
    centeredGammaSeries ω.pos s.2.1 - centeredGammaSeries ω.neg s.2.2

theorem measurable_diagonalSeries (ω : Parameters) : Measurable (diagonalSeries ω) := by
  have hp : Measurable (fun s : ℝ × ((ℕ → ℝ) × (ℕ → ℝ)) => centeredGammaSeries ω.pos s.2.1) :=
    (measurable_centeredGammaSeries ω.pos).comp (by fun_prop)
  have hn : Measurable (fun s : ℝ × ((ℕ → ℝ) × (ℕ → ℝ)) => centeredGammaSeries ω.neg s.2.2) :=
    (measurable_centeredGammaSeries ω.neg).comp (by fun_prop)
  exact ((measurable_const.add (measurable_const.mul measurable_fst)).add hp).sub hn

end MatrixModel

namespace Orbital
open MatrixModel

/-- The theta=1 part of accepted AN Theorem 1.13: pure-boundary diagonal
increments are iid with the Gaussian/centered-Gamma law. Shape and rate are
one, with Gaussian variance gamma2, as fixed by AN Definition 1.12's
characteristic function and equation (8) of the entire-function paper.

This is explicit source input, not an extra field silently added to
`BoundaryTheorems`, and not a theorem claimed proved in this project. -/
structure PureDiagonalTheorem (B : BoundaryTheorems 1 zero_lt_one) where
  diagonal_law : ∀ ω : Parameters,
    (B.mixtureLaw (diracProba ω) : Measure InterlacingArray).map arrayDiagonal =
      Measure.infinitePi (fun _ : ℕ => diagonalInputLaw.map (diagonalSeries ω))

end Orbital
end OV
