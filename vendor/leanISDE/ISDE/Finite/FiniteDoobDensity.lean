import ISDE.Finite.ScalarTailIntertwining

/-! The same positive-time density (78) used for the strict Doob
semigroup and the finite chamber intertwining. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ISDE.Finite

open LaguerreGeneral.Internal ISDE.Approximation
open InterlacingDiffusions (determinantKernel)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The Vandermonde-weighted determinant in (78), in decreasing coordinates. -/
noncomputable def finiteDoobDensity (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (N : ℕ) (t : ℝ≥0) (ht : 0 < t) (x y : Fin N → ℝ) : ℝ :=
  Real.exp (-vandermondeEigenvalue η N * (t : ℝ)) *
    (descendingVandermonde y / descendingVandermonde x) *
    determinantKernel (scalarRankTransitionDensity D η N t ht) x y

/-- The actual finite-rank density is jointly Borel measurable. -/
theorem measurable_finiteDoobDensity (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (N : ℕ) (t : ℝ≥0) (ht : 0 < t) :
    Measurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) => finiteDoobDensity D η N t ht p.1 p.2) := by
  have hv : Measurable (descendingVandermonde : (Fin N → ℝ) → ℝ) := contDiff_descendingVandermonde.continuous.measurable
  apply (measurable_const.mul ((hv.comp measurable_snd).div (hv.comp measurable_fst))).mul
  apply (continuous_id.matrix_det : Continuous (Matrix.det : Matrix (Fin N) (Fin N) ℝ → ℝ)).measurable.comp
  exact measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
    (measurable_scalarAffineTransitionDensity D (1-η/2-(N : ℝ)) t ht).comp
      ((continuous_real_toNNReal.measurable.comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
        ((measurable_pi_apply j).comp measurable_snd))

end ISDE.Finite
