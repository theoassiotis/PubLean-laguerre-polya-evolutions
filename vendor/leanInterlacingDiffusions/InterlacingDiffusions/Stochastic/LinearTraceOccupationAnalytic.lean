module

public import LaguerreEvolution.Internal.SoftAbsoluteCalculus
public import LaguerreEvolution.Internal.VectorItoDerivatives
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic

/-! Actual smooth convex tests for linear-trace occupation. The square-root
regularizer calculus is reused from pinned Laguerre SoftAbsoluteCalculus;
the harmless constant subtraction gives bounds uniform in the scale. -/

set_option maxSynthPendingDepth 4
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic
namespace LinearTraceOccupation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The actual continuous linear functional defining the trace. -/
def traceCLM (c : ι → ℝ) : (ι → ℝ) →L[ℝ] ℝ :=
  ∑ i, c i • ContinuousLinearMap.proj i

omit [DecidableEq ι] in
lemma traceCLM_apply (c x : ι → ℝ) : traceCLM c x = ∑ i, c i * x i := by
  simp [traceCLM]

lemma traceCLM_single (c : ι → ℝ) (i : ι) : traceCLM c (Pi.single i 1) = c i := by
  simp [traceCLM_apply, Pi.single_apply]

/-- A general affine trace, including X_i−Y_j and X_i−endpoint. -/
def trace (c : ι → ℝ) (d : ℝ) (x : ι → ℝ) : ℝ := traceCLM c x - d

/-- Literal φε(z)=sqrt(z²+ε²). -/
def phi (ε z : ℝ) : ℝ := softAbsolute ε z + ε

lemma phi_eq_sqrt (ε z : ℝ) : phi ε z = Real.sqrt (z^2+ε^2) := by
  simp only [phi, softAbsolute, sub_add_cancel]

lemma contDiff_phi (ε : ℝ) (hε : 0 < ε) : ContDiff ℝ 2 (phi ε) :=
  (contDiff_softAbsolute ε hε).add contDiff_const

lemma hasDerivAt_phi (ε z : ℝ) (hε : 0 < ε) :
    HasDerivAt (phi ε) (softAbsoluteSlope ε z) z := by
  convert (hasDerivAt_softAbsolute ε z hε).add_const ε using 1
  ext z; rfl

lemma curvature_zero (ε : ℝ) (hε : 0 < ε) : softAbsoluteCurvature ε 0 = 1 / ε := by
  rw [softAbsoluteCurvature, zero_pow (by decide : 2 ≠ 0), zero_add, Real.sqrt_sq hε.le]
  field_simp

/-- The constant-shifted square-root test with uniform absolute-value bound. -/
def test (c : ι → ℝ) (d ε : ℝ) (x : ι → ℝ) : ℝ := softAbsolute ε (trace c d x)

omit [DecidableEq ι] in
lemma contDiff_test (c : ι → ℝ) (d ε : ℝ) (hε : 0 < ε) :
    ContDiff ℝ 2 (test c d ε) :=
  (contDiff_softAbsolute ε hε).comp ((traceCLM c).contDiff.sub contDiff_const)

omit [DecidableEq ι] in
lemma hasFDerivAt_test (c : ι → ℝ) (d ε : ℝ) (hε : 0 < ε) (x : ι → ℝ) :
    HasFDerivAt (test c d ε) (softAbsoluteSlope ε (trace c d x) • traceCLM c) x := by
  exact (hasDerivAt_softAbsolute ε (trace c d x) hε).comp_hasFDerivAt x
    ((traceCLM c).hasFDerivAt.sub_const d)

omit [DecidableEq ι] in
lemma fderiv_test (c : ι → ℝ) (d ε : ℝ) (hε : 0 < ε) (x : ι → ℝ) :
    fderiv ℝ (test c d ε) x = softAbsoluteSlope ε (trace c d x) • traceCLM c :=
  (hasFDerivAt_test c d ε hε x).fderiv

lemma partial_test (c : ι → ℝ) (d ε : ℝ) (hε : 0 < ε) (x : ι → ℝ) (i : ι) :
    vectorPartial (test c d ε) i x = softAbsoluteSlope ε (trace c d x) * c i := by
  rw [vectorPartial, fderiv_test c d ε hε]
  simp only [smul_apply, smul_eq_mul, traceCLM_single]

lemma secondPartial_test (c : ι → ℝ) (d ε : ℝ) (hε : 0 < ε) (x : ι → ℝ) (i j : ι) :
    vectorSecondPartial (test c d ε) i j x = softAbsoluteCurvature ε (trace c d x) * c i * c j := by
  have hd := (hasDerivAt_softAbsoluteSlope ε (trace c d x) hε).comp_hasFDerivAt x
    ((traceCLM c).hasFDerivAt.sub_const d)
  have hh := hd.smul_const (traceCLM c)
  have he : fderiv ℝ (test c d ε) = fun x => softAbsoluteSlope ε (trace c d x) • traceCLM c :=
    funext (fderiv_test c d ε hε)
  simp only [Function.comp_def] at hh
  rw [vectorSecondPartial, he, hh.fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    traceCLM_single]

omit [DecidableEq ι] in
lemma test_abs_le (c : ι → ℝ) (d ε : ℝ) (hε : 0 < ε) (x : ι → ℝ) :
    |test c d ε x| ≤ |trace c d x| := by
  rw [test, abs_of_nonneg (softAbsolute_bounds ε _ hε).1]
  exact (softAbsolute_bounds ε _ hε).2.1

lemma partial_test_abs_le (c : ι → ℝ) (d ε : ℝ) (hε : 0 < ε) (x : ι → ℝ) (i : ι) :
    |vectorPartial (test c d ε) i x| ≤ |c i| := by
  rw [partial_test c d ε hε, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (softAbsoluteSlope_abs_le_one ε _ hε)

lemma secondPartial_test_abs_le (c : ι → ℝ) (d ε : ℝ) (hε : 0 < ε) (x : ι → ℝ) (i j : ι) :
    |vectorSecondPartial (test c d ε) i j x| ≤ (1 / ε) * |c i| * |c j| := by
  rw [secondPartial_test c d ε hε, abs_mul, abs_mul,
    abs_of_nonneg (softAbsoluteCurvature_nonneg ε _)]
  gcongr
  exact softAbsoluteCurvature_le ε _ hε

lemma diagonal_nonneg (c : ι → ℝ) (d ε : ℝ) (hε : 0 < ε) (x : ι → ℝ) (i : ι) :
    0 ≤ vectorSecondPartial (test c d ε) i i x := by
  rw [secondPartial_test c d ε hε]
  nlinarith [mul_nonneg (softAbsoluteCurvature_nonneg ε (trace c d x)) (sq_nonneg (c i))]

end LinearTraceOccupation
end InterlacingDiffusions.Stochastic
