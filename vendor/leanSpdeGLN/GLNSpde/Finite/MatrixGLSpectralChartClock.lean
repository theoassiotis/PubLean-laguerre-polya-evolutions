module

public import GLNSpde.Finite.MatrixGLSpectralChartStoppedIto
public import InterlacingDiffusions.Stochastic.ContinuousClosedExit
public import InterlacingDiffusions.Stochastic.PositiveClosedExit
public import LaguerreEvolution.Internal.JacobiClosedGapExit

/-! A concrete finite chart clock for the actual Gram coordinate process.
It is the capped first closed exit of a smaller coordinate ball lying in a
simple spectral chart. No eigenvalue or time normalization is altered. -/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators NNReal ENNReal Topology
open LaguerreGeneral.Internal
open MatrixBougerol.MultiplicativeCoordinates

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde

open Draft

/-- The actual left-Gram coordinate map is continuous on all matrices. -/
theorem spectralChart_continuous_gramCoordinates {n : ℕ} :
    Continuous (fun M : ComplexMatrix n => coordinatesOfMatrix (glLeftGram M)) := by
  apply continuous_pi
  intro c
  exact (MatrixBougerol.JointSourceMatrices.continuous_entry c.2.2 c.1 c.2.1).comp
    (by unfold glLeftGram; fun_prop)

/-- Positive sensor inside the chosen Gram-coordinate ball. -/
noncomputable def spectralChartGramSensor {n : ℕ} {Ω : Type}
    (M : Process Ω (ComplexMatrix n)) (z : MatrixDriver n → ℝ) (r : ℝ) : Process Ω ℝ :=
  fun t ω => r - ‖glGramCoordinates M t ω - z‖

/-- The actual capped first closed exit of the Gram-coordinate ball. -/
noncomputable def spectralChartGramExit {n : ℕ} {Ω : Type}
    (M : Process Ω (ComplexMatrix n)) (z : MatrixDriver n → ℝ) (r : ℝ) (T : Time) : Ω → Time :=
  boundedClosedExitTime (spectralChartGramSensor M z r) T

theorem spectralChartGramSensor_adapted {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
    (F : Filtration Time mΩ) (M : Process Ω (ComplexMatrix n)) (hMa : StronglyAdapted F M)
    (z : MatrixDriver n → ℝ) (r : ℝ) : StronglyAdapted F (spectralChartGramSensor M z r) :=
  fun t => stronglyMeasurable_const.sub (((glGramCoordinates_adapted F M hMa t).sub stronglyMeasurable_const).norm)

theorem spectralChartGramSensor_continuous {n : ℕ} {Ω : Type}
    (M : Process Ω (ComplexMatrix n)) (z : MatrixDriver n → ℝ) (r : ℝ) (ω : Ω)
    (hM : Continuous (fun t => M t ω)) :
    Continuous (fun t => spectralChartGramSensor M z r t ω) :=
  continuous_const.sub (((spectralChart_continuous_gramCoordinates.comp hM).sub continuous_const).norm)

/-- The literal finite chart exit is a genuine stopping time when the
underlying chosen matrix version has all-sample continuous paths. -/
theorem spectralChartGramExit_isStoppingTime {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
    (F : Filtration Time mΩ) (M : Process Ω (ComplexMatrix n)) (hMa : StronglyAdapted F M)
    (hMc : ∀ ω, Continuous (fun t => M t ω)) (z : MatrixDriver n → ℝ) (r : ℝ) (T : Time) :
    IsStoppingTime F (fun ω => (spectralChartGramExit M z r T ω : WithTop Time)) :=
  InterlacingDiffusions.Stochastic.boundedClosedExitTime_isStoppingTime_of_continuous F
    (spectralChartGramSensor M z r) (spectralChartGramSensor_adapted F M hMa z r)
    (fun ω => spectralChartGramSensor_continuous M z r ω (hMc ω)) T

/-- The complete prefix, including its exit endpoint, stays in the closed
coordinate ball. Only pathwise continuity and initial containment are needed. -/
theorem spectralChartGramExit_prefix {n : ℕ} {Ω : Type}
    (M : Process Ω (ComplexMatrix n)) (z : MatrixDriver n → ℝ) (r : ℝ) (T : Time) (ω : Ω)
    (hM : Continuous (fun t => M t ω)) (hzero : ‖glGramCoordinates M 0 ω-z‖ ≤ r)
    (t : Time) (ht : t ≤ spectralChartGramExit M z r T ω) :
    glGramCoordinates M t ω ∈ Metric.closedBall z r := by
  have hh := boundedClosedExitTime_nonneg_through (spectralChartGramSensor M z r) T ω
    (spectralChartGramSensor_continuous M z r ω hM) (sub_nonneg.mpr hzero) t ht
  exact Metric.mem_closedBall.mpr (by simpa only [dist_eq_norm] using sub_nonneg.mp hh)

/-- Interior initial data and a positive deterministic cap give a
strictly positive chart prefix, not a vacuous zero stopping time. -/
theorem spectralChartGramExit_pos {n : ℕ} {Ω : Type}
    (M : Process Ω (ComplexMatrix n)) (z : MatrixDriver n → ℝ) (r : ℝ) (T : Time) (ω : Ω)
    (hM : Continuous (fun t => M t ω)) (hzero : ‖glGramCoordinates M 0 ω-z‖ < r) (hT : 0 < T) :
    0 < spectralChartGramExit M z r T ω :=
  InterlacingDiffusions.Stochastic.boundedClosedExitTime_pos_of_positive_initial
    (spectralChartGramSensor M z r) T ω (spectralChartGramSensor_continuous M z r ω hM)
    (sub_pos.mpr hzero) hT

end GLNSpde
