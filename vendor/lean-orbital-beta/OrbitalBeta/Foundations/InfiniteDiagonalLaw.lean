module

public import OrbitalBeta.Foundations.DiagonalKernel
public import OrbitalBeta.Foundations.OVStatistics
public import Mathlib.Probability.Independence.InfinitePi



@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace OrbitalBeta.Foundations
open Draft

def diagonalLaw (M : Draft.Law) : Measure (ℕ → ℝ) :=
  Measure.map Draft.diagonal (M : Measure Draft.Array)

theorem measurable_diagonalSequence : Measurable (Draft.diagonal : Draft.Array → ℕ → ℝ) :=
  Measurable.of_eval measurable_diagonal

instance diagonalLaw_isProbabilityMeasure (M : Draft.Law) : IsProbabilityMeasure (diagonalLaw M) := by
  rw [diagonalLaw, Measure.isProbabilityMeasure_map_iff measurable_diagonalSequence.aemeasurable]
  infer_instance

def iidDiagonalLaw (t : PositiveTheta) (ω : Omega) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => finiteDiagonalLaw t ω)

instance iidDiagonalLaw_isProbabilityMeasure (t : PositiveTheta) (ω : Omega) :
    IsProbabilityMeasure (iidDiagonalLaw t ω) := by
  unfold iidDiagonalLaw
  infer_instance

def firstTwoCoordinates (x : ℕ → ℝ) : ℝ × ℝ := (x 0, x 1)

theorem measurable_firstTwoCoordinates : Measurable firstTwoCoordinates :=
  (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)

def diagonalPair (a : Draft.Array) : ℝ × ℝ := (diagonal a 0, diagonal a 1)

theorem measurable_diagonalPair : Measurable diagonalPair :=
  (measurable_diagonal 0).prodMk (measurable_diagonal 1)

theorem map_firstTwoCoordinates_iidDiagonalLaw (t : PositiveTheta) (ω : Omega) :
    Measure.map firstTwoCoordinates (iidDiagonalLaw t ω) =
      (finiteDiagonalLaw t ω).prod (finiteDiagonalLaw t ω) :=
  Measure.infinitePi_map_eval_prod (P := fun _ : ℕ => finiteDiagonalLaw t ω) (by decide : (0 : ℕ) ≠ 1)

theorem map_diagonalPair_of_diagonalLaw_eq {t : PositiveTheta} {ω : Omega} {M : Draft.Law}
    (h : diagonalLaw M = iidDiagonalLaw t ω) :
    Measure.map diagonalPair (M : Measure Draft.Array) =
      (finiteDiagonalLaw t ω).prod (finiteDiagonalLaw t ω) := by
  have hm := congrArg (Measure.map firstTwoCoordinates) h
  rw [diagonalLaw, Measure.map_map measurable_firstTwoCoordinates measurable_diagonalSequence,
    map_firstTwoCoordinates_iidDiagonalLaw] at hm
  exact hm

end OrbitalBeta.Foundations
