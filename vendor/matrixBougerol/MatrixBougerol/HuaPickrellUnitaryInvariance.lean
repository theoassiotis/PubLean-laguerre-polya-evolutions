module

public import MatrixBougerol.HuaPickrellMatrixMeasure
public import CauchyMoments.HermitianMeasureInvariance

/-!
# Unitary invariance of the independently defined Hua–Pickrell law

This is invariance under deterministic unitary conjugation, as used in the
proof of Proposition 2.4. It is not invariance under the SDE semigroup.
The source parameter range is retained for the normalized matrix law.
-/

@[expose] public section

open Matrix MeasureTheory

namespace MatrixBougerol.HuaPickrellMatrix

theorem map_matrixMeasure_conjugate (s : ℂ) (N : ℕ)
    (hs : (-1 / 2 : ℝ) < s.re) (U : Matrix.unitaryGroup (Fin N) ℂ) :
    (matrixMeasure s N hs).map (CauchyMoments.hermitianConjugate U) =
      matrixMeasure s N hs := by
  apply CauchyMoments.map_hermitianEntryMeasure_withDensity_conjugate U _
    (continuous_matrixDensity s N hs).measurable.ennreal_ofReal
  intro V H
  exact congrArg ENNReal.ofReal (matrixDensity_conjugate s N hs V H)

theorem measurePreserving_matrixMeasure_conjugate (s : ℂ) (N : ℕ)
    (hs : (-1 / 2 : ℝ) < s.re) (U : Matrix.unitaryGroup (Fin N) ℂ) :
    MeasurePreserving (CauchyMoments.hermitianConjugate U)
      (matrixMeasure s N hs) (matrixMeasure s N hs) :=
  ⟨CauchyMoments.measurable_hermitianConjugate U,
    map_matrixMeasure_conjugate s N hs U⟩

end MatrixBougerol.HuaPickrellMatrix
