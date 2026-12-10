module
public import CauchyMoments.CayleyPhase
public import CauchyMoments.HermitianMeasureInvariance
import Mathlib.Tactic.FunProp

/-!
# Measurability of the literal phase border map

The actual Hermitian rank-one matrix zz* is continuous in z. The full
rational phase-border formula is jointly Borel, including its ordinary
totalized division values at the pole. Actual chart/action results keep
the nonzero denominator hypothesis; continuity at the pole is not claimed.
-/

public section
noncomputable section
open Matrix MeasureTheory
namespace CauchyMoments

theorem continuous_hermitianRankOne (n : ℕ) : Continuous (@hermitianRankOne n) := by
  apply Continuous.subtype_mk
  change Continuous (fun z : Fin n → ℂ => Matrix.vecMulVec z (star z))
  apply continuous_matrix
  intro i j
  change Continuous (fun z : Fin n → ℂ => z i*star (z j))
  fun_prop

theorem measurable_phaseHermitianBorder (n : ℕ) (c t : ℝ) :
    Measurable (fun p : HermitianMatrix n × (ℝ × (Fin n → ℂ)) =>
      phaseHermitianBorder c t p.1 p.2.1 p.2.2) := by
  have hB : Measurable (fun p : HermitianMatrix n × (ℝ × (Fin n → ℂ)) =>
      p.1+(t/(c-t*p.2.1)) • hermitianRankOne p.2.2) := by
    apply Measurable.add measurable_fst
    change Measurable ((fun p : HermitianMatrix n × (ℝ × (Fin n → ℂ)) => t/(c-t*p.2.1)) •
      (fun p : HermitianMatrix n × (ℝ × (Fin n → ℂ)) => hermitianRankOne p.2.2))
    apply Measurable.smul
    · fun_prop
    · exact (continuous_hermitianRankOne n).measurable.comp measurable_snd.snd
  have ha : Measurable (fun p : HermitianMatrix n × (ℝ × (Fin n → ℂ)) => phaseMobius c t p.2.1) := by
    unfold phaseMobius
    fun_prop
  have hz : Measurable (fun p : HermitianMatrix n × (ℝ × (Fin n → ℂ)) =>
      (fun i => (star (phaseScalar c t)/((c-t*p.2.1:ℝ):ℂ))*p.2.2 i)) := by
    apply Measurable.of_eval
    intro i
    fun_prop
  exact (hermitianBorderMeasurableEquiv n).symm.measurable.comp (hB.prodMk (ha.prodMk hz))

end CauchyMoments
end
