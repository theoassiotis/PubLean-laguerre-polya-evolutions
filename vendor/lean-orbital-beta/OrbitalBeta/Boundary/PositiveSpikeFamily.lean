module

public import OrbitalBeta.Boundary.PositiveSpikeExtremal
public import OrbitalBeta.Foundations.PositiveSpikeParameters

/-! A constructed measurable and injective extremal family on the
one-positive-spike parameter plane. No full Omega classification is asserted. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal
namespace OrbitalBeta
open Draft Foundations

def positiveSpikePure (t : PositiveTheta) (p : ℝ≥0 × ℝ) : Draft.Law :=
  positiveSpikeProcess t (p.1/positiveSpikeTheta t) p.2

theorem measurable_positiveSpikePure (t : PositiveTheta) : Measurable (positiveSpikePure t) :=
  (measurable_positiveSpikeProcess t).comp
    ((measurable_fst.div_const (positiveSpikeTheta t)).prodMk measurable_snd)

theorem positiveSpikePure_extremal (t : PositiveTheta) (p : ℝ≥0 × ℝ) :
    Extremal (dixonAnderson (.finite t)) (positiveSpikePure t p) :=
  positiveSpikeProcess_extremal t _ _

theorem positiveSpikePure_coherent (t : PositiveTheta) (p : ℝ≥0 × ℝ) :
    Coherent (dixonAnderson (.finite t)) (positiveSpikePure t p) :=
  (positiveSpikePure_extremal t p).1

theorem positiveSpikePure_ae_ovLimit (t : PositiveTheta) (p : ℝ≥0 × ℝ) :
    ∀ᵐ a ∂(positiveSpikePure t p : Measure Draft.Array), OVLimit a (positiveSpikeParameterOmega p) := by
  have h := positiveSpikeProcess_ae_ovLimit t (p.1/positiveSpikeTheta t) p.2
  have hc : (p.1/positiveSpikeTheta t)*positiveSpikeTheta t = p.1 :=
    div_mul_cancel₀ _ (positiveSpikeTheta_ne_zero t)
  dsimp only [positiveSpikeTheta] at h hc
  rw [hc] at h
  exact h

theorem positiveSpikePure_iidDiagonal (t : PositiveTheta) (p : ℝ≥0 × ℝ) :
    IIDDiagonal (.finite t) (positiveSpikeParameterOmega p) (positiveSpikePure t p) := by
  have h := positiveSpikeProcess_iidDiagonal t (p.1/positiveSpikeTheta t) p.2
  have hc : (p.1/positiveSpikeTheta t)*positiveSpikeTheta t = p.1 :=
    div_mul_cancel₀ _ (positiveSpikeTheta_ne_zero t)
  dsimp only [positiveSpikeTheta] at h hc
  rw [hc] at h
  exact h

theorem positiveSpikePure_diagonalLaw (t : PositiveTheta) (p : ℝ≥0 × ℝ) (n : ℕ) :
    Measure.map (fun a : Draft.Array => diagonal a n) (positiveSpikePure t p : Measure Draft.Array) =
      finiteDiagonalLaw t (positiveSpikeParameterOmega p) := by
  have h := positiveSpikeProcess_map_diagonal_eq_finiteDiagonalLaw t (p.1/positiveSpikeTheta t) p.2 n
  have hc : (p.1/positiveSpikeTheta t)*positiveSpikeTheta t = p.1 :=
    div_mul_cancel₀ _ (positiveSpikeTheta_ne_zero t)
  dsimp only [positiveSpikeTheta] at h hc
  rw [hc] at h
  exact h

theorem positiveSpikePure_injective (t : PositiveTheta) : Function.Injective (positiveSpikePure t) := by
  intro p q heq
  have hp := positiveSpikePure_ae_ovLimit t p
  rw [heq] at hp
  obtain ⟨a,ha,hb⟩ := (hp.and (positiveSpikePure_ae_ovLimit t q)).exists
  exact positiveSpikeParameterOmega_injective (ovLimit_unique ha hb)

end OrbitalBeta
