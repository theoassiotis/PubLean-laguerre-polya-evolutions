module

public import OrbitalBeta.Boundary.PositiveSpikeFamily
public import OrbitalBeta.Foundations.ReflectionIID

/-! The one-negative-spike family obtained by the checked reflection of the
constructed positive-spike laws. The second parameter is the flat background:
alphaMinus(0)=a and gamma1=c-a. -/
@[expose] public section
noncomputable section
open MeasureTheory
open scoped NNReal
namespace OrbitalBeta
open Draft Foundations

def spikeParameterNegBackground (p : ℝ≥0 × ℝ) : ℝ≥0 × ℝ := (p.1,-p.2)

@[simp] theorem spikeParameterNegBackground_involutive (p : ℝ≥0 × ℝ) :
    spikeParameterNegBackground (spikeParameterNegBackground p) = p := by
  simp only [spikeParameterNegBackground,neg_neg]

theorem continuous_spikeParameterNegBackground : Continuous spikeParameterNegBackground :=
  continuous_fst.prodMk continuous_snd.neg

def negativeSpikeParameterOmega (p : ℝ≥0 × ℝ) : Omega :=
  reflectOmega (positiveSpikeParameterOmega (spikeParameterNegBackground p))

theorem continuous_negativeSpikeParameterOmega : Continuous negativeSpikeParameterOmega :=
  continuous_reflectOmega.comp
    (continuous_positiveSpikeParameterOmega.comp continuous_spikeParameterNegBackground)

theorem negativeSpikeParameterOmega_injective : Function.Injective negativeSpikeParameterOmega := by
  intro p q h
  have h' := congrArg reflectOmega h
  simp only [negativeSpikeParameterOmega,reflectOmega_involutive] at h'
  exact Function.Involutive.injective spikeParameterNegBackground_involutive
    (positiveSpikeParameterOmega_injective h')

theorem measurableEmbedding_negativeSpikeParameterOmega :
    MeasurableEmbedding negativeSpikeParameterOmega :=
  continuous_negativeSpikeParameterOmega.measurableEmbedding negativeSpikeParameterOmega_injective

@[simp] theorem negativeSpikeParameterOmega_alphaMinus (p : ℝ≥0 × ℝ) (k : ℕ) :
    (negativeSpikeParameterOmega p).alphaMinus k = if k=0 then (p.1:ℝ) else 0 := rfl

@[simp] theorem negativeSpikeParameterOmega_alphaPlus (p : ℝ≥0 × ℝ) (k : ℕ) :
    (negativeSpikeParameterOmega p).alphaPlus k = 0 := rfl

@[simp] theorem negativeSpikeParameterOmega_gamma1 (p : ℝ≥0 × ℝ) :
    (negativeSpikeParameterOmega p).gamma1 = p.2-(p.1:ℝ) := by
  change -(-p.2+(p.1:ℝ)) = p.2-(p.1:ℝ)
  ring

@[simp] theorem negativeSpikeParameterOmega_gamma2 (p : ℝ≥0 × ℝ) :
    (negativeSpikeParameterOmega p).gamma2 = 0 := rfl

def negativeSpikePure (t : PositiveTheta) (p : ℝ≥0 × ℝ) : Draft.Law :=
  reflectLaw (positiveSpikePure t (spikeParameterNegBackground p))

theorem measurable_negativeSpikePure (t : PositiveTheta) : Measurable (negativeSpikePure t) :=
  measurable_reflectLaw.comp ((measurable_positiveSpikePure t).comp
    continuous_spikeParameterNegBackground.measurable)

theorem negativeSpikePure_extremal (t : PositiveTheta) (p : ℝ≥0 × ℝ) :
    Extremal (dixonAnderson (.finite t)) (negativeSpikePure t p) :=
  extremal_reflectLaw (.finite t) _ (positiveSpikePure_extremal t _)

theorem negativeSpikePure_coherent (t : PositiveTheta) (p : ℝ≥0 × ℝ) :
    Coherent (dixonAnderson (.finite t)) (negativeSpikePure t p) :=
  (negativeSpikePure_extremal t p).1

theorem negativeSpikePure_iidDiagonal (t : PositiveTheta) (p : ℝ≥0 × ℝ) :
    IIDDiagonal (.finite t) (negativeSpikeParameterOmega p) (negativeSpikePure t p) :=
  iidDiagonal_reflectLaw (positiveSpikePure_iidDiagonal t _)

theorem negativeSpikePure_ae_ovLimit (t : PositiveTheta) (p : ℝ≥0 × ℝ) :
    ∀ᵐ a ∂(negativeSpikePure t p : Measure Draft.Array), OVLimit a (negativeSpikeParameterOmega p) := by
  change ∀ᵐ a ∂Measure.map reflectArray
    (positiveSpikePure t (spikeParameterNegBackground p) : Measure Draft.Array),
      OVLimit a (negativeSpikeParameterOmega p)
  rw [ae_map_iff measurable_reflectArray.aemeasurable (measurableSet_ovLimit_const _)]
  exact (positiveSpikePure_ae_ovLimit t _).mono fun a ha => ovLimit_reflectArray ha

theorem negativeSpikePure_injective (t : PositiveTheta) : Function.Injective (negativeSpikePure t) := by
  intro p q h
  exact Function.Involutive.injective spikeParameterNegBackground_involutive
    (positiveSpikePure_injective t (reflectLaw_injective h))

end OrbitalBeta
