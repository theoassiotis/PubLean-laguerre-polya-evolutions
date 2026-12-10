module

public import OrbitalBetaRandomEntire.AnalyticExport
public import OV.ParameterFunctions

/-! Actual Borel random entire limits, using the compact-open continuous-map
space of the pinned Random-entire project. Parameter-law recovery is a
pushforward identity, not a construction of a full orbital boundary bijection. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology BigOperators
namespace OrbitalBetaRandomEntire
open OrbitalBeta.Draft

def nativeScaledCharacteristicMap (a : OV.InterlacingArray) (N : ℕ) : C(ℂ,ℂ) :=
  ⟨a.scaledCharacteristic N, by
    unfold OV.InterlacingArray.scaledCharacteristic OV.Tuple.polynomial
    fun_prop⟩

theorem continuous_nativeScaledCharacteristicMap (N : ℕ) :
    Continuous (fun a : OV.InterlacingArray => nativeScaledCharacteristicMap a N) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : OV.InterlacingArray × ℂ =>
    ∏ i : Fin N, (1-(p.2/(N:ℂ))*((p.1.row N).x i:ℂ)))
  apply continuous_finsetProd
  intro i _
  exact continuous_const.sub ((continuous_snd.div_const _).mul
    (Complex.continuous_ofReal.comp (((OV.Tuple.continuous_entry i).comp
      (OV.InterlacingArray.continuous_row N)).comp continuous_fst)))

def nativeEntireLimit (a : OV.InterlacingArray) : C(ℂ,ℂ) :=
  OV.EContinuous (nativeArrayBoundary a)

theorem measurable_nativeEntireLimit : Measurable nativeEntireLimit :=
  OV.continuous_EContinuous.measurable.comp measurable_nativeArrayBoundary

/-- The native random polynomials converge almost surely in the actual
compact-open function space to the measurable explicit canonical entire limit. -/
theorem native_coherent_ae_tendsto_function (t : PositiveTheta)
    (M : ProbabilityMeasure OV.InterlacingArray)
    (hM : OV.Orbital.CoherentArrayLaw t.val t.property M) :
    ∀ᵐ a ∂(M : Measure OV.InterlacingArray),
      Tendsto (nativeScaledCharacteristicMap a) atTop (𝓝 (nativeEntireLimit a)) := by
  filter_upwards [native_coherent_ae_scaled_characteristic_on_compacts t M hM] with a ha
  exact ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr ha

def nativeEntireLimitLaw (M : ProbabilityMeasure OV.InterlacingArray) :
    ProbabilityMeasure C(ℂ,ℂ) := M.map nativeEntireLimit

/-- The actual function law is the E-pushforward of the SAME recovered
parameter law, with no new unidentified mixing measure. -/
theorem nativeEntireLimitLaw_eq (M : ProbabilityMeasure OV.InterlacingArray) :
    (nativeEntireLimitLaw M : Measure C(ℂ,ℂ)) =
      Measure.map OV.EContinuous (nativeArrayRecoveredBoundaryLaw M : Measure OV.Parameters) := by
  change Measure.map (OV.EContinuous ∘ nativeArrayBoundary) (M : Measure OV.InterlacingArray) =
    Measure.map OV.EContinuous (Measure.map nativeArrayBoundary (M : Measure OV.InterlacingArray))
  exact (Measure.map_map OV.continuous_EContinuous.measurable measurable_nativeArrayBoundary).symm

theorem measurableEmbedding_EContinuous : MeasurableEmbedding OV.EContinuous :=
  OV.continuous_EContinuous.measurableEmbedding OV.EContinuous_injective

/-- Equality of the actual function-limit laws determines their recovered
parameter laws. This does not assert uniqueness of the coherent array law. -/
theorem nativeArrayRecoveredBoundaryLaw_eq_of_limitLaw_eq
    (M N : ProbabilityMeasure OV.InterlacingArray)
    (h : nativeEntireLimitLaw M = nativeEntireLimitLaw N) :
    nativeArrayRecoveredBoundaryLaw M = nativeArrayRecoveredBoundaryLaw N := by
  apply ProbabilityMeasure.toMeasure_injective
  apply measurableEmbedding_EContinuous.map_injective
  rw [← nativeEntireLimitLaw_eq M,← nativeEntireLimitLaw_eq N,h]

end OrbitalBetaRandomEntire
