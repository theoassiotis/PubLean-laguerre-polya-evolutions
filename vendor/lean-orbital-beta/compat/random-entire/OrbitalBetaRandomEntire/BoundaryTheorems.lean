module

public import OrbitalBetaRandomEntire.NativeRowExtension
public import OV.BoundaryInputs
public import OrbitalBeta.Boundary.MainResults

/-! Actual native boundary inputs, supplied by the proved orbital-beta
classification and the exact native state/coherence adapters. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace OrbitalBetaRandomEntire
open OrbitalBeta OrbitalBeta.Draft OrbitalBeta.Foundations

/-- The actual native law associated with a raw-array law. The off-interlacing
fallback is null whenever the law is coherent. -/
def packLaw (M : Draft.Law) : ProbabilityMeasure OV.InterlacingArray := M.map packArray

@[simp] theorem forgetLaw_packLaw (M : Draft.Law)
    (hM : ∀ᵐ a ∂(M : Measure Draft.Array), IsInterlacing a) :
    forgetLaw (packLaw M) = M := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map forgetArray (Measure.map packArray (M : Measure Draft.Array)) = _
  rw [Measure.map_map measurable_forgetArray measurable_packArray]
  calc
    _ = Measure.map id (M : Measure Draft.Array) :=
      Measure.map_congr (hM.mono fun a ha => forgetArray_packArray a ha)
    _ = _ := Measure.map_id

@[simp] theorem packLaw_forgetLaw (M : ProbabilityMeasure OV.InterlacingArray) :
    packLaw (forgetLaw M) = M := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map packArray (Measure.map forgetArray (M : Measure OV.InterlacingArray)) = _
  rw [Measure.map_map measurable_packArray measurable_forgetArray]
  simpa only [show packArray ∘ forgetArray = id from funext packArray_forgetArray] using
    (Measure.map_id (μ := (M : Measure OV.InterlacingArray)))

/-- The converse native coherence adapter uses the actual finite-prefix
factorization, including the native empty-row normalization. -/
theorem native_coherent_of_coherent_forgetLaw (t : PositiveTheta)
    (M : ProbabilityMeasure OV.InterlacingArray)
    (hM : Coherent (dixonAnderson (.finite t)) (forgetLaw M)) :
    OV.Orbital.CoherentArrayLaw t.val t.property M := by
  apply (OV.Orbital.coherentArrayLaw_iff_positive t.val t.property M).mpr
  intro N hN
  cases N with
  | zero => omega
  | succ n =>
      apply (nativeRowsPrefixEquiv (n+1)).measurableEmbedding.map_injective
      change (((M : Measure OV.InterlacingArray).map (OV.Orbital.Rows.ofArray (n+1))).map
        (nativeRowsToPrefix (n+1))) =
        (OV.Orbital.finiteLaw t.val t.property (n+1) (OV.Orbital.rowLaw M (n+1))).map
          (nativeRowsToPrefix (n+1))
      rw [native_rowsLaw_map_prefix, native_finiteLaw_map_prefix,
        coherent_prefix_marginal (dixonAnderson (.finite t)) (forgetLaw M) hM n]
      change finiteOrbital (dixonAnderson (.finite t)) n ∘ₘ
          ((lawRowMarginals (forgetLaw M) n : ProbabilityMeasure (Row (n+1))) : Measure (Row (n+1))) =
        finiteOrbital (dixonAnderson (.finite t)) n ∘ₘ
          ((OV.Orbital.rowLaw M (n+1) : Measure (OV.Tuple (n+1))).map ofTuple)
      apply congrArg (fun μ : Measure (Row (n+1)) => finiteOrbital (dixonAnderson (.finite t)) n ∘ₘ μ)
      change Measure.map (fun a : Draft.Array => a n)
          (Measure.map forgetArray (M : Measure OV.InterlacingArray)) =
        Measure.map ofTuple (Measure.map (fun a : OV.InterlacingArray => a.row (n+1))
          (M : Measure OV.InterlacingArray))
      rw [Measure.map_map (measurable_pi_apply n) measurable_forgetArray,
        Measure.map_map (measurable_ofTuple (n+1)) (OV.InterlacingArray.measurable_row (n+1))]
      rfl

theorem native_coherent_packLaw (t : PositiveTheta) (M : Draft.Law)
    (hM : Coherent (dixonAnderson (.finite t)) M) :
    OV.Orbital.CoherentArrayLaw t.val t.property (packLaw M) := by
  apply native_coherent_of_coherent_forgetLaw t
  rwa [forgetLaw_packLaw M hM.1]

 
def coherentLawEquiv (t : PositiveTheta) :
    {M : Draft.Law // Coherent (dixonAnderson (.finite t)) M} ≃
      {M : ProbabilityMeasure OV.InterlacingArray //
        OV.Orbital.CoherentArrayLaw t.val t.property M} where
  toFun M := ⟨packLaw M.val, native_coherent_packLaw t M.val M.property⟩
  invFun M := ⟨forgetLaw M.val, coherent_forgetLaw t M.val M.property⟩
  left_inv M := Subtype.ext (forgetLaw_packLaw M.val M.property.1)
  right_inv M := Subtype.ext (packLaw_forgetLaw M.val)

/-- Pushforward by the exact parameter-state equivalence, at probability-law level. -/
def parameterLawEquiv : ProbabilityMeasure OV.Parameters ≃ ProbabilityMeasure Omega where
  toFun ν := ν.map ofParameters
  invFun ν := ν.map toParameters
  left_inv ν := by
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map toParameters (Measure.map ofParameters (ν : Measure OV.Parameters)) = _
    rw [Measure.map_map measurable_toParameters measurable_ofParameters]
    simpa only [Function.comp_def, toParameters_ofParameters] using
      (Measure.map_id' (μ := (ν : Measure OV.Parameters)))
  right_inv ν := by
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map ofParameters (Measure.map toParameters (ν : Measure Omega)) = _
    rw [Measure.map_map measurable_ofParameters measurable_toParameters]
    simpa only [Function.comp_def, ofParameters_toParameters] using
      (Measure.map_id' (μ := (ν : Measure Omega)))

 
def coreBoundaryLawEquiv (t : PositiveTheta) : ProbabilityMeasure Omega ≃
    {M : Draft.Law // Coherent (dixonAnderson (.finite t)) M} :=
  Equiv.ofBijective (fun ν => ⟨(boundaryInterface t).mix ν,
    ((boundaryInterface t).mixture.2.1 ν).1⟩) (by
      constructor
      · intro ν ρ h
        exact (boundaryInterface t).mixture.2.2.1 (congrArg Subtype.val h)
      · intro M
        obtain ⟨ν, hν⟩ := (boundaryInterface t).mixture.2.2.2 M.val M.property
        exact ⟨ν, Subtype.ext hν⟩)

/-- The native mixture equivalence is the SAME actual mixture, transported by
literal state maps, rather than a new arbitrary coherent-law parametrization. -/
def nativeBoundaryLawEquiv (t : PositiveTheta) : ProbabilityMeasure OV.Parameters ≃
    {M : ProbabilityMeasure OV.InterlacingArray //
      OV.Orbital.CoherentArrayLaw t.val t.property M} :=
  parameterLawEquiv.trans ((coreBoundaryLawEquiv t).trans (coherentLawEquiv t))

@[simp] theorem nativeBoundaryLawEquiv_apply (t : PositiveTheta)
    (ν : ProbabilityMeasure OV.Parameters) :
    (nativeBoundaryLawEquiv t ν).val =
      packLaw ((boundaryInterface t).mix (ν.map ofParameters)) := rfl

/-- Theorems 1.16 and 3.6 hold for every positive finite theta,
with the prescribed boundary law recovered. -/
def nativeBoundaryTheorems (t : PositiveTheta) :
    OV.Orbital.BoundaryTheorems t.val t.property where
  lawEquiv := nativeBoundaryLawEquiv t
  ae_boundary ν := by
    obtain ⟨b, hb, hmap, hae⟩ := prescribedBoundary t (ν.map ofParameters)
    refine ⟨toParameters ∘ b ∘ forgetArray,
      measurable_toParameters.comp (hb.comp measurable_forgetArray), ?_, ?_⟩
    · apply ProbabilityMeasure.toMeasure_injective
      change Measure.map (toParameters ∘ b ∘ forgetArray)
        (packLaw ((boundaryInterface t).mix (ν.map ofParameters)) : Measure OV.InterlacingArray) = _
      change Measure.map ((toParameters ∘ b) ∘ forgetArray)
        (packLaw ((boundaryInterface t).mix (ν.map ofParameters)) : Measure OV.InterlacingArray) = _
      rw [← Measure.map_map (measurable_toParameters.comp hb) measurable_forgetArray]
      change Measure.map (toParameters ∘ b)
        (forgetLaw (packLaw ((boundaryInterface t).mix (ν.map ofParameters))) : Measure Draft.Array) = _
      rw [forgetLaw_packLaw _ (((boundaryInterface t).mixture.2.1 _).1).1,
        ← Measure.map_map measurable_toParameters hb, hmap]
      change Measure.map toParameters (Measure.map ofParameters (ν : Measure OV.Parameters)) = _
      rw [Measure.map_map measurable_toParameters measurable_ofParameters]
      simpa only [Function.comp_def, toParameters_ofParameters] using
        (Measure.map_id' (μ := (ν : Measure OV.Parameters)))
    · have hforget := forgetLaw_packLaw ((boundaryInterface t).mix (ν.map ofParameters))
        (((boundaryInterface t).mixture.2.1 _).1).1
      have hh : ∀ᵐ a ∂(forgetLaw (packLaw ((boundaryInterface t).mix
          (ν.map ofParameters))) : Measure Draft.Array), OVLimit a (b a) := by
        rwa [hforget]
      have ha := ae_of_ae_map measurable_forgetArray.aemeasurable hh
      exact ha.mono fun a h => (conditions_normalizedRows_iff a (b (forgetArray a))).mpr h

end OrbitalBetaRandomEntire
