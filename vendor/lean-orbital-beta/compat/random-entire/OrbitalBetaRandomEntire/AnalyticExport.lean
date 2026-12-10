module

public import OrbitalBetaRandomEntire.StateAdapter
public import OrbitalBetaRandomEntire.CoherenceAdapter
public import OV.Proposition25
public import OV.AlmostSureBridge
public import OrbitalBeta.Boundary.FiniteCoherentOV

/-! A checked application of the pinned Random-entire analytic theorem to
every finite-positive coherent orbital-beta law. The analytic input has no AN
classification premise. The parameter law here is the recovered pushforward;
no prescribed-mixture or arbitrary-Omega joint-iid assertion is claimed. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology BigOperators
namespace OrbitalBetaRandomEntire
open OrbitalBeta OrbitalBeta.Draft OrbitalBeta.Foundations

def normalizedRootProduct (a : Draft.Array) (n : ℕ) (z : ℂ) : ℂ :=
  (normalizedTupleFamily a (n+1)).polynomial z

theorem normalizedRootProduct_eq (a : Draft.Array) (n : ℕ) (z : ℂ) :
    normalizedRootProduct a n z =
      ∏ i : Fin (n+1), (1-z*((a n).val i:ℂ)/(n+1:ℕ)) := by
  unfold normalizedRootProduct normalizedTupleFamily rawTupleFamily OV.Tuple.polynomial
  apply Finset.prod_congr rfl
  intro i _
  simp only [OV.Tuple.normalize,toTuple,Complex.ofReal_div,Complex.ofReal_natCast]
  rw [mul_div_assoc]



theorem tendstoLocallyUniformlyOn_normalizedRootProduct {a : Draft.Array} {ω : Omega}
    (hω : OVLimit a ω) :
    TendstoLocallyUniformlyOn (normalizedRootProduct a) (OV.E (toParameters ω))
      atTop Set.univ := by
  have hc : OV.Conditions (fun n => normalizedTupleFamily a (n+1)) (toParameters ω) := by
    simpa only [OV.Conditions,normalizedTupleFamily_pos,normalizedTupleFamily_neg,
      normalizedTupleFamily_sum,normalizedTupleFamily_sumSq,toParameters,OVLimit] using hω
  exact hc.converges

def nativeBoundary : Draft.Array → OV.Parameters := toParameters ∘ ovBoundary

theorem measurable_nativeBoundary : Measurable nativeBoundary :=
  measurable_toParameters.comp measurable_ovBoundary

/-- Every finite-positive coherent law has the Random-entire
locally uniform canonical-product limit, with one common a.s. event. -/
theorem coherent_finite_ae_normalizedRootProduct (t : PositiveTheta) (M : Draft.Law)
    (hM : Coherent (dixonAnderson (.finite t)) M) :
    ∀ᵐ a ∂(M : Measure Draft.Array),
      TendstoLocallyUniformlyOn (normalizedRootProduct a) (OV.E (nativeBoundary a))
        atTop Set.univ :=
  (coherent_finite_ae_ovBoundary t M hM).mono fun _ ha =>
    tendstoLocallyUniformlyOn_normalizedRootProduct ha

/-- The compact-set quantifier lies inside the same probability-one event. -/
theorem coherent_finite_ae_normalizedRootProduct_on_compacts (t : PositiveTheta) (M : Draft.Law)
    (hM : Coherent (dixonAnderson (.finite t)) M) :
    ∀ᵐ a ∂(M : Measure Draft.Array), ∀ K : Set ℂ, IsCompact K →
      TendstoUniformlyOn (normalizedRootProduct a) (OV.E (nativeBoundary a)) atTop K := by
  filter_upwards [coherent_finite_ae_normalizedRootProduct t M hM] with a ha
  intro K hK
  exact (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mp ha K
    (Set.subset_univ K) hK

def nativeRecoveredBoundaryLaw (M : Draft.Law) : ProbabilityMeasure OV.Parameters :=
  (Measure.map nativeBoundary (M : Measure Draft.Array)).toProbabilityMeasure

theorem nativeRecoveredBoundaryLaw_eq (M : Draft.Law) :
    Measure.map nativeBoundary (M : Measure Draft.Array) =
      (nativeRecoveredBoundaryLaw M : Measure OV.Parameters) := rfl

/-- The same measurable recovered boundary on the actual native array space. -/
def nativeArrayBoundary : OV.InterlacingArray → OV.Parameters := nativeBoundary ∘ forgetArray

theorem measurable_nativeArrayBoundary : Measurable nativeArrayBoundary :=
  measurable_nativeBoundary.comp measurable_forgetArray

/-- Native coherence implies the a.s. O-V premise of the Random-entire
analytic bridge, without a boundary-classification input. -/
theorem native_coherent_ae_conditions (t : PositiveTheta)
    (M : ProbabilityMeasure OV.InterlacingArray)
    (hM : OV.Orbital.CoherentArrayLaw t.val t.property M) :
    ∀ᵐ a ∂(M : Measure OV.InterlacingArray),
      OV.Conditions a.normalizedRows (nativeArrayBoundary a) := by
  have h := coherent_finite_ae_ovBoundary t (forgetLaw M) (coherent_forgetLaw t M hM)
  have h' := ae_of_ae_map measurable_forgetArray.aemeasurable h
  exact h'.mono fun a ha => (conditions_normalizedRows_iff a _).mpr ha

/-- Actual native scaled characteristic polynomials converge locally uniformly
for EVERY native coherent law. No BoundaryTheorems inhabitant is supplied. -/
theorem native_coherent_ae_scaled_characteristic (t : PositiveTheta)
    (M : ProbabilityMeasure OV.InterlacingArray)
    (hM : OV.Orbital.CoherentArrayLaw t.val t.property M) :
    ∀ᵐ a ∂(M : Measure OV.InterlacingArray),
      TendstoLocallyUniformlyOn a.scaledCharacteristic (OV.E (nativeArrayBoundary a))
        atTop Set.univ :=
  OV.ae_scaled_characteristic_converges (M : Measure OV.InterlacingArray) id
    nativeArrayBoundary (native_coherent_ae_conditions t M hM)

theorem native_coherent_ae_scaled_characteristic_on_compacts (t : PositiveTheta)
    (M : ProbabilityMeasure OV.InterlacingArray)
    (hM : OV.Orbital.CoherentArrayLaw t.val t.property M) :
    ∀ᵐ a ∂(M : Measure OV.InterlacingArray), ∀ K : Set ℂ, IsCompact K →
      TendstoUniformlyOn a.scaledCharacteristic (OV.E (nativeArrayBoundary a)) atTop K :=
  OV.ae_scaled_characteristic_converges_on_compacts (M : Measure OV.InterlacingArray) id
    nativeArrayBoundary (native_coherent_ae_conditions t M hM)

def nativeArrayRecoveredBoundaryLaw (M : ProbabilityMeasure OV.InterlacingArray) :
    ProbabilityMeasure OV.Parameters :=
  (Measure.map nativeArrayBoundary (M : Measure OV.InterlacingArray)).toProbabilityMeasure

theorem nativeArrayRecoveredBoundaryLaw_eq (M : ProbabilityMeasure OV.InterlacingArray) :
    Measure.map nativeArrayBoundary (M : Measure OV.InterlacingArray) =
      (nativeArrayRecoveredBoundaryLaw M : Measure OV.Parameters) := rfl

end OrbitalBetaRandomEntire
