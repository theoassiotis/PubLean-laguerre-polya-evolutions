module

public import OrbitalBetaRandomEntire.StateAdapter
public import OV.TailMarkov
public import OrbitalBeta.Boundary.ConditionalArrayLaw
public import OrbitalBeta.Boundary.MixtureConstruction

/-! Compatibility of the native random-entire coherent-array predicate with
the actual orbital-beta links and full-tail coherence. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators
namespace OrbitalBetaRandomEntire
open OrbitalBeta OrbitalBeta.Draft OrbitalBeta.Foundations

theorem rowPolynomial_ofTuple {N : ℕ} (b : OV.Tuple N) :
    rowPolynomial (ofTuple b) = OV.Orbital.rootPolynomial b := rfl

theorem deletionPolynomial_ofTuple {N : ℕ} (b : OV.Tuple (N+1)) (w : Fin (N+1) → ℝ) :
    deletionPolynomial (ofTuple b) w = OV.Orbital.weightedDeletePolynomial b w := rfl

/-- Both actual root laws use the same independent Gamma vector. Their
normalizations agree almost surely on the strictly positive orthant. -/
theorem native_dixonAnderson_map_ofTuple (t : PositiveTheta) (n : ℕ) (b : OV.Tuple (n+2)) :
    (OV.Orbital.dixonAndersonKernel (n+1) t.val t.property b).map ofTuple =
      dixonAnderson (.finite t) n (ofTuple b) := by
  apply map_rowCoefficients_injective (n+1)
  rw [Measure.map_map (measurable_rowCoefficients (n+1)) (measurable_ofTuple (n+1)),
    OV.Orbital.dixonAndersonKernel_gamma_sampling,
    Measure.map_map
      (g := rowCoefficients ∘ (ofTuple : OV.Tuple (n+1) → Row (n+1)))
      (f := fun u => OV.Orbital.interlacingRoots b (OV.Orbital.normalizeGammaVector u))
      ((measurable_rowCoefficients (n+1)).comp (measurable_ofTuple (n+1)))
      (((OV.Orbital.measurable_interlacingRoots (n+1)).comp measurable_prodMk_left).comp
        (OV.Orbital.measurable_normalizeGammaVector (n+1))),
    (dixonAnderson_spec (.finite t)).2 n (ofTuple b) |>.2,
    weightLaw,
    dirichletWeights_eq_map_normalizedWeights,
    Measure.map_map (measurable_deletionCoefficients (ofTuple b)) (measurable_normalizedWeights (n+2))]
  apply Measure.map_congr
  filter_upwards [OV.Orbital.gammaVector_ae_pos (n+1) t.property] with u hu
  funext k
  have hpoly := (OV.Orbital.interlacingRoots_spec b (OV.Orbital.normalizeGammaVector u)).2
  have hw : (OV.Orbital.normalizeGammaVector u).val = normalizedWeights u :=
    OV.Orbital.normalizeGammaVector_of_pos hu
  change (rowPolynomial (ofTuple (OV.Orbital.interlacingRoots b
    (OV.Orbital.normalizeGammaVector u)))).coeff k =
      (deletionPolynomial (ofTuple b) (normalizedWeights u)).coeff k
  rw [rowPolynomial_ofTuple, deletionPolynomial_ofTuple, ← hw]
  exact congrArg (fun p : Polynomial ℝ => p.coeff k) hpoly.symm

/-- Native strictly-higher-row tail measurability at an arbitrary later row.
This needs no native infinite-extension or Markov-converse module. -/
theorem native_measurable_row_tail {K J : ℕ} (h : K < J) :
    @Measurable OV.InterlacingArray (OV.Tuple J) (OV.Orbital.tailSigma K) inferInstance
      (fun a => a.row J) := by
  obtain ⟨d, rfl⟩ : ∃ d, J = K+(d+1) := ⟨J-K-1, by omega⟩
  apply Measurable.of_comap_le
  rw [OV.Orbital.tailSigma_eq_iSup_rows]
  exact le_iSup (fun i : ℕ =>
    (inferInstance : MeasurableSpace (OV.Tuple (K+(i+1)))).comap
      (fun a : OV.InterlacingArray => a.row (K+(i+1)))) d

/-- Native tail rank `K` consists of raw rows strictly above `K`. After
forgetting the native empty row it is exactly enough for our tail cut `K`. -/
theorem measurable_forgetArray_tail (K : ℕ) :
    @Measurable OV.InterlacingArray Array (OV.Orbital.tailSigma K) (tailSigma K) forgetArray := by
  apply measurable_iff_comap_le.mpr
  change (⨆ k : {k : ℕ // K ≤ k},
    MeasurableSpace.comap (fun a : Array => a k.val) inferInstance).comap forgetArray ≤
      OV.Orbital.tailSigma K
  rw [MeasurableSpace.comap_iSup]
  apply iSup_le
  intro k
  rw [MeasurableSpace.comap_comp]
  exact ((measurable_ofTuple (k.val+1)).comp
    (native_measurable_row_tail (show K < k.val+1 by omega))).comap_le

/-- The exact pushforward law on our raw nonempty-row array space. -/
def forgetLaw (M : ProbabilityMeasure OV.InterlacingArray) : Draft.Law :=
  (Measure.map forgetArray (M : Measure OV.InterlacingArray)).toProbabilityMeasure

@[simp] theorem forgetLaw_coe (M : ProbabilityMeasure OV.InterlacingArray) :
    (forgetLaw M : Measure Array) = Measure.map forgetArray (M : Measure OV.InterlacingArray) := rfl

theorem measurable_forgetLaw : Measurable forgetLaw :=
  ((Measure.measurable_map forgetArray measurable_forgetArray).comp measurable_subtype_coe).subtype_mk




theorem coherent_forgetLaw (t : PositiveTheta) (M : ProbabilityMeasure OV.InterlacingArray)
    (hM : OV.Orbital.CoherentArrayLaw t.val t.property M) :
    Coherent (dixonAnderson (.finite t)) (forgetLaw M) := by
  constructor
  · change ∀ᵐ a ∂Measure.map forgetArray (M : Measure OV.InterlacingArray), IsInterlacing a
    rw [ae_map_iff measurable_forgetArray.aemeasurable OrbitalBeta.measurableSet_isInterlacing]
    exact ae_of_all _ forgetArray_interlaces
  · intro n E hE B hB
    have hEa : MeasurableSet E := correspondence_tailSigma_le (n+1) E hE
    have hEB : MeasurableSet (E ∩ {a : Array | a n ∈ B}) :=
      hEa.inter ((measurable_pi_apply n) hB)
    have hEn : @MeasurableSet OV.InterlacingArray (OV.Orbital.tailSigma (n+1))
        (forgetArray ⁻¹' E) := measurable_forgetArray_tail (n+1) hE
    have hBn : MeasurableSet ((ofTuple : OV.Tuple (n+1) → Row (n+1)) ⁻¹' B) :=
      measurable_ofTuple (n+1) hB
    have hf : Measurable (fun a : Array => dixonAnderson (.finite t) n (a (n+1)) B) :=
      ((dixonAnderson (.finite t) n).measurable_coe hB).comp (measurable_pi_apply (n+1))
    have he := hM.tail_event (n+1) hEn hBn
    change (Measure.map forgetArray (M : Measure OV.InterlacingArray))
        (E ∩ {a : Array | a n ∈ B}) =
      ∫⁻ a in E, dixonAnderson (.finite t) n (a (n+1)) B
        ∂Measure.map forgetArray (M : Measure OV.InterlacingArray)
    rw [Measure.map_apply measurable_forgetArray hEB,
      setLIntegral_map hEa hf measurable_forgetArray]
    change (M : Measure OV.InterlacingArray)
        (forgetArray ⁻¹' E ∩ {a | ofTuple (a.row (n+1)) ∈ B}) =
      ∫⁻ a in forgetArray ⁻¹' E,
        dixonAnderson (.finite t) n (ofTuple (a.row (n+2))) B ∂(M : Measure OV.InterlacingArray)
    calc
      _ = ∫⁻ a in forgetArray ⁻¹' E,
          OV.Orbital.dixonAndersonKernel (n+1) t.val t.property (a.row (n+2))
            ((ofTuple : OV.Tuple (n+1) → Row (n+1)) ⁻¹' B)
              ∂(M : Measure OV.InterlacingArray) := he
      _ = _ := by
        apply lintegral_congr
        intro a
        rw [← native_dixonAnderson_map_ofTuple t n (a.row (n+2)),
          Measure.map_apply (measurable_ofTuple (n+1)) hB]

end OrbitalBetaRandomEntire
