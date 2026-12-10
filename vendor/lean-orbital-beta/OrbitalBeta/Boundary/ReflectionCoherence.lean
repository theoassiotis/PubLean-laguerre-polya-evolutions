module

public import OrbitalBeta.Foundations.Reflection
public import OrbitalBeta.Foundations.ReflectionLinks
public import OrbitalBeta.Foundations.CoherentExtremality
public import OrbitalBeta.Boundary.MixtureConstruction



@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace OrbitalBeta
open Draft Foundations

/-- Pushforward of an actual array probability law by decreasing-row sign
reflection. -/
def reflectLaw (M : Draft.Law) : Draft.Law :=
  (Measure.map reflectArray (M : Measure Array)).toProbabilityMeasure

theorem measurable_reflectLaw : Measurable reflectLaw :=
  ((Measure.measurable_map reflectArray measurable_reflectArray).comp
    measurable_subtype_coe).subtype_mk

@[simp] theorem reflectLaw_coe (M : Draft.Law) :
    (reflectLaw M : Measure Array) = Measure.map reflectArray (M : Measure Array) := rfl

theorem reflectLaw_apply (M : Draft.Law) (E : Set Array) (hE : MeasurableSet E) :
    (reflectLaw M : Measure Array) E = (M : Measure Array) (reflectArray ⁻¹' E) :=
  Measure.map_apply measurable_reflectArray hE

@[simp] theorem reflectLaw_involutive (M : Draft.Law) : reflectLaw (reflectLaw M) = M := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [reflectLaw_coe, Measure.map_map measurable_reflectArray measurable_reflectArray]
  simpa only [Function.comp_def, reflectArray_involutive] using
    (Measure.map_id' (μ := (M : Measure Array)))

theorem reflectLaw_injective : Function.Injective reflectLaw :=
  Function.Involutive.injective reflectLaw_involutive

@[simp] theorem map_reflectLaw (M : Draft.Law) :
    Measure.map reflectArray (reflectLaw M : Measure Array) = (M : Measure Array) := by
  exact congrArg (fun P : Draft.Law => (P : Measure Array)) (reflectLaw_involutive M)

/-- Rowwise reflection is measurable for every full upper-tail sigma algebra. -/
theorem measurable_reflectArray_tailSigma (n : ℕ) :
    @Measurable Array Array (tailSigma n) (tailSigma n) reflectArray := by
  apply measurable_iff_comap_le.mpr
  change (⨆ k : {k : ℕ // n ≤ k},
    MeasurableSpace.comap (fun a : Array => a k.val) inferInstance).comap reflectArray ≤ tailSigma n
  rw [MeasurableSpace.comap_iSup]
  apply iSup_le
  intro k
  rw [MeasurableSpace.comap_comp]
  exact ((measurable_reflectRow (k.val+1)).comp
    (measurable_row_tail n k.val k.property)).comap_le

theorem comap_reflectArray_tailSigma (n : ℕ) :
    (tailSigma n).comap reflectArray = tailSigma n := by
  apply le_antisymm (measurable_reflectArray_tailSigma n).comap_le
  have h := MeasurableSpace.comap_mono (measurable_reflectArray_tailSigma n).comap_le
    (g := reflectArray)
  rw [MeasurableSpace.comap_comp] at h
  have heq : reflectArray ∘ reflectArray = id := funext reflectArray_involutive
  simpa only [heq, MeasurableSpace.comap_id] using h

theorem reflectLaw_convexProbability (P Q : Draft.Law) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    reflectLaw (convexProbability P Q r hr0 hr1) =
      convexProbability (reflectLaw P) (reflectLaw Q) r hr0 hr1 := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [reflectLaw_coe, convexProbability_coe,
    Measure.map_add _ _ measurable_reflectArray,
    Measure.map_smul _ measurable_reflectArray.aemeasurable,
    Measure.map_smul _ measurable_reflectArray.aemeasurable]
  rfl

section Intertwining

variable (K : Links)
    (hK : ∀ n (b : Row (n+2)), (K n b).map reflectRow = K n (reflectRow b))

include hK

/-- Generic full-tail coherence transport. The equivariance premise is
supplied by the actual Dixon–Anderson theorem below. -/
theorem coherent_reflectLaw_of (M : Draft.Law) (hM : Coherent K M) :
    Coherent K (reflectLaw M) := by
  constructor
  · change ∀ᵐ a ∂Measure.map reflectArray (M : Measure Array), IsInterlacing a
    rw [ae_map_iff measurable_reflectArray.aemeasurable measurableSet_isInterlacing]
    filter_upwards [hM.1] with a ha
    exact fun n => interlaces_reflectRow (ha n)
  · intro n E hE B hB
    have hEa : MeasurableSet E := correspondence_tailSigma_le (n+1) E hE
    have hEB : MeasurableSet (E ∩ {a : Array | a n ∈ B}) :=
      hEa.inter ((measurable_pi_apply n) hB)
    have hEr : @MeasurableSet Array (tailSigma (n+1)) (reflectArray ⁻¹' E) :=
      measurable_reflectArray_tailSigma (n+1) hE
    have hBr : MeasurableSet (reflectRow ⁻¹' B) := measurable_reflectRow (n+1) hB
    have hf : Measurable (fun a : Array => K n (a (n+1)) B) :=
      ((K n).measurable_coe hB).comp (measurable_pi_apply (n+1))
    change (Measure.map reflectArray (M : Measure Array)) (E ∩ {a | a n ∈ B}) =
      ∫⁻ a in E, K n (a (n+1)) B ∂Measure.map reflectArray (M : Measure Array)
    rw [Measure.map_apply measurable_reflectArray hEB,
      setLIntegral_map hEa hf measurable_reflectArray]
    change (M : Measure Array) (reflectArray ⁻¹' E ∩ {a | a n ∈ reflectRow ⁻¹' B}) =
      ∫⁻ a in reflectArray ⁻¹' E, K n (reflectRow (a (n+1))) B ∂(M : Measure Array)
    rw [hM.2 n (reflectArray ⁻¹' E) hEr (reflectRow ⁻¹' B) hBr]
    apply lintegral_congr
    intro a
    rw [← hK n (a (n+1)), Measure.map_apply (measurable_reflectRow (n+1)) hB]

theorem coherent_reflectLaw_iff_of (M : Draft.Law) :
    Coherent K (reflectLaw M) ↔ Coherent K M := by
  constructor
  · intro h
    simpa only [reflectLaw_involutive] using coherent_reflectLaw_of K hK (reflectLaw M) h
  · exact coherent_reflectLaw_of K hK M

/-- The exact Definition-1.8 extremality predicate is preserved, using
linearity and involutivity of the actual measure pushforward. -/
theorem extremal_reflectLaw_of (M : Draft.Law) (hM : Draft.Extremal K M) :
    Draft.Extremal K (reflectLaw M) := by
  refine ⟨coherent_reflectLaw_of K hK M hM.1, ?_⟩
  intro P Q r hP hQ hr0 hr1 hmix
  have hmix' : (M : Measure Array) =
      ENNReal.ofReal r • (reflectLaw P : Measure Array) +
        ENNReal.ofReal (1-r) • (reflectLaw Q : Measure Array) := by
    have h := congrArg (Measure.map reflectArray) hmix
    rw [map_reflectLaw, Measure.map_add _ _ measurable_reflectArray,
      Measure.map_smul _ measurable_reflectArray.aemeasurable,
      Measure.map_smul _ measurable_reflectArray.aemeasurable] at h
    exact h
  obtain ⟨hP', hQ'⟩ := hM.2 (reflectLaw P) (reflectLaw Q) r
    (coherent_reflectLaw_of K hK P hP) (coherent_reflectLaw_of K hK Q hQ) hr0 hr1 hmix'
  constructor
  · exact reflectLaw_injective (by simpa only [reflectLaw_involutive] using hP')
  · exact reflectLaw_injective (by simpa only [reflectLaw_involutive] using hQ')

theorem extremal_reflectLaw_iff_of (M : Draft.Law) :
    Draft.Extremal K (reflectLaw M) ↔ Draft.Extremal K M := by
  constructor
  · intro h
    simpa only [reflectLaw_involutive] using extremal_reflectLaw_of K hK (reflectLaw M) h
  · exact extremal_reflectLaw_of K hK M

end Intertwining

/-- Reflection preserves coherence for the actual links, at the same theta,
including finite positive theta, infinity, and all weak-row collisions. -/
theorem coherent_reflectLaw (θ : Theta) (M : Draft.Law)
    (hM : Coherent (dixonAnderson θ) M) :
    Coherent (dixonAnderson θ) (reflectLaw M) :=
  coherent_reflectLaw_of (dixonAnderson θ) (dixonAnderson_map_reflectRow θ) M hM

theorem coherent_reflectLaw_iff (θ : Theta) (M : Draft.Law) :
    Coherent (dixonAnderson θ) (reflectLaw M) ↔ Coherent (dixonAnderson θ) M :=
  coherent_reflectLaw_iff_of (dixonAnderson θ) (dixonAnderson_map_reflectRow θ) M



theorem extremal_reflectLaw (θ : Theta) (M : Draft.Law)
    (hM : Draft.Extremal (dixonAnderson θ) M) :
    Draft.Extremal (dixonAnderson θ) (reflectLaw M) :=
  extremal_reflectLaw_of (dixonAnderson θ) (dixonAnderson_map_reflectRow θ) M hM

theorem extremal_reflectLaw_iff (θ : Theta) (M : Draft.Law) :
    Draft.Extremal (dixonAnderson θ) (reflectLaw M) ↔ Draft.Extremal (dixonAnderson θ) M :=
  extremal_reflectLaw_iff_of (dixonAnderson θ) (dixonAnderson_map_reflectRow θ) M

end OrbitalBeta
