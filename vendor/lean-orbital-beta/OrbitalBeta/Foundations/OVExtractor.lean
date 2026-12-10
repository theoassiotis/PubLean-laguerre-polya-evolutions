module

public import OrbitalBeta.Foundations.OmegaChart
public import OrbitalBeta.Foundations.OVStatistics
public import OrbitalBeta.Draft.Consumer
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable



@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace OrbitalBeta.Foundations
open Draft

/-- Coordinate limits are totalised by Mathlib's limUnder. -/
def rawOVLimits (a : Array) : DeltaSpace :=
  ((fun k => limUnder atTop (fun n => alphaPlusAt a n k)),
    (fun k => limUnder atTop (fun n => alphaMinusAt a n k)),
    limUnder atTop (gamma1At a), limUnder atTop (deltaAt a))

lemma measurable_realLimit {f : ℕ → Array → ℝ} (hf : ∀ n, Measurable (f n)) :
    Measurable (fun a => limUnder atTop (fun n => f n a)) :=
  (StronglyMeasurable.limUnder (fun n => (hf n).stronglyMeasurable)).measurable

lemma measurable_rawOVLimits : Measurable rawOVLimits := by
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_))
  · exact measurable_pi_iff.mpr fun k => measurable_realLimit (fun n => measurable_alphaPlusAt n k)
  · exact measurable_pi_iff.mpr fun k => measurable_realLimit (fun n => measurable_alphaMinusAt n k)
  · exact measurable_realLimit measurable_gamma1At
  · exact measurable_realLimit measurable_deltaAt

lemma rawOVLimits_eq_of_ovLimit {a : Array} {ω : Omega} (h : OVLimit a ω) :
    rawOVLimits a = ω.deltaCoordinates := by
  apply Prod.ext
  · exact funext fun k => (h.1 k).limUnder_eq
  apply Prod.ext
  · exact funext fun k => (h.2.1 k).limUnder_eq
  exact Prod.ext h.2.2.1.limUnder_eq h.2.2.2.limUnder_eq

/-- Off the validity locus, use the fixed zero boundary point. This default
asserts nothing about convergence of the array there. -/
def ovBoundary (a : Array) : Omega := by
  classical
  exact if h : ValidDelta (rawOVLimits a) then omegaOfDelta (rawOVLimits a) h else omegaZero

lemma measurable_ovBoundary : Measurable ovBoundary := by
  classical
  change Measurable (fun a : Array => ovBoundary a)
  let S : Set Array := {a | ValidDelta (rawOVLimits a)}
  have hS : MeasurableSet S := isClosed_validDelta.measurableSet.preimage measurable_rawOVLimits
  have hchart : Measurable (fun a : S => (⟨rawOVLimits a.val, a.property⟩ : DeltaBoundary)) :=
    (measurable_rawOVLimits.comp measurable_subtype_coe).subtype_mk
  have h := (measurable_omegaFromChart.comp hchart).dite
    (measurable_const : Measurable (fun _ : (Sᶜ : Set Array) => omegaZero)) hS
  simpa only [S, ovBoundary, omegaFromChart, Function.comp_def, Set.mem_ofPred_eq] using h

lemma ovBoundary_eq_of_ovLimit {a : Array} {ω : Omega} (h : OVLimit a ω) :
    ovBoundary a = ω := by
  have he := rawOVLimits_eq_of_ovLimit h
  have hv : ValidDelta (rawOVLimits a) := he ▸ omega_coordinates_valid ω
  unfold ovBoundary
  rw [dite_eq_left hv]
  apply deltaCoordinates_injective
  simpa using he

 
theorem measurableOVExtractor : Draft.MeasurableOVExtractor :=
  ⟨ovBoundary, measurable_ovBoundary, fun _ _ h => ovBoundary_eq_of_ovLimit h⟩

lemma hasOVLimit_iff_boundary (a : Array) :
    HasOVLimit a ↔ OVLimit a (ovBoundary a) := by
  constructor
  · rintro ⟨ω,hω⟩
    simpa only [ovBoundary_eq_of_ovLimit hω] using hω
  · exact fun h => ⟨ovBoundary a,h⟩

lemma measurableSet_hasOVLimit : MeasurableSet {a : Array | HasOVLimit a} := by
  simp_rw [hasOVLimit_iff_boundary, OVLimit, Set.ofPred_and, Set.ofPred_forall]
  refine (MeasurableSet.iInter fun k => ?_).inter
    ((MeasurableSet.iInter fun k => ?_).inter (MeasurableSet.inter ?_ ?_))
  · exact measurableSet_tendsto_fun (fun n => measurable_alphaPlusAt n k)
      ((measurable_alphaPlus_eval k).comp measurable_ovBoundary)
  · exact measurableSet_tendsto_fun (fun n => measurable_alphaMinusAt n k)
      ((measurable_alphaMinus_eval k).comp measurable_ovBoundary)
  · exact measurableSet_tendsto_fun measurable_gamma1At (measurable_gamma1.comp measurable_ovBoundary)
  · exact measurableSet_tendsto_fun measurable_deltaAt (measurable_delta.comp measurable_ovBoundary)

end OrbitalBeta.Foundations
