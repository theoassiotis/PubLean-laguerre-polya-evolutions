module

public import OrbitalBeta.Foundations.ProbabilityKernelWeakMeasurable
public import OrbitalBeta.Foundations.ExtremalLawBorel
public import OrbitalBeta.Boundary.InfinityClassification
public import OrbitalBeta.Boundary.FiniteMixtureReduction

/-! Eventwise measurability of a finite pure family from an explicit
orbital-prefix weak-limit theorem. The canonical infinity array provides
a measurable O-V approximation for every parameter. The finite weak-limit
premise remains explicit; no classification or law-space standard-Borel
instance is assumed. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
namespace OrbitalBeta
open Draft Foundations

/-- Measurability of every finite-prefix law implies Giry measurability
of the entire array-law family. Finite cylinders generate the existing
product sigma algebra. -/
theorem measurable_arrayLaw_of_measurable_arrayPrefixLaw
    {S : Type*} [MeasurableSpace S] (μ : S → Draft.Law)
    (hμ : ∀ k, Measurable (fun x => arrayPrefixLaw (μ x) k)) :
    Measurable μ := by
  classical
  have : ∀ x, IsProbabilityMeasure (μ x : Measure Draft.Array) := fun _ => inferInstance
  apply Measurable.subtype_mk
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (μ := fun x => (μ x : Measure Draft.Array))
    (S := measurableCylinders (fun n => Row (n+1)))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
  intro E hE
  obtain ⟨I, U, hU, rfl⟩ := (mem_measurableCylinders E).mp hE
  let m : ℕ := I.sup id
  have hIm (i : I) : i.val < m+1 :=
    Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property)
  let proj : OrbitalPrefix (m+1) → ((i : I) → Row (i.val+1)) :=
    fun p i => prefixRows (m+1) p ⟨i.val, hIm i⟩
  have hp : Measurable proj := Measurable.of_eval fun i => measurable_prefixRow _ _
  have hpre : MeasurableSet (proj ⁻¹' U) := hp hU
  have hevent : cylinder I U = arrayPrefix m ⁻¹' (proj ⁻¹' U) := by
    ext a
    change (fun i : I => a i.val) ∈ U ↔ proj (arrayPrefix m a) ∈ U
    have heq : proj (arrayPrefix m a) = (fun i : I => a i.val) :=
      funext fun i => arrayPrefix_row m a ⟨i.val,hIm i⟩
    rw [heq]
  have hm : Measurable (fun x =>
      (arrayPrefixLaw (μ x) m : Measure (OrbitalPrefix (m+1))) (proj ⁻¹' U)) :=
    (Measure.measurable_coe hpre).comp (measurable_subtype_coe.comp (hμ m))
  convert hm using 1
  funext x
  change (μ x : Measure Draft.Array) (cylinder I U) =
    Measure.map (arrayPrefix m) (μ x : Measure Draft.Array) (proj ⁻¹' U)
  rw [Measure.map_apply (measurable_arrayPrefix m) hpre, hevent]

/-- Only weak convergence along the fixed measurable canonical O-V
approximation is needed to establish eventwise measurability. -/
theorem pureMeasurable_of_canonical_orbitalPrefixLaw_tendsto
    (θ : Theta) (pure : Omega → Draft.Law)
    (hlimit : ∀ (ω : Omega) (k : ℕ),
      Tendsto (fun n => orbitalPrefixLaw θ k n (infinityArray ω)) atTop
        (𝓝 (arrayPrefixLaw (pure ω) k))) :
    PureMeasurable pure := by
  have hpure : Measurable pure := by
    apply measurable_arrayLaw_of_measurable_arrayPrefixLaw
    intro k
    exact measurable_probabilityMeasure_of_tendsto
      (fun n ω => orbitalPrefixLaw θ k n (infinityArray ω))
      (fun ω => arrayPrefixLaw (pure ω) k)
      (fun n => (measurable_orbitalPrefixLaw θ k n).comp measurable_infinityArray)
      (fun ω => hlimit ω k)
  intro E hE
  exact (Measure.measurable_coe hE).comp (measurable_subtype_coe.comp hpure)

/-- Proposition 3.3 in its deterministic O-V approximation form supplies
the preceding canonical convergence premise. Its proof remains an explicit
input here, while the measurable canonical approximation is constructed. -/
theorem pureMeasurable_of_ov_orbitalPrefixLaw_tendsto
    (θ : Theta) (pure : Omega → Draft.Law)
    (hlimit : ∀ (a : Draft.Array) (ω : Omega), OVLimit a ω → ∀ k,
      Tendsto (fun n => orbitalPrefixLaw θ k n a) atTop
        (𝓝 (arrayPrefixLaw (pure ω) k))) :
    PureMeasurable pure :=
  pureMeasurable_of_canonical_orbitalPrefixLaw_tendsto θ pure
    (fun ω k => hlimit (infinityArray ω) ω (infinityArray_ovLimit ω) k)

/-- Finite mixture reduction with no separate pure-measurability or
standard-Borel abstract-boundary premise. Both remaining mathematical
inputs, classification and deterministic orbital-prefix convergence,
are explicit arguments. -/
def boundaryInterfaceOfClassificationOfOrbitalPrefixLimit
    (t : PositiveTheta) (pure : Omega → Draft.Law)
    (hc : Classification (.finite t) (dixonAnderson (.finite t)) pure)
    (hlimit : ∀ (a : Draft.Array) (ω : Omega), OVLimit a ω → ∀ k,
      Tendsto (fun n => orbitalPrefixLaw (.finite t) k n a) atTop
        (𝓝 (arrayPrefixLaw (pure ω) k))) :
    BoundaryInterface t :=
  boundaryInterfaceOfClassification t pure
    (pureMeasurable_of_ov_orbitalPrefixLaw_tendsto (.finite t) pure hlimit) hc

end OrbitalBeta
