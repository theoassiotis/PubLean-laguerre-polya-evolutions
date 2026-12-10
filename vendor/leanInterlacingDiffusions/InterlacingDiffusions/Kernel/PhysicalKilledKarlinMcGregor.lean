module

public import InterlacingDiffusions.Kernel.PhysicalKilledKarlinMcGregorPaths
import Mathlib.Tactic

/-! Actual collision-and-physical-endpoint-killed law, identified on the strict
interior terminal carrier. Full scalar endpoint laws and their Markov/Feller
properties are used; only their interior restrictions have densities. Surviving
reflecting endpoint mass is not discarded in any whole-law assertion. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory CompactlySupported
namespace InterlacingDiffusions

lemma physicalEndpointKilled_test_eq_collisionKilled {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (P : Measure Ω) (X : ℝ≥0 → Ω → Fin n → ℝ) (I : Set ℝ) (E : Finset ℝ) (T : ℝ≥0)
    (hC : MeasurableSet (collisionEvent X T)) (hE : MeasurableSet (physicalEndpointEvent X E T))
    (hEI : ∀ e ∈ E, e ∉ I)
    (hfixed : ∀ᵐ ω ∂P, ∀ s i e, e ∈ E → X s ω i = e → ∀ t, s ≤ t → X t ω i = e)
    (f : (Fin n → ℝ) → ℝ) (hsupport : Function.support f ⊆ scalarInteriorProduct I n) :
    (∫ ω in (collisionEvent X T)ᶜ ∩ (physicalEndpointEvent X E T)ᶜ, f (X T ω) ∂P) =
      ∫ ω in (collisionEvent X T)ᶜ, f (X T ω) ∂P := by
  rw [← integral_indicator (hC.compl.inter hE.compl),← integral_indicator hC.compl]
  apply integral_congr_ae
  filter_upwards [hfixed] with ω hfω
  by_cases hcoll : ω ∈ collisionEvent X T
  · simp [hcoll]
  · by_cases hhit : ω ∈ physicalEndpointEvent X E T
    · have hz : f (X T ω) = 0 := Function.notMem_support.mp (fun h =>
        terminal_outside_of_physicalEndpointEvent X I E hEI T ω hfω hhit (hsupport h))
      simp [hcoll,hhit,hz]
    · simp [hcoll,hhit]

/-- The actual survival-weighted determinant test identity. Physical hitting
is the literal event, and absorption after a killed endpoint hit is an actual
path property, not an assumption of the desired killed transition law. -/
theorem physicalEndpointKilled_integral_eq_determinant_of_markov {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : StronglyAdapted ℱ X) (hc : ∀ ω, Continuous (fun s => X s ω))
    (q : ℝ≥0 → ℝ → Measure ℝ) [∀ t a, SigmaFinite (q t a)] (T : ℝ≥0)
    (hzero : ∀ a, q 0 a = Measure.dirac a) (x : Fin n → ℝ)
    (hx : StrictMono x) (hinit : ∀ᵐ ω ∂P, X 0 ω = x)
    (hind : ProbabilityTheory.iIndepFun (fun i ω => X T ω i) P)
    (hmarg : ∀ i, P.map (fun ω => X T ω i) = q T (x i))
    (μ : Measure ℝ) [SigmaFinite μ] (I : Set ℝ) (hI : MeasurableSet I)
    (E : Finset ℝ) (hEI : ∀ e ∈ E, e ∉ I)
    (hfixed : ∀ᵐ ω ∂P, ∀ s i e, e ∈ E → X s ω i = e → ∀ t, s ≤ t → X t ω i = e)
    (p : ℝ → ℝ → ℝ) (hp : ∀ i, Measurable (p (x i))) (hpos : ∀ i a, a ∈ I → 0 ≤ p (x i) a)
    (hdensity : ∀ i, (q T (x i)).restrict I = (μ.restrict I).withDensity (fun a => ENNReal.ofReal (p (x i) a)))
    (f : (Fin n → ℝ) → ℝ) (hf : Continuous f) (hfcompact : HasCompactSupport f)
    (hfsupport : Function.support f ⊆ interiorStrictChamber I n)
    (hjoint : Continuous (fun rz : ℝ≥0 × (Fin n → ℝ) =>
      independentTransitionAction q rz.1 (chamberAlternatingExtension f) rz.2))
    (hmarkov : ∀ s, s ≤ T → P[fun ω => chamberAlternatingExtension f (X T ω) | ℱ s] =ᵐ[P]
      fun ω => independentTransitionAction q (T-s) (chamberAlternatingExtension f) (X s ω)) :
    (∫ ω in (collisionEvent X T)ᶜ ∩ (physicalEndpointEvent X E T)ᶜ, f (X T ω) ∂P) =
      ∫ y in strictChamber n, determinantKernel p x y * f y
        ∂Measure.pi (fun _ : Fin n => μ.restrict I) := by
  rw [physicalEndpointKilled_test_eq_collisionKilled P X I E T
    (ℱ.le T _ (measurableSet_collisionEvent ℱ X hXa hc T))
    (ℱ.le T _ (measurableSet_physicalEndpointEvent ℱ X hXa hc E T)) hEI hfixed f
    (fun y hy => (hfsupport hy).2)]
  exact killed_terminal_integral_eq_determinant_of_interior_density P ℱ X hXa hc q T hzero x hx hinit
    hind hmarg μ I hI p hp hpos hdensity f hf hfcompact hfsupport hjoint hmarkov

/-- Actual killed law viewed only on its strict interior terminal carrier. -/
def physicalEndpointKilledInteriorLaw {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (P : Measure Ω) (X : ℝ≥0 → Ω → Fin n → ℝ) (I : Set ℝ) (E : Finset ℝ) (T : ℝ≥0) :
    Measure (interiorStrictChamber I n) := (physicalEndpointKilledTerminalLaw P X E T).comap Subtype.val

def interiorChamberReferenceMeasure {n : ℕ} (μ : Measure ℝ) (I : Set ℝ) :
    Measure (interiorStrictChamber I n) :=
  (Measure.pi (fun _ : Fin n => μ.restrict I)).comap Subtype.val

lemma integral_interiorChamberCompactExtension {n : ℕ} {I : Set ℝ} (hI : IsOpen I)
    (f : C_c(interiorStrictChamber I n, ℝ)) (ν : Measure (Fin n → ℝ)) :
    (∫ y : interiorStrictChamber I n, f y ∂ν.comap Subtype.val) =
      ∫ y, interiorChamberCompactExtension f y ∂ν := by
  calc
    _ = ∫ y in interiorStrictChamber I n, interiorChamberCompactExtension f y ∂ν := by
      simpa only [interiorChamberCompactExtension_apply] using
        integral_subtype_comap (isOpen_interiorStrictChamber hI n).measurableSet (interiorChamberCompactExtension f)
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy =>
      Function.notMem_support.mp (fun h => hy (support_interiorChamberCompactExtension f h))

lemma integral_interiorChamberCompactExtension_mul {n : ℕ} {I : Set ℝ} (hI : IsOpen I)
    (f : C_c(interiorStrictChamber I n, ℝ)) (ν : Measure (Fin n → ℝ)) (d : (Fin n → ℝ) → ℝ) :
    (∫ y : interiorStrictChamber I n, d y * f y ∂ν.comap Subtype.val) =
      ∫ y in strictChamber n, d y * interiorChamberCompactExtension f y ∂ν := by
  have hc : ∀ y ∉ interiorStrictChamber I n, d y * interiorChamberCompactExtension f y = 0 := by
    intro y hy
    rw [Function.notMem_support.mp (fun h => hy (support_interiorChamberCompactExtension f h)),mul_zero]
  have hs : ∀ y ∉ strictChamber n, d y * interiorChamberCompactExtension f y = 0 := by
    intro y hy
    exact hc y (fun h => hy h.1)
  calc
    _ = ∫ y in interiorStrictChamber I n, d y * interiorChamberCompactExtension f y ∂ν := by
      simpa only [interiorChamberCompactExtension_apply] using
        integral_subtype_comap (isOpen_interiorStrictChamber hI n).measurableSet
          (fun y => d y * interiorChamberCompactExtension f y)
    _ = ∫ y, d y * interiorChamberCompactExtension f y ∂ν :=
      setIntegral_eq_integral_of_forall_compl_eq_zero hc
    _ = _ := (setIntegral_eq_integral_of_forall_compl_eq_zero hs).symm

/-- Exact identification of the actual physically killed law on its strict
interior carrier, and positivity there derived from the signed test identity.
Live reflecting endpoint mass is outside this explicitly restricted conclusion. -/
theorem physicalEndpointKilled_interior_law_identification_of_markov {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : StronglyAdapted ℱ X) (hc : ∀ ω, Continuous (fun s => X s ω))
    (q : ℝ≥0 → ℝ → Measure ℝ) [∀ t a, SigmaFinite (q t a)] (T : ℝ≥0)
    (hzero : ∀ a, q 0 a = Measure.dirac a) (x : Fin n → ℝ)
    (hx : StrictMono x) (hinit : ∀ᵐ ω ∂P, X 0 ω = x)
    (hind : ProbabilityTheory.iIndepFun (fun i ω => X T ω i) P)
    (hmarg : ∀ i, P.map (fun ω => X T ω i) = q T (x i))
    (μ : Measure ℝ) [SigmaFinite μ] (I : Set ℝ) (hI : IsOpen I)
    (E : Finset ℝ) (hEI : ∀ e ∈ E, e ∉ I)
    (hfixed : ∀ᵐ ω ∂P, ∀ s i e, e ∈ E → X s ω i = e → ∀ t, s ≤ t → X t ω i = e)
    (p : ℝ → ℝ → ℝ) (hp : ∀ i, Measurable (p (x i))) (hpos : ∀ i a, a ∈ I → 0 ≤ p (x i) a)
    (hdensity : ∀ i, (q T (x i)).restrict I = (μ.restrict I).withDensity (fun a => ENNReal.ofReal (p (x i) a)))
    (hjoint : ∀ f : C_c(interiorStrictChamber I n, ℝ), Continuous
      (fun rz : ℝ≥0 × (Fin n → ℝ) => independentTransitionAction q rz.1
        (chamberAlternatingExtension (interiorChamberCompactExtension f)) rz.2))
    (hmarkov : ∀ (f : C_c(interiorStrictChamber I n, ℝ)) s, s ≤ T →
      P[fun ω => chamberAlternatingExtension (interiorChamberCompactExtension f) (X T ω) | ℱ s] =ᵐ[P]
        fun ω => independentTransitionAction q (T-s)
          (chamberAlternatingExtension (interiorChamberCompactExtension f)) (X s ω)) :
    (∀ᵐ (y : interiorStrictChamber I n) ∂(interiorChamberReferenceMeasure (n := n) μ I),
      0 ≤ determinantKernel p x y) ∧ physicalEndpointKilledInteriorLaw P X I E T =
      (interiorChamberReferenceMeasure (n := n) μ I).withDensity
        (fun y => ENNReal.ofReal (determinantKernel p x y)) := by
  have : LocallyCompactSpace (interiorStrictChamber I n) := (isOpen_interiorStrictChamber hI n).locallyCompactSpace
  let ν := physicalEndpointKilledInteriorLaw P X I E T
  let M := interiorChamberReferenceMeasure (n := n) μ I
  have hXT : Measurable (X T) := ((hXa T).mono (ℱ.le T)).measurable
  have hprob (i : Fin n) : IsProbabilityMeasure (q T (x i)) := by rw [← hmarg i]; infer_instance
  let := hprob
  have hpi (i : Fin n) : Integrable (p (x i)) (μ.restrict I) :=
    integrable_interior_scalarDensity (q T (x i)) μ I hI.measurableSet _ (hp i) (hpos i) (hdensity i)
  have hk : Integrable (fun y : interiorStrictChamber I n => determinantKernel p x y) M :=
    (integrableOn_iff_comap_subtypeVal (isOpen_interiorStrictChamber hI n).measurableSet).mp
      (integrable_determinantKernel_of_scalar (μ.restrict I) p x hpi).integrableOn
  have : IsFiniteMeasure ν := by
    dsimp [ν,physicalEndpointKilledInteriorLaw,physicalEndpointKilledTerminalLaw]
    infer_instance
  apply measure_identification_of_signed_compact_tests ν M _ hk
  intro f
  change (∫ y : interiorStrictChamber I n, f y ∂(physicalEndpointKilledTerminalLaw P X E T).comap Subtype.val) = _
  rw [integral_interiorChamberCompactExtension hI]
  change (∫ y, interiorChamberCompactExtension f y
    ∂(P.restrict ((collisionEvent X T)ᶜ ∩ (physicalEndpointEvent X E T)ᶜ)).map (X T)) = _
  rw [integral_map hXT.aemeasurable (continuous_interiorChamberCompactExtension hI f).measurable.aestronglyMeasurable]
  rw [physicalEndpointKilled_integral_eq_determinant_of_markov P ℱ X hXa hc q T hzero x hx hinit hind hmarg
    μ I hI.measurableSet E hEI hfixed p hp hpos hdensity (interiorChamberCompactExtension f)
    (continuous_interiorChamberCompactExtension hI f) (hasCompactSupport_interiorChamberCompactExtension f)
    (support_interiorChamberCompactExtension f) (hjoint f) (hmarkov f)]
  exact (integral_interiorChamberCompactExtension_mul hI f _ (determinantKernel p x)).symm

end InterlacingDiffusions
