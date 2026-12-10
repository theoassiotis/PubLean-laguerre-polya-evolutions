module

public import InterlacingDiffusions.Kernel.PhysicalKilledKarlinMcGregorLaw
import Mathlib.Tactic

/-! Whole physical-killed law from an actual scalar no-live-boundary-atom input.
The full scalar law may have atoms at explicitly killed endpoints; surviving
reflecting endpoints outside E are required to have zero terminal mass. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory CompactlySupported
namespace InterlacingDiffusions

/-- Actual scalar full laws supported on I plus the killed endpoints ensure
that a path surviving the literal endpoint-hit event terminates inside I^n.
This is a fixed-time scalar law input, not a consequence of zero occupation. -/
lemma survival_terminal_mem_interior_of_scalar_boundary_support {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {n : ℕ} (P : Measure Ω)
    (X : ℝ≥0 → Ω → Fin n → ℝ) (T : ℝ≥0) (I : Set ℝ) (hI : MeasurableSet I)
    (E : Finset ℝ) (q : Fin n → Measure ℝ)
    (hX : ∀ i, AEMeasurable (fun ω => X T ω i) P)
    (hmarg : ∀ i, P.map (fun ω => X T ω i) = q i)
    (houtside : ∀ i, q i (Iᶜ \ (E : Set ℝ)) = 0) :
    ∀ᵐ ω ∂P, ω ∉ physicalEndpointEvent X E T → X T ω ∈ scalarInteriorProduct I n := by
  have hm : MeasurableSet (Iᶜ \ (E : Set ℝ)) := hI.compl.diff E.finite_toSet.measurableSet
  have hcoord (i : Fin n) : ∀ᵐ ω ∂P, X T ω i ∈ I ∨ X T ω i ∈ E := by
    have hn := houtside i
    rw [← hmarg i,Measure.map_apply_of_aemeasurable (hX i) hm] at hn
    have he : ∀ᵐ ω ∂P, X T ω i ∉ Iᶜ \ (E : Set ℝ) := ae_iff.mpr (by simpa only [not_not,Set.preimage] using hn)
    filter_upwards [he] with ω hω
    by_cases hi : X T ω i ∈ I
    · exact Or.inl hi
    · exact Or.inr (by
        by_contra hE
        exact hω ⟨hi,hE⟩)
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω hsurv i
  rcases hω i with hi | he
  · exact hi
  · exact False.elim (hsurv ⟨T,le_rfl,i,X T ω i,he,rfl⟩)

/-- Whole actual killed-law identification from named actual scalar boundary
mass control. Killed endpoint atoms are retained; no atom-free assertion at a
live reflecting endpoint is inferred from path occupation. -/
theorem physicalEndpointKilled_terminal_law_identification_of_scalar_boundary_support {Ω : Type*}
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
          (chamberAlternatingExtension (interiorChamberCompactExtension f)) (X s ω))

    (houtside : ∀ i, q T (x i) (Iᶜ \ (E : Set ℝ)) = 0) :
    (∀ᵐ y ∂(Measure.pi (fun _ : Fin n => μ.restrict I)).restrict (interiorStrictChamber I n),
      0 ≤ determinantKernel p x y) ∧ physicalEndpointKilledTerminalLaw P X E T =
      ((Measure.pi (fun _ : Fin n => μ.restrict I)).restrict (interiorStrictChamber I n)).withDensity
        (fun y => ENNReal.ofReal (determinantKernel p x y)) := by
  have hXT : Measurable (X T) := ((hXa T).mono (ℱ.le T)).measurable
  have hsurv := survival_terminal_mem_interior_of_scalar_boundary_support P X T I hI.measurableSet E
    (fun i => q T (x i)) (fun i => ((measurable_pi_apply i).comp hXT).aemeasurable) hmarg houtside
  exact physicalEndpointKilled_terminal_law_identification_of_markov P ℱ X hXa hc q T hzero x hx hinit
    hind hmarg μ I hI E hEI hfixed p hp hpos hdensity hjoint hmarkov
    (hsurv.mono fun ω hω _ hE => hω hE)

end InterlacingDiffusions
