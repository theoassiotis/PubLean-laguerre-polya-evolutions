module

public import InterlacingDiffusions.Kernel.PhysicalKilledKarlinMcGregor
import Mathlib.Tactic

/-! Ambient interior restriction of the actual finite-physical-endpoint-killed
law. Whole-law identification separately requires actual absence of surviving
terminal boundary mass; reflecting endpoints are not silently discarded. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory CompactlySupported
namespace InterlacingDiffusions

lemma map_interiorChamberReference_withDensity {n : ℕ} (μ : Measure ℝ)
    (I : Set ℝ) (hI : IsOpen I) (d : (Fin n → ℝ) → ℝ) :
    ((interiorChamberReferenceMeasure (n := n) μ I).withDensity
      (fun y => ENNReal.ofReal (d y))).map Subtype.val =
      ((Measure.pi (fun _ : Fin n => μ.restrict I)).restrict (interiorStrictChamber I n)).withDensity
        (fun y => ENNReal.ofReal (d y)) := by
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply measurable_subtype_coe hs,withDensity_apply _ (hs.preimage measurable_subtype_coe),
    withDensity_apply _ hs]
  change (∫⁻ y : interiorStrictChamber I n in Subtype.val ⁻¹' s, ENNReal.ofReal (d y)
    ∂(Measure.pi (fun _ : Fin n => μ.restrict I)).comap Subtype.val) = _
  rw [setLIntegral_subtype (μ := Measure.pi (fun _ : Fin n => μ.restrict I))
    (isOpen_interiorStrictChamber hI n).measurableSet (Subtype.val ⁻¹' s) (fun y => ENNReal.ofReal (d y)),
    Subtype.image_preimage_val,Measure.restrict_restrict hs]
  rw [inter_comm]

/-- If the actual surviving terminal vector lies in I^n almost surely, the
actual killed law is supported on the full strict interior carrier. This is an
explicit no-live-boundary-mass premise, including live reflecting endpoints. -/
lemma physicalEndpointKilledTerminalLaw_ae_mem_interior {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {n : ℕ} (P : Measure Ω)
    (X : ℝ≥0 → Ω → Fin n → ℝ) (I : Set ℝ) (hI : IsOpen I) (E : Finset ℝ) (T : ℝ≥0)
    (x : Fin n → ℝ) (hx : StrictMono x) (hinit : ∀ᵐ ω ∂P, X 0 ω = x)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s => X s ω))
    (hC : MeasurableSet (collisionEvent X T)) (hE : MeasurableSet (physicalEndpointEvent X E T))
    (hXT : Measurable (X T))
    (hinterior : ∀ᵐ ω ∂P, ω ∉ collisionEvent X T → ω ∉ physicalEndpointEvent X E T →
      X T ω ∈ scalarInteriorProduct I n) :
    ∀ᵐ y ∂physicalEndpointKilledTerminalLaw P X E T, y ∈ interiorStrictChamber I n := by
  apply (ae_map_iff hXT.aemeasurable (isOpen_interiorStrictChamber hI n).measurableSet).mpr
  filter_upwards [ae_restrict_of_ae hinit,ae_restrict_of_ae hc,ae_restrict_of_ae hinterior,
    ae_restrict_mem (hC.compl.inter hE.compl)] with ω h0 hcω hIω hsurv
  refine ⟨?_,hIω hsurv.1 hsurv.2⟩
  exact strictMono_of_no_collision (fun s => X s ω) hcω (h0.symm ▸ hx) T (by
    intro s hs
    by_contra hn
    exact hsurv.1 ⟨s,hs,hn⟩)

/-- The unconditional ambient conclusion is precisely an interior restriction,
so every possible live reflecting endpoint atom is retained outside the equality. -/
theorem physicalEndpointKilled_terminal_restriction_identification_of_markov {Ω : Type*}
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
    (∀ᵐ y ∂(Measure.pi (fun _ : Fin n => μ.restrict I)).restrict (interiorStrictChamber I n),
      0 ≤ determinantKernel p x y) ∧
    (physicalEndpointKilledTerminalLaw P X E T).restrict (interiorStrictChamber I n) =
      ((Measure.pi (fun _ : Fin n => μ.restrict I)).restrict (interiorStrictChamber I n)).withDensity
        (fun y => ENNReal.ofReal (determinantKernel p x y)) := by
  have h := physicalEndpointKilled_interior_law_identification_of_markov P ℱ X hXa hc q T hzero x hx hinit
    hind hmarg μ I hI E hEI hfixed p hp hpos hdensity hjoint hmarkov
  refine ⟨(ae_restrict_iff_subtype (isOpen_interiorStrictChamber hI n).measurableSet).mpr h.1,?_⟩
  have he := congrArg (fun ν : Measure (interiorStrictChamber I n) => ν.map Subtype.val) h.2
  rw [physicalEndpointKilledInteriorLaw,map_comap_subtype_coe (isOpen_interiorStrictChamber hI n).measurableSet,
    map_interiorChamberReference_withDensity μ I hI] at he
  exact he

/-- Whole actual killed-law identification when actual no-live-boundary mass
has separately been supplied. It is not inferred from zero occupation. -/
theorem physicalEndpointKilled_terminal_law_identification_of_markov {Ω : Type*}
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
    (hinterior : ∀ᵐ ω ∂P, ω ∉ collisionEvent X T → ω ∉ physicalEndpointEvent X E T →
      X T ω ∈ scalarInteriorProduct I n) :
    (∀ᵐ y ∂(Measure.pi (fun _ : Fin n => μ.restrict I)).restrict (interiorStrictChamber I n),
      0 ≤ determinantKernel p x y) ∧ physicalEndpointKilledTerminalLaw P X E T =
      ((Measure.pi (fun _ : Fin n => μ.restrict I)).restrict (interiorStrictChamber I n)).withDensity
        (fun y => ENNReal.ofReal (determinantKernel p x y)) := by
  have h := physicalEndpointKilled_terminal_restriction_identification_of_markov P ℱ X hXa hc q T hzero x hx hinit
    hind hmarg μ I hI E hEI hfixed p hp hpos hdensity hjoint hmarkov
  have ha := physicalEndpointKilledTerminalLaw_ae_mem_interior P X I hI E T x hx hinit
    (Eventually.of_forall hc) (ℱ.le T _ (measurableSet_collisionEvent ℱ X hXa hc T))
    (ℱ.le T _ (measurableSet_physicalEndpointEvent ℱ X hXa hc E T))
    ((hXa T).mono (ℱ.le T)).measurable hinterior
  exact ⟨h.1,(Measure.restrict_eq_self_of_ae_mem ha).symm.trans h.2⟩

end InterlacingDiffusions
