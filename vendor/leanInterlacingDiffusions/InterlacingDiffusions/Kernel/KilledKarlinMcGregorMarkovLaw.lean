module

public import InterlacingDiffusions.Kernel.KilledKarlinMcGregorMarkov
public import InterlacingDiffusions.Kernel.SignedCompactTestIdentification
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! Determine the actual collision-killed law on the strict-chamber subtype
from deterministic-time Markov and joint Feller compact tests. Every compact
subtype test is genuinely extended by zero to the ambient real product. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped NNReal BigOperators ProbabilityTheory CompactlySupported

namespace InterlacingDiffusions

/-- The strictly ordered real chamber is open in the actual finite product. -/
theorem isOpen_strictChamber (n : ℕ) : IsOpen (strictChamber n) := by
  change IsOpen {y : Fin n → ℝ | ∀ i j, i < j → y i < y j}
  simp only [ofPred_forall]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  apply isOpen_iInter_of_finite
  intro _
  exact isOpen_lt (continuous_apply i) (continuous_apply j)

/-- The literal zero extension of a compact continuous chamber-subtype test. -/
def chamberCompactExtension {n : ℕ} (f : C_c(strictChamber n, ℝ)) : (Fin n → ℝ) → ℝ :=
  Subtype.val.extend f 0

theorem chamberCompactExtension_apply {n : ℕ} (f : C_c(strictChamber n, ℝ))
    (y : strictChamber n) : chamberCompactExtension f y = f y :=
  congrFun (Function.extend_comp Subtype.val_injective f 0) y

theorem continuous_chamberCompactExtension {n : ℕ} (f : C_c(strictChamber n, ℝ)) :
    Continuous (chamberCompactExtension f) :=
  HasCompactSupport.continuous_extend_zero (isOpen_strictChamber n) f.continuous f.hasCompactSupport

theorem hasCompactSupport_chamberCompactExtension {n : ℕ} (f : C_c(strictChamber n, ℝ)) :
    HasCompactSupport (chamberCompactExtension f) :=
  f.hasCompactSupport.extend_zero continuous_subtype_val

theorem support_chamberCompactExtension {n : ℕ} (f : C_c(strictChamber n, ℝ)) :
    Function.support (chamberCompactExtension f) ⊆ strictChamber n := by
  apply Function.support_extend_zero_subset.trans
  rintro y ⟨z, _, rfl⟩
  exact z.property

theorem chamberCompactExtension_eq_zero_of_notMem {n : ℕ}
    (f : C_c(strictChamber n, ℝ)) {y : Fin n → ℝ} (hy : y ∉ strictChamber n) :
    chamberCompactExtension f y = 0 :=
  Function.notMem_support.mp (fun h => hy (support_chamberCompactExtension f h))

/-- Actual Bochner integral transfer from a subtype compact test to its zero
extension against an arbitrary ambient measure. -/
theorem integral_chamberCompactExtension {n : ℕ} (f : C_c(strictChamber n, ℝ))
    (ν : Measure (Fin n → ℝ)) :
    (∫ y : strictChamber n, f y ∂ν.comap Subtype.val) =
      ∫ y, chamberCompactExtension f y ∂ν := by
  calc
    _ = ∫ y in strictChamber n, chamberCompactExtension f y ∂ν := by
      simpa only [chamberCompactExtension_apply] using
        integral_subtype_comap (measurableSet_strictChamber n) (chamberCompactExtension f)
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy => chamberCompactExtension_eq_zero_of_notMem f hy)

/-- Signed density/test integral transfer uses the same actual zero extension. -/
theorem integral_chamberCompactExtension_mul {n : ℕ} (f : C_c(strictChamber n, ℝ))
    (M : Measure (Fin n → ℝ)) (d : (Fin n → ℝ) → ℝ) :
    (∫ y : strictChamber n, d y * f y ∂M.comap Subtype.val) =
      ∫ y in strictChamber n, d y * chamberCompactExtension f y ∂M := by
  simpa only [chamberCompactExtension_apply] using
    integral_subtype_comap (measurableSet_strictChamber n)
      (fun y => d y * chamberCompactExtension f y)

/-- The actual killed terminal law, viewed on its strict live chamber. This
is a comap of the actual path law; it contains no candidate density. -/
def collisionKilledChamberLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n : ℕ} (P : Measure Ω) (X : ℝ≥0 → Ω → Fin n → ℝ) (T : ℝ≥0) :
    Measure (strictChamber n) := (collisionKilledTerminalLaw P X T).comap Subtype.val

/-- The actual product reference measure on the strict-chamber subtype. -/
def chamberReferenceMeasure {n : ℕ} (μ : Measure ℝ) : Measure (strictChamber n) :=
  (Measure.pi (fun _ : Fin n => μ)).comap Subtype.val

/-- The actual collision-killed law is supported on its strict live chamber.
This uses continuous paths and the actual strictly ordered initial state. -/
theorem collisionKilledTerminalLaw_ae_mem_chamber {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {n : ℕ} (P : Measure Ω)
    (X : ℝ≥0 → Ω → Fin n → ℝ) (T : ℝ≥0) (x : Fin n → ℝ)
    (hx : StrictMono x) (hinit : ∀ᵐ ω ∂P, X 0 ω = x)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s => X s ω))
    (hC : MeasurableSet (collisionEvent X T)) (hXT : Measurable (X T)) :
    ∀ᵐ y ∂collisionKilledTerminalLaw P X T, y ∈ strictChamber n := by
  apply (ae_map_iff hXT.aemeasurable (measurableSet_strictChamber n)).mpr
  filter_upwards [ae_restrict_of_ae hinit, ae_restrict_of_ae hc,
    ae_restrict_mem hC.compl] with ω hω0 hωc hωC
  exact strictMono_of_no_collision (fun s => X s ω) hωc (hω0.symm ▸ hx) T (by
    intro s hs
    by_contra hn
    exact hωC ⟨s, hs, hn⟩)

/-- Mapping the actual live-subtype law back to the real product recovers the
whole actual killed law, with no lost boundary mass. -/
theorem map_collisionKilledChamberLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n : ℕ} (P : Measure Ω) (X : ℝ≥0 → Ω → Fin n → ℝ) (T : ℝ≥0)
    (x : Fin n → ℝ) (hx : StrictMono x) (hinit : ∀ᵐ ω ∂P, X 0 ω = x)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s => X s ω))
    (hC : MeasurableSet (collisionEvent X T)) (hXT : Measurable (X T)) :
    (collisionKilledChamberLaw P X T).map Subtype.val = collisionKilledTerminalLaw P X T := by
  rw [collisionKilledChamberLaw, map_comap_subtype_coe (measurableSet_strictChamber n)]
  exact Measure.restrict_eq_self_of_ae_mem
    (collisionKilledTerminalLaw_ae_mem_chamber P X T x hx hinit hc hC hXT)

/-- Mapping a subtype density gives exactly the ambient density restricted to
the same chamber. This is an actual measure identity with the reference comap. -/
theorem map_chamberReference_withDensity {n : ℕ} (μ : Measure ℝ)
    (d : (Fin n → ℝ) → ℝ) :
    ((chamberReferenceMeasure (n := n) μ).withDensity
      (fun y => ENNReal.ofReal (d y))).map Subtype.val =
      ((Measure.pi (fun _ : Fin n => μ)).restrict (strictChamber n)).withDensity
        (fun y => ENNReal.ofReal (d y)) := by
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply measurable_subtype_coe hs,
    withDensity_apply _ (hs.preimage measurable_subtype_coe),
    withDensity_apply _ hs]
  change (∫⁻ y : strictChamber n in Subtype.val ⁻¹' s, ENNReal.ofReal (d y)
    ∂(Measure.pi (fun _ : Fin n => μ)).comap Subtype.val) = _
  rw [setLIntegral_subtype (μ := Measure.pi (fun _ : Fin n => μ))
    (measurableSet_strictChamber n) (Subtype.val ⁻¹' s) (fun y => ENNReal.ofReal (d y)),
    Subtype.image_preimage_val,
    Measure.restrict_restrict hs]
  rw [inter_comm]

/-- Actual deterministic-time Markov and joint Feller inputs identify the
collision-killed chamber law. All C_c tests on the live subtype are included by
proved continuous compact zero extension. The stopped law and positivity of
the determinant are conclusions, not hypotheses. -/
theorem killed_chamber_law_identification_of_markov {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : StronglyAdapted ℱ X) (hc : ∀ ω, Continuous (fun s => X s ω))
    (q : ℝ≥0 → ℝ → Measure ℝ) [∀ t a, SigmaFinite (q t a)] (T : ℝ≥0)
    (hzero : ∀ a, q 0 a = Measure.dirac a) (x : Fin n → ℝ)
    (hx : StrictMono x) (hinit : ∀ᵐ ω ∂P, X 0 ω = x)
    (hind : ProbabilityTheory.iIndepFun (fun i ω => X T ω i) P)
    (hmarg : ∀ i, P.map (fun ω => X T ω i) = q T (x i))
    (μ : Measure ℝ) [SigmaFinite μ] (p : ℝ → ℝ → ℝ)
    (hp : ∀ i, Measurable (p (x i))) (hpos : ∀ i a, 0 ≤ p (x i) a)
    (hdensity : ∀ i, q T (x i) = μ.withDensity (fun a => ENNReal.ofReal (p (x i) a)))
    (hjoint : ∀ f : C_c(strictChamber n, ℝ), Continuous
      (fun rz : ℝ≥0 × (Fin n → ℝ) => independentTransitionAction q rz.1
        (chamberAlternatingExtension (chamberCompactExtension f)) rz.2))
    (hmarkov : ∀ (f : C_c(strictChamber n, ℝ)) s, s ≤ T →
      P[fun ω => chamberAlternatingExtension (chamberCompactExtension f) (X T ω) | ℱ s] =ᵐ[P]
        fun ω => independentTransitionAction q (T - s)
          (chamberAlternatingExtension (chamberCompactExtension f)) (X s ω)) :
    (∀ᵐ (y : strictChamber n) ∂(chamberReferenceMeasure (n := n) μ), 0 ≤ determinantKernel p x y) ∧
    collisionKilledChamberLaw P X T =
      (chamberReferenceMeasure (n := n) μ).withDensity
        (fun y => ENNReal.ofReal (determinantKernel p x y)) := by
  have : LocallyCompactSpace (strictChamber n) := (isOpen_strictChamber n).locallyCompactSpace
  let ν := collisionKilledChamberLaw P X T
  let M := chamberReferenceMeasure (n := n) μ
  have hXT : Measurable (X T) := ((hXa T).mono (ℱ.le T)).measurable
  have hpi (i : Fin n) : Integrable (p (x i)) μ := by
    have hdi : P.map (fun ω => X T ω i) =
        μ.withDensity (fun a => ENNReal.ofReal (p (x i) a)) :=
      (hmarg i).trans (hdensity i)
    have : IsProbabilityMeasure (μ.withDensity (fun a => ENNReal.ofReal (p (x i) a))) := by
      rw [← hdi]
      infer_instance
    exact integrable_scalarDensity_of_finite μ _ (hp i) (hpos i)
  have hk : Integrable (fun y : strictChamber n => determinantKernel p x y) M :=
    (integrableOn_iff_comap_subtypeVal (measurableSet_strictChamber n)).mp
      (integrable_determinantKernel_of_scalar μ p x hpi).integrableOn
  have : IsFiniteMeasure ν := by
    dsimp [ν, collisionKilledChamberLaw, collisionKilledTerminalLaw]
    infer_instance
  apply measure_identification_of_signed_compact_tests ν M _ hk
  intro f
  change (∫ y : strictChamber n, f y
    ∂(collisionKilledTerminalLaw P X T).comap Subtype.val) = _
  rw [integral_chamberCompactExtension]
  change (∫ y, chamberCompactExtension f y
    ∂(P.restrict (collisionEvent X T)ᶜ).map (X T)) = _
  rw [integral_map hXT.aemeasurable (continuous_chamberCompactExtension f).measurable.aestronglyMeasurable]
  rw [killed_terminal_integral_eq_determinant_of_markov P ℱ X hXa hc q T hzero x hx hinit
    hind hmarg μ p hp hpos hdensity (chamberCompactExtension f)
    (continuous_chamberCompactExtension f) (hasCompactSupport_chamberCompactExtension f)
    (support_chamberCompactExtension f) (hjoint f) (hmarkov f)]
  exact (integral_chamberCompactExtension_mul f _ (determinantKernel p x)).symm

/-- Equality of the whole actual collision-killed terminal law with the ordered
determinant density, derived from deterministic-time Markov and genuine joint
Feller compact tests. The live-subtype proof loses no mass because support on
the strict chamber was proved from actual continuous paths. -/
theorem killed_terminal_law_identification_of_markov {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : StronglyAdapted ℱ X) (hc : ∀ ω, Continuous (fun s => X s ω))
    (q : ℝ≥0 → ℝ → Measure ℝ) [∀ t a, SigmaFinite (q t a)] (T : ℝ≥0)
    (hzero : ∀ a, q 0 a = Measure.dirac a) (x : Fin n → ℝ)
    (hx : StrictMono x) (hinit : ∀ᵐ ω ∂P, X 0 ω = x)
    (hind : ProbabilityTheory.iIndepFun (fun i ω => X T ω i) P)
    (hmarg : ∀ i, P.map (fun ω => X T ω i) = q T (x i))
    (μ : Measure ℝ) [SigmaFinite μ] (p : ℝ → ℝ → ℝ)
    (hp : ∀ i, Measurable (p (x i))) (hpos : ∀ i a, 0 ≤ p (x i) a)
    (hdensity : ∀ i, q T (x i) = μ.withDensity (fun a => ENNReal.ofReal (p (x i) a)))
    (hjoint : ∀ f : C_c(strictChamber n, ℝ), Continuous
      (fun rz : ℝ≥0 × (Fin n → ℝ) => independentTransitionAction q rz.1
        (chamberAlternatingExtension (chamberCompactExtension f)) rz.2))
    (hmarkov : ∀ (f : C_c(strictChamber n, ℝ)) s, s ≤ T →
      P[fun ω => chamberAlternatingExtension (chamberCompactExtension f) (X T ω) | ℱ s] =ᵐ[P]
        fun ω => independentTransitionAction q (T - s)
          (chamberAlternatingExtension (chamberCompactExtension f)) (X s ω)) :
    (∀ᵐ y ∂(Measure.pi (fun _ : Fin n => μ)).restrict (strictChamber n),
      0 ≤ determinantKernel p x y) ∧
    collisionKilledTerminalLaw P X T =
      ((Measure.pi (fun _ : Fin n => μ)).restrict (strictChamber n)).withDensity
        (fun y => ENNReal.ofReal (determinantKernel p x y)) := by
  have h := killed_chamber_law_identification_of_markov P ℱ X hXa hc q T hzero x hx hinit
    hind hmarg μ p hp hpos hdensity hjoint hmarkov
  have hXT : Measurable (X T) := ((hXa T).mono (ℱ.le T)).measurable
  have hC : MeasurableSet (collisionEvent X T) :=
    ℱ.le T _ (measurableSet_collisionEvent ℱ X hXa hc T)
  refine ⟨(ae_restrict_iff_subtype (measurableSet_strictChamber n)).mpr h.1, ?_⟩
  have he := congrArg (fun ν : Measure (strictChamber n) => ν.map Subtype.val) h.2
  rw [map_collisionKilledChamberLaw P X T x hx hinit (Filter.Eventually.of_forall hc) hC hXT,
    map_chamberReference_withDensity] at he
  exact he

end InterlacingDiffusions
