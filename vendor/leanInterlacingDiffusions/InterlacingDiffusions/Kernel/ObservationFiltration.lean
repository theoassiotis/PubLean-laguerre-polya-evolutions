module
public import InterlacingDiffusions.Kernel.ConditionalLink
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.PiSystem
public import Mathlib.Probability.Process.Filtration

/-! A genuine finite-cylinder to full observation sigma-algebra bridge for the
Markov-functions argument. The finite-cylinder moment laws remain explicit
inputs; no process transition law or full-past posterior is assumed or constructed. -/

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal
namespace InterlacingDiffusions

/-- The sigma-algebra of all supplied observations, with no countability restriction. -/
@[instance_reducible] def observationSpace {Ω ι A : Type*} [mA : MeasurableSpace A]
    (X : ι → Ω → A) : MeasurableSpace Ω := ⨆ i, mA.comap (X i)

/-- Equality of all finite observation moments identifies the conditional
expectation for the entire observation sigma-algebra, by the pi-lambda theorem.
The empty finite family supplies equality of whole-space integrals. -/
theorem condExp_iSup_of_finite_intersections {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsFiniteMeasure P] (m : ι → MeasurableSpace Ω)
    (hm : ∀ i, m i ≤ mΩ) (f g : Ω → ℝ)
    (hf : Integrable f P) (hg : Integrable g P)
    (hgm : AEStronglyMeasurable[⨆ i, m i] g P)
    (hcyl : ∀ (I : Finset ι) (s : ι → Set Ω),
      (∀ i ∈ I, MeasurableSet[m i] (s i)) →
      (∫ ω in ⋂ i ∈ I, s i, g ω ∂P) = ∫ ω in ⋂ i ∈ I, s i, f ω ∂P) :
    P[f | ⨆ i, m i] =ᵐ[P] g := by
  classical
  let N : MeasurableSpace Ω := ⨆ i, m i
  have hN : N ≤ mΩ := iSup_le hm
  let C : Set (Set Ω) := generatePiSystem (⋃ i, {s | MeasurableSet[m i] s})
  have hgen : N = MeasurableSpace.generateFrom C := by
    change (⨆ i, m i) = MeasurableSpace.generateFrom
      (generatePiSystem (⋃ i, {s | MeasurableSet[m i] s}))
    rw [generateFrom_generatePiSystem_eq]
    exact (MeasurableSpace.generateFrom_iUnion_measurableSet m).symm
  have hbase (s : Set Ω) (hs : s ∈ C) :
      (∫ ω in s, g ω ∂P) = ∫ ω in s, f ω ∂P := by
    obtain ⟨I, u, hu, humeas⟩ := mem_generatePiSystem_iUnion_elim
      (fun i => @MeasurableSpace.isPiSystem_measurableSet Ω (m i)) s hs
    rw [hu]
    exact hcyl I u humeas
  have hwhole : (∫ ω, g ω ∂P) = ∫ ω, f ω ∂P := by
    simpa using hcyl ∅ (fun _ => univ) (by simp)
  have hall : ∀ s, MeasurableSet[N] s → (∫ ω in s, g ω ∂P) = ∫ ω in s, f ω ∂P := by
    apply @MeasurableSpace.induction_on_inter Ω N
      (fun s _ => (∫ ω in s, g ω ∂P) = ∫ ω in s, f ω ∂P)
      C hgen (isPiSystem_generatePiSystem _)
    · simp
    · exact hbase
    · intro s hs heq
      rw [setIntegral_compl (hN s hs) hg, setIntegral_compl (hN s hs) hf, hwhole, heq]
    · intro s hd hs heq
      rw [integral_iUnion (fun i => hN _ (hs i)) hd hg.integrableOn,
        integral_iUnion (fun i => hN _ (hs i)) hd hf.integrableOn]
      exact tsum_congr heq
  exact (ae_eq_condExp_of_forall_setIntegral_eq hN hf
    (fun _ _ _ => hg.integrableOn) (fun s hs _ => hall s hs) hgm).symm

/-- All measurable observations give a sub-sigma-algebra of the original space. -/
theorem observationSpace_le {Ω ι A : Type*} {mΩ : MeasurableSpace Ω}
    [mA : MeasurableSpace A] (X : ι → Ω → A) (hX : ∀ i, Measurable (X i)) :
    observationSpace X ≤ mΩ := iSup_le (fun i => (hX i).comap_le)

/-- Each observation is measurable in the full observation sigma-algebra. -/
theorem measurable_observationSpace {Ω ι A : Type*} [mA : MeasurableSpace A]
    (X : ι → Ω → A) (i : ι) : @Measurable Ω A (observationSpace X) mA (X i) := by
  exact measurable_iff_comap_le.mpr (le_iSup (fun i => mA.comap (X i)) i)

/-- The actual linked law has the link's Bochner integral as its conditional
expectation given the observed coordinate. This remains a one-law statement. -/
theorem condExp_link {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [StandardBorelSpace B] [Nonempty B] (μ : Measure A) [IsFiniteMeasure μ]
    (Λ : Kernel A B) [IsMarkovKernel Λ] {φ : B → A} (hφ : Measurable φ)
    (hsupport : ∀ a, ∀ᵐ b ∂Λ a, φ b = a)
    (f : B → ℝ) (hf : StronglyMeasurable f) (hi : Integrable f (Λ ∘ₘ μ)) :
    (Λ ∘ₘ μ)[f | MeasurableSpace.comap φ inferInstance] =ᵐ[Λ ∘ₘ μ]
      fun b => ∫ c, f c ∂Λ (φ b) := by
  have heq := condExp_ae_eq_integral_condDistrib hφ
    (show AEMeasurable (id : B → B) (Λ ∘ₘ μ) from aemeasurable_id) hf
    (show Integrable (fun b => f (id b)) (Λ ∘ₘ μ) from hi)
  have hk := ae_of_ae_map hφ.aemeasurable (condDistrib_link μ Λ hφ hsupport)
  filter_upwards [heq, hk] with b hb hk
  simpa only [id_eq, hk] using hb

/-- The original natural filtration at t is precisely all observations at s≤t. -/
theorem natural_eq_observationSpace {Ω ι A : Type*} {mΩ : MeasurableSpace Ω}
    [Preorder ι] [TopologicalSpace A] [MetrizableSpace A]
    [mA : MeasurableSpace A] [BorelSpace A]
    (X : ι → Ω → A) (hX : ∀ i, StronglyMeasurable (X i)) (t : ι) :
    Filtration.natural X hX t = observationSpace (fun s : Iic t => X s.val) := by
  simp only [Filtration.natural, observationSpace, iSup_subtype']
  rfl

/-- Finite past-observation moments determine conditional expectation in the
actual original natural filtration; no right-continuity/completeness is added. -/
theorem condExp_natural_of_finite_intersections {Ω ι A : Type*} {mΩ : MeasurableSpace Ω}
    [Preorder ι] [TopologicalSpace A] [MetrizableSpace A]
    [mA : MeasurableSpace A] [BorelSpace A]
    (P : Measure Ω) [IsFiniteMeasure P]
    (X : ι → Ω → A) (hX : ∀ i, StronglyMeasurable (X i)) (t : ι)
    (f g : Ω → ℝ) (hf : Integrable f P) (hg : Integrable g P)
    (hgm : AEStronglyMeasurable[Filtration.natural X hX t] g P)
    (hcyl : ∀ (I : Finset (Iic t)) (s : Iic t → Set Ω),
      (∀ i ∈ I, MeasurableSet[mA.comap (X i.val)] (s i)) →
      (∫ ω in ⋂ i ∈ I, s i, g ω ∂P) = ∫ ω in ⋂ i ∈ I, s i, f ω ∂P) :
    P[f | Filtration.natural X hX t] =ᵐ[P] g := by
  rw [natural_eq_observationSpace] at hgm ⊢
  exact condExp_iSup_of_finite_intersections P (fun i : Iic t => mA.comap (X i.val))
    (fun i => (hX i.val).measurable.comap_le) f g hf hg hgm hcyl

end InterlacingDiffusions
