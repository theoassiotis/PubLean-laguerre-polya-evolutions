module

public import Mathlib.Probability.Kernel.Composition.CompMap
public import Mathlib.Probability.Kernel.WithDensity

/-! Kernel algebra for a measurable observation map. These are algebraic and
finite-dimensional identities; no process or filtration is constructed here. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace InterlacingDiffusions

variable {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]

/-- A right-inverse identity for a link implies its actual fibre support. -/
theorem ae_projection_eq_of_comp_eq_id [MeasurableSingletonClass A]
    (Λ : Kernel A B) [IsMarkovKernel Λ] {φ : B → A} (hφ : Measurable φ)
    (hproj : Kernel.deterministic φ hφ ∘ₖ Λ = Kernel.id) (a : A) :
    ∀ᵐ b ∂Λ a, φ b = a := by
  have hmap : (Λ a).map φ = Measure.dirac a := by
    have h := congrArg (fun κ : Kernel A A => κ a) hproj
    rw [Kernel.deterministic_comp_eq_map hφ, Kernel.map_apply _ hφ, Kernel.id_apply] at h
    exact h
  have h : ∀ᵐ a' ∂(Λ a).map φ, a' = a := by
    rw [hmap]
    exact ae_eq_dirac id
  exact (ae_map_iff hφ.aemeasurable (measurableSet_singleton a)).mp h

theorem comp_projection_eq_id_of_ae (Λ : Kernel A B) [IsMarkovKernel Λ]
    {φ : B → A} (hφ : Measurable φ)
    (hsupport : ∀ a, ∀ᵐ b ∂Λ a, φ b = a) :
    Kernel.deterministic φ hφ ∘ₖ Λ = Kernel.id := by
  apply Kernel.ext_fun
  intro a f hf
  rw [Kernel.lintegral_comp _ _ _ hf]
  simp_rw [Kernel.lintegral_deterministic' hφ hf]
  calc
    _ = ∫⁻ _b, f a ∂Λ a := by
      apply lintegral_congr_ae
      filter_upwards [hsupport a] with b hb
      rw [hb]
    _ = _ := by simp [Kernel.id_apply, lintegral_dirac' a hf]

theorem comp_projection_eq_id_iff_ae [MeasurableSingletonClass A]
    (Λ : Kernel A B) [IsMarkovKernel Λ] {φ : B → A} (hφ : Measurable φ) :
    Kernel.deterministic φ hφ ∘ₖ Λ = Kernel.id ↔
      ∀ a, ∀ᵐ b ∂Λ a, φ b = a :=
  ⟨fun hproj => ae_projection_eq_of_comp_eq_id Λ hφ hproj,
    comp_projection_eq_id_of_ae Λ hφ⟩

/-- Fibre support allows a function of the observed coordinate to leave the integral. -/
theorem lintegral_projection_mul (Λ : Kernel A B) (φ : B → A)
    (hsupport : ∀ a, ∀ᵐ b ∂Λ a, φ b = a)
    (w : A → ℝ≥0∞) {f : B → ℝ≥0∞} (hf : Measurable f) (a : A) :
    (∫⁻ b, w (φ b) * f b ∂Λ a) = w a * ∫⁻ b, f b ∂Λ a := by
  calc
    _ = ∫⁻ b, w a * f b ∂Λ a := by
      apply lintegral_congr_ae
      filter_upwards [hsupport a] with b hb
      rw [hb]
    _ = _ := lintegral_const_mul _ hf

/-- Multiply a kernel by a finite nonnegative terminal observation. -/
def observedKernel (κ : Kernel A B) [IsSFiniteKernel κ] (w : B → ℝ≥0) : Kernel A B :=
  κ.withDensity (fun _ b => (w b : ℝ≥0∞))

instance isSFiniteKernel_observedKernel (κ : Kernel A B) [IsSFiniteKernel κ]
    (w : B → ℝ≥0) : IsSFiniteKernel (observedKernel κ w) := by
  unfold observedKernel
  infer_instance

theorem lintegral_observedKernel (κ : Kernel A B) [IsSFiniteKernel κ]
    {w : B → ℝ≥0} (hw : Measurable w) (a : A)
    {f : B → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ b, f b ∂observedKernel κ w a) = ∫⁻ b, (w b : ℝ≥0∞) * f b ∂κ a :=
  Kernel.lintegral_withDensity κ (by fun_prop) a hf

/-- Intertwining extends to terminal observations by means of the actual fibre support. -/
theorem observedKernel_intertwining
    (P : Kernel A A) (Q : Kernel B B) (Λ : Kernel A B)
    [IsSFiniteKernel P] [IsSFiniteKernel Q] [IsSFiniteKernel Λ]
    {φ : B → A} (hφ : Measurable φ)
    (hsupport : ∀ a, ∀ᵐ b ∂Λ a, φ b = a)
    (hintertwine : Λ ∘ₖ P = Q ∘ₖ Λ)
    {w : A → ℝ≥0} (hw : Measurable w) :
    Λ ∘ₖ observedKernel P w = observedKernel Q (w ∘ φ) ∘ₖ Λ := by
  apply Kernel.ext_fun
  intro a f hf
  have hwf : Measurable (fun b => (w (φ b) : ℝ≥0∞) * f b) := by fun_prop
  calc
    (∫⁻ b, f b ∂(Λ ∘ₖ observedKernel P w) a) =
        ∫⁻ a', (w a' : ℝ≥0∞) * (∫⁻ b, f b ∂Λ a') ∂P a := by
      rw [Kernel.lintegral_comp _ _ _ hf,
        lintegral_observedKernel _ hw _ hf.lintegral_kernel]
    _ = ∫⁻ a', ∫⁻ b, (w (φ b) : ℝ≥0∞) * f b ∂Λ a' ∂P a := by
      congr with a'
      exact (lintegral_projection_mul Λ φ hsupport (fun a => (w a : ℝ≥0∞)) hf a').symm
    _ = ∫⁻ b, (w (φ b) : ℝ≥0∞) * f b ∂(Λ ∘ₖ P) a :=
      (Kernel.lintegral_comp _ _ _ hwf).symm
    _ = ∫⁻ b, (w (φ b) : ℝ≥0∞) * f b ∂(Q ∘ₖ Λ) a := by rw [hintertwine]
    _ = ∫⁻ b, f b ∂(observedKernel Q (w ∘ φ) ∘ₖ Λ) a := by
      rw [Kernel.lintegral_comp _ _ _ hwf, Kernel.lintegral_comp _ _ _ hf]
      congr with b
      exact (lintegral_observedKernel Q (hw.comp hφ) b hf).symm

theorem observedKernel_intertwining_of_projection [MeasurableSingletonClass A]
    (P : Kernel A A) (Q : Kernel B B) (Λ : Kernel A B)
    [IsSFiniteKernel P] [IsSFiniteKernel Q] [IsMarkovKernel Λ]
    {φ : B → A} (hφ : Measurable φ)
    (hproj : Kernel.deterministic φ hφ ∘ₖ Λ = Kernel.id)
    (hintertwine : Λ ∘ₖ P = Q ∘ₖ Λ)
    {w : A → ℝ≥0} (hw : Measurable w) :
    Λ ∘ₖ observedKernel P w = observedKernel Q (w ∘ φ) ∘ₖ Λ :=
  observedKernel_intertwining P Q Λ hφ
    (ae_projection_eq_of_comp_eq_id Λ hφ hproj) hintertwine hw

variable {ι : Type*}

/-- Successive transitions, each followed by its terminal observation weight.
The list is in chronological order. -/
def observedChain (P : ι → Kernel A A) [∀ i, IsSFiniteKernel (P i)]
    (w : ι → A → ℝ≥0) : List ι → Kernel A A
  | [] => Kernel.id
  | i :: is => observedChain P w is ∘ₖ observedKernel (P i) (w i)

instance isSFiniteKernel_observedChain (P : ι → Kernel A A)
    [∀ i, IsSFiniteKernel (P i)] (w : ι → A → ℝ≥0) (is : List ι) :
    IsSFiniteKernel (observedChain P w is) := by
  induction is with
  | nil => dsimp [observedChain]; infer_instance
  | cons i is ih =>
    let := ih
    dsimp only [observedChain]
    infer_instance

/-- Transport any finite chronological list of transitions and observations. -/
theorem observedChain_intertwining
    (P : ι → Kernel A A) (Q : ι → Kernel B B) (Λ : Kernel A B)
    [∀ i, IsSFiniteKernel (P i)] [∀ i, IsSFiniteKernel (Q i)] [IsSFiniteKernel Λ]
    {φ : B → A} (hφ : Measurable φ)
    (hsupport : ∀ a, ∀ᵐ b ∂Λ a, φ b = a)
    (hintertwine : ∀ i, Λ ∘ₖ P i = Q i ∘ₖ Λ)
    {w : ι → A → ℝ≥0} (hw : ∀ i, Measurable (w i)) (is : List ι) :
    Λ ∘ₖ observedChain P w is = observedChain Q (fun i => w i ∘ φ) is ∘ₖ Λ := by
  induction is with
  | nil => simp [observedChain]
  | cons i is ih =>
    dsimp only [observedChain]
    rw [← Kernel.comp_assoc, ih, Kernel.comp_assoc,
      observedKernel_intertwining (P i) (Q i) Λ hφ hsupport (hintertwine i) (hw i),
      ← Kernel.comp_assoc]

/-- The finite observation chain has the stated projected terminal kernel.
This equality is conditional on the original projection and intertwining equations. -/
theorem observedChain_terminal_projection [MeasurableSingletonClass A]
    (P : ι → Kernel A A) (Q : ι → Kernel B B) (Λ : Kernel A B)
    [∀ i, IsSFiniteKernel (P i)] [∀ i, IsSFiniteKernel (Q i)] [IsMarkovKernel Λ]
    {φ : B → A} (hφ : Measurable φ)
    (hproj : Kernel.deterministic φ hφ ∘ₖ Λ = Kernel.id)
    (hintertwine : ∀ i, Λ ∘ₖ P i = Q i ∘ₖ Λ)
    {w : ι → A → ℝ≥0} (hw : ∀ i, Measurable (w i)) (is : List ι) :
    Kernel.deterministic φ hφ ∘ₖ
      (observedChain Q (fun i => w i ∘ φ) is ∘ₖ Λ) = observedChain P w is := by
  rw [← observedChain_intertwining P Q Λ hφ
    (ae_projection_eq_of_comp_eq_id Λ hφ hproj) hintertwine hw is,
    ← Kernel.comp_assoc, hproj, Kernel.id_comp]

/-- Terminal test integrals agree after transporting the finite observation chain. -/
theorem lintegral_observedChain_projection [MeasurableSingletonClass A]
    (P : ι → Kernel A A) (Q : ι → Kernel B B) (Λ : Kernel A B)
    [∀ i, IsSFiniteKernel (P i)] [∀ i, IsSFiniteKernel (Q i)] [IsMarkovKernel Λ]
    {φ : B → A} (hφ : Measurable φ)
    (hproj : Kernel.deterministic φ hφ ∘ₖ Λ = Kernel.id)
    (hintertwine : ∀ i, Λ ∘ₖ P i = Q i ∘ₖ Λ)
    {w : ι → A → ℝ≥0} (hw : ∀ i, Measurable (w i)) (is : List ι)
    (a : A) {f : A → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ b, f (φ b) ∂(observedChain Q (fun i => w i ∘ φ) is ∘ₖ Λ) a) =
      ∫⁻ a', f a' ∂observedChain P w is a := by
  rw [← observedChain_terminal_projection P Q Λ hφ hproj hintertwine hw is,
    Kernel.lintegral_comp _ _ _ hf]
  simp only [Kernel.lintegral_deterministic' hφ hf]

end InterlacingDiffusions
