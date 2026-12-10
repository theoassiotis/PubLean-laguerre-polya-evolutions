module

public import InterlacingDiffusions.Kernel.Projection
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Tactic

/-! Actual disintegration of a fibre-supported link, a conditional-law
prerequisite for the Markov-functions argument in Theorem 2.19. These statements
do not construct a process or assert a filtration Markov property. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace InterlacingDiffusions

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

theorem link_graph_map (Λ : Kernel A B) [IsSFiniteKernel Λ]
    {φ : B → A} (hφ : Measurable φ)
    (hsupport : ∀ a, ∀ᵐ b ∂Λ a, φ b = a) :
    Λ.map (fun b => (φ b, b)) = Kernel.id ×ₖ Λ := by
  apply Kernel.ext_fun
  intro a f hf
  have hg : Measurable (fun b : B => (φ b, b)) := hφ.prodMk measurable_id
  rw [Kernel.lintegral_map _ hg _ hf,
    Kernel.lintegral_id_prod hf]
  apply lintegral_congr_ae
  filter_upwards [hsupport a] with b hb
  rw [hb]

/-- The joint law of a state and its observed coordinate is the actual
measure-kernel product, not a separately postulated conditional distribution. -/
theorem link_joint_law (μ : Measure A) [SFinite μ]
    (Λ : Kernel A B) [IsSFiniteKernel Λ]
    {φ : B → A} (hφ : Measurable φ)
    (hsupport : ∀ a, ∀ᵐ b ∂Λ a, φ b = a) :
    (Λ ∘ₘ μ).map (fun b => (φ b, b)) = μ ⊗ₘ Λ := by
  have hg : Measurable (fun b : B => (φ b, b)) := hφ.prodMk measurable_id
  rw [Measure.map_comp _ _ hg,
    link_graph_map Λ hφ hsupport, Measure.compProd_eq_comp_prod]

theorem link_observed_law (μ : Measure A) [SFinite μ]
    (Λ : Kernel A B) [IsMarkovKernel Λ]
    {φ : B → A} (hφ : Measurable φ)
    (hsupport : ∀ a, ∀ᵐ b ∂Λ a, φ b = a) :
    (Λ ∘ₘ μ).map φ = μ := by
  rw [Measure.map_comp _ _ hφ]
  have hproj := comp_projection_eq_id_of_ae Λ hφ hsupport
  rw [← Kernel.deterministic_comp_eq_map hφ, hproj, Measure.id_comp]

/-- A genuine regular conditional law of the linked state given its observed
coordinate equals the supplied link, almost everywhere for the observed law. -/
theorem condDistrib_link [StandardBorelSpace B] [Nonempty B]
    (μ : Measure A) [IsFiniteMeasure μ]
    (Λ : Kernel A B) [IsMarkovKernel Λ]
    {φ : B → A} (hφ : Measurable φ)
    (hsupport : ∀ a, ∀ᵐ b ∂Λ a, φ b = a) :
    condDistrib id φ (Λ ∘ₘ μ) =ᵐ[(Λ ∘ₘ μ).map φ] Λ := by
  apply condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hφ measurable_id
  rw [link_observed_law μ Λ hφ hsupport]
  exact link_joint_law μ Λ hφ hsupport

/-- Original intertwining transports the actual conditional link law through
one transition. The transition identity remains an explicit hypothesis. -/
theorem condDistrib_intertwined_link [StandardBorelSpace B] [Nonempty B]
    (μ : Measure A) [IsFiniteMeasure μ]
    (P : Kernel A A) (Q : Kernel B B) (Λ : Kernel A B)
    [IsMarkovKernel P] [IsMarkovKernel Q] [IsMarkovKernel Λ]
    {φ : B → A} (hφ : Measurable φ)
    (hsupport : ∀ a, ∀ᵐ b ∂Λ a, φ b = a)
    (hintertwine : Λ ∘ₖ P = Q ∘ₖ Λ) :
    condDistrib id φ (Q ∘ₘ (Λ ∘ₘ μ)) =ᵐ[(Q ∘ₘ (Λ ∘ₘ μ)).map φ] Λ := by
  have heq : Q ∘ₘ (Λ ∘ₘ μ) = Λ ∘ₘ (P ∘ₘ μ) := by
    rw [Measure.comp_assoc, ← hintertwine, ← Measure.comp_assoc]
  apply condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hφ measurable_id
  rw [heq, link_observed_law (P ∘ₘ μ) Λ hφ hsupport]
  exact link_joint_law (P ∘ₘ μ) Λ hφ hsupport

theorem isFiniteKernel_observedKernel (κ : Kernel A B) [IsFiniteKernel κ]
    (w : B → ℝ≥0) (hw : ∀ b, w b ≤ 1) : IsFiniteKernel (observedKernel κ w) :=
  Kernel.isFiniteKernel_withDensity_of_bounded κ (B := 1) (by simp)
    (fun _ b => by exact_mod_cast hw b)

theorem isFiniteKernel_observedChain {ι : Type*} (P : ι → Kernel A A)
    [∀ i, IsFiniteKernel (P i)] (w : ι → A → ℝ≥0)
    (hw : ∀ i a, w i a ≤ 1) (is : List ι) : IsFiniteKernel (observedChain P w is) := by
  induction is with
  | nil => dsimp [observedChain]; infer_instance
  | cons i is ih =>
    let := ih
    let := isFiniteKernel_observedKernel (P i) (w i) (hw i)
    dsimp only [observedChain]
    infer_instance

/-- The actual conditional link law persists after any finite chronological
list of bounded measurable observation weights. This is a finite-law statement;
no unconstructed path filtration is used. -/
theorem condDistrib_observedChain_link {ι : Type*} [StandardBorelSpace B] [Nonempty B]
    (μ : Measure A) [IsFiniteMeasure μ]
    (P : ι → Kernel A A) (Q : ι → Kernel B B) (Λ : Kernel A B)
    [∀ i, IsMarkovKernel (P i)] [∀ i, IsMarkovKernel (Q i)] [IsMarkovKernel Λ]
    {φ : B → A} (hφ : Measurable φ)
    (hsupport : ∀ a, ∀ᵐ b ∂Λ a, φ b = a)
    (hintertwine : ∀ i, Λ ∘ₖ P i = Q i ∘ₖ Λ)
    (w : ι → A → ℝ≥0) (hw : ∀ i, Measurable (w i))
    (hbound : ∀ i a, w i a ≤ 1) (is : List ι) :
    letI := isFiniteKernel_observedChain Q (fun i => w i ∘ φ)
      (fun i b => hbound i (φ b)) is
    condDistrib id φ (observedChain Q (fun i => w i ∘ φ) is ∘ₘ (Λ ∘ₘ μ))
      =ᵐ[(observedChain Q (fun i => w i ∘ φ) is ∘ₘ (Λ ∘ₘ μ)).map φ] Λ := by
  let := isFiniteKernel_observedChain P w hbound is
  let := isFiniteKernel_observedChain Q (fun i => w i ∘ φ)
    (fun i b => hbound i (φ b)) is
  have heq : observedChain Q (fun i => w i ∘ φ) is ∘ₘ (Λ ∘ₘ μ) =
      Λ ∘ₘ (observedChain P w is ∘ₘ μ) := by
    rw [Measure.comp_assoc,
      ← observedChain_intertwining P Q Λ hφ hsupport hintertwine hw is,
      ← Measure.comp_assoc]
  apply condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hφ measurable_id
  rw [heq, link_observed_law (observedChain P w is ∘ₘ μ) Λ hφ hsupport]
  exact link_joint_law (observedChain P w is ∘ₘ μ) Λ hφ hsupport

end InterlacingDiffusions
