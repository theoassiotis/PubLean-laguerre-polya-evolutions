module

public import GLNSpde.Boundary.PositiveOrbitalClassification
public import GLNSpde.Finite.ClosedGLIntertwining
public import Mathlib.MeasureTheory.Measure.DiracProba

/-! Lift the compatible finite GL evolutions through the positive
orbital probability boundary, as in arXiv:2408.00717v2, §2. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace GLNSpde
open Draft

abbrev PositiveLevelLaws := (k : ℕ) → ProbabilityMeasure (WPlus (k + 1))

/-- The precise positive probability-boundary input used in this lift. -/
def GlPositiveOrbitalClassification : Prop :=
  ∀ ρ : PositiveLevelLaws,
    (∀ k, glClosedOrbitalLink k ∘ₘ (ρ (k + 1) : Measure _) = (ρ k : Measure _)) →
    ∃! μ : ProbabilityMeasure UpsilonPlus,
      ∀ k, glPositiveOrbitalBoundaryLink k ∘ₘ (μ : Measure _) = (ρ k : Measure _)

theorem glPositiveOrbitalClassification_proved : GlPositiveOrbitalClassification :=
  glPositiveOrbitalBoundary_existsUnique

/-- The positive orbital projections of a boundary probability form a
coherent system with the closed Haar links. -/
def glPositiveProjections (μ : ProbabilityMeasure UpsilonPlus) : PositiveLevelLaws :=
  fun k => ⟨glPositiveOrbitalBoundaryLink k ∘ₘ (μ : Measure _), inferInstance⟩

theorem glPositiveProjections_coherent (μ : ProbabilityMeasure UpsilonPlus) (k : ℕ) :
    glClosedOrbitalLink k ∘ₘ (glPositiveProjections μ (k + 1) : Measure _) =
      (glPositiveProjections μ k : Measure _) := by
  change glClosedOrbitalLink k ∘ₘ (glPositiveOrbitalBoundaryLink (k + 1) ∘ₘ (μ : Measure _)) =
    glPositiveOrbitalBoundaryLink k ∘ₘ (μ : Measure _)
  rw [Measure.comp_assoc, glPositiveOrbitalBoundaryLink_coherent]

theorem glPositiveProbability_ext (h : GlPositiveOrbitalClassification)
    {μ ν : ProbabilityMeasure UpsilonPlus}
    (he : ∀ k, glPositiveOrbitalBoundaryLink k ∘ₘ (μ : Measure _) =
      glPositiveOrbitalBoundaryLink k ∘ₘ (ν : Measure _)) : μ = ν := by
  obtain ⟨ρ, _, hρ⟩ := h (glPositiveProjections μ) (glPositiveProjections_coherent μ)
  exact (hρ μ (fun _ => rfl)).trans (hρ ν (fun k => (he k).symm)).symm

/-- Evolve each rank by the actual closed finite GL law. -/
def glEvolvedProjections (θ : ℝ) (t : Time) (ρ : PositiveLevelLaws) : PositiveLevelLaws :=
  fun k => ⟨closedGLTransitionKernel θ t ∘ₘ (ρ k : Measure _), inferInstance⟩

theorem glEvolvedProjections_coherent (θ : ℝ) (t : Time) (ρ : PositiveLevelLaws)
    (hρ : ∀ k, glClosedOrbitalLink k ∘ₘ (ρ (k + 1) : Measure _) = (ρ k : Measure _)) (k : ℕ) :
    glClosedOrbitalLink k ∘ₘ (glEvolvedProjections θ t ρ (k + 1) : Measure _) =
      (glEvolvedProjections θ t ρ k : Measure _) := by
  change glClosedOrbitalLink k ∘ₘ (closedGLTransitionKernel θ t ∘ₘ (ρ (k + 1) : Measure _)) =
    closedGLTransitionKernel θ t ∘ₘ (ρ k : Measure _)
  rw [Measure.comp_assoc, closedGLTransitionKernel_intertwining, ← Measure.comp_assoc, hρ]

/-- Probability evolution on the positive boundary from its coherent
finite laws. Classification is the only premise of construction. -/
def glPositiveEvolution (h : GlPositiveOrbitalClassification) (θ : ℝ) (t : Time)
    (μ : ProbabilityMeasure UpsilonPlus) : ProbabilityMeasure UpsilonPlus :=
  (h (glEvolvedProjections θ t (glPositiveProjections μ))
    (glEvolvedProjections_coherent θ t _ (glPositiveProjections_coherent μ))).exists.choose

theorem glPositiveEvolution_projects (h : GlPositiveOrbitalClassification) (θ : ℝ) (t : Time)
    (μ : ProbabilityMeasure UpsilonPlus) (k : ℕ) :
    glPositiveOrbitalBoundaryLink k ∘ₘ (glPositiveEvolution h θ t μ : Measure _) =
      closedGLTransitionKernel θ t ∘ₘ (glPositiveOrbitalBoundaryLink k ∘ₘ (μ : Measure _)) :=
  (h (glEvolvedProjections θ t (glPositiveProjections μ))
    (glEvolvedProjections_coherent θ t _ (glPositiveProjections_coherent μ))).exists.choose_spec k

@[simp] theorem glPositiveEvolution_zero (h : GlPositiveOrbitalClassification) (θ : ℝ)
    (μ : ProbabilityMeasure UpsilonPlus) : glPositiveEvolution h θ 0 μ = μ := by
  apply glPositiveProbability_ext h
  intro k
  rw [glPositiveEvolution_projects, closedGLTransitionKernel_zero, Measure.id_comp]

theorem glPositiveEvolution_add (h : GlPositiveOrbitalClassification) (θ : ℝ) (s t : Time)
    (μ : ProbabilityMeasure UpsilonPlus) :
    glPositiveEvolution h θ (s + t) μ = glPositiveEvolution h θ t (glPositiveEvolution h θ s μ) := by
  apply glPositiveProbability_ext h
  intro k
  rw [glPositiveEvolution_projects, glPositiveEvolution_projects, glPositiveEvolution_projects]
  simp only [Measure.comp_assoc, ← Kernel.comp_assoc, closedGLTransitionKernel_comp]

/-- Pointwise transition probability obtained by evolving a Dirac mass. -/
def glPositiveTransitionProbability (h : GlPositiveOrbitalClassification) (θ : ℝ) (t : Time)
    (v : UpsilonPlus) : ProbabilityMeasure UpsilonPlus :=
  glPositiveEvolution h θ t (diracProba v)

theorem glPositiveTransitionProbability_projects (h : GlPositiveOrbitalClassification) (θ : ℝ)
    (t : Time) (v : UpsilonPlus) (k : ℕ) :
    glPositiveOrbitalBoundaryLink k ∘ₘ (glPositiveTransitionProbability h θ t v : Measure _) =
      (closedGLTransitionKernel θ t ∘ₖ glPositiveOrbitalBoundaryLink k) v := by
  unfold glPositiveTransitionProbability
  rw [glPositiveEvolution_projects]
  exact congrArg (fun μ : Measure (WPlus (k + 1)) => μ.bind (closedGLTransitionKernel θ t))
    (Measure.dirac_bind (glPositiveOrbitalBoundaryLink k).measurable v)

/-- Package the pointwise probabilities as a Markov kernel once their
measurability has been proved. -/
def glPositiveTransitionKernel (h : GlPositiveOrbitalClassification) (θ : ℝ) (t : Time)
    (hm : Measurable (fun v => (glPositiveTransitionProbability h θ t v : Measure UpsilonPlus))) :
    Kernel UpsilonPlus UpsilonPlus :=
  ⟨fun v => glPositiveTransitionProbability h θ t v, hm⟩

instance glPositiveTransitionKernel_markov (h : GlPositiveOrbitalClassification) (θ : ℝ)
    (t : Time) (hm : Measurable (fun v => (glPositiveTransitionProbability h θ t v : Measure UpsilonPlus))) :
    IsMarkovKernel (glPositiveTransitionKernel h θ t hm) where
  isProbabilityMeasure v := (glPositiveTransitionProbability h θ t v).property

theorem glPositiveTransitionKernel_intertwines (h : GlPositiveOrbitalClassification) (θ : ℝ)
    (t : Time) (hm : Measurable (fun v => (glPositiveTransitionProbability h θ t v : Measure UpsilonPlus)))
    (k : ℕ) : glPositiveOrbitalBoundaryLink k ∘ₖ glPositiveTransitionKernel h θ t hm =
      closedGLTransitionKernel θ t ∘ₖ glPositiveOrbitalBoundaryLink k := by
  ext1 v
  exact glPositiveTransitionProbability_projects h θ t v k

end GLNSpde
