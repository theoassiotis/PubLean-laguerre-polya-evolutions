module

public import GLNSpde.Boundary.PositiveOrbitalContinuity
public import GLNSpde.Boundary.PositiveOrbitalRecovery

/-! Probability classification of coherent positive Haar-corner systems.
The signed checked classification is restricted using proved positive
support and the deterministic positive O–V recovery theorem. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators ENNReal
namespace GLNSpde
open Draft OrbitalBeta
open OrbitalBeta.Draft OrbitalBeta.Foundations

private theorem glSignedMixture_coherent (μ : ProbabilityMeasure Omega) :
    OrbitalBeta.Draft.Coherent (OrbitalBeta.dixonAnderson (.finite glOrbitalTheta)) (glOrbitalBoundary.mix μ) := by
  have h := (glOrbitalBoundary.mixture.2.1 μ).1
  obtain ⟨L, _, huniq⟩ := OrbitalBeta.existsUnique_dixonAnderson (.finite glOrbitalTheta)
  have he := (huniq _ glOrbitalBoundary.links_spec).trans
    (huniq _ (OrbitalBeta.dixonAnderson_spec (.finite glOrbitalTheta))).symm
  rwa [he] at h

private theorem glSignedPure_comp_measure (μ : ProbabilityMeasure Omega) :
    (pureKernel glOrbitalBoundary.pure glOrbitalBoundary.mixture.1) ∘ₘ (μ : Measure Omega) =
      (glOrbitalBoundary.mix μ : Measure OrbitalBeta.Draft.Array) := by
  ext S hS
  rw [Measure.bind_apply hS (Kernel.aemeasurable _), (glOrbitalBoundary.mixture.2.1 μ).2 S hS]
  rfl

/-- The signed row projection of the same actual mixture law. -/
theorem glSignedOrbitalBoundaryLink_comp_measure (k : ℕ) (μ : ProbabilityMeasure Omega) :
    glSignedOrbitalBoundaryLink k ∘ₘ (μ : Measure Omega) =
      (lawRowMarginals (glOrbitalBoundary.mix μ) k : Measure (Row (k+1))) := by
  rw [glSignedOrbitalBoundaryLink, ← Measure.map_comp _ _ (measurable_pi_apply k), glSignedPure_comp_measure]
  rfl

/-- The exact signed probability classification, specialized to the native
kernel family used by the positive restriction. -/
theorem glSignedOrbitalBoundary_existsUnique (ν : RowMarginals)
    (hν : BackwardMarginals (OrbitalBeta.dixonAnderson (.finite glOrbitalTheta)) ν) :
    ∃! μ : ProbabilityMeasure Omega, ∀ k,
      glSignedOrbitalBoundaryLink k ∘ₘ (μ : Measure Omega) = (ν k : Measure (Row (k+1))) := by
  let M := orbitalBetaExtension (.finite glOrbitalTheta) ν
  have hM := orbitalBetaExtension_coherent (.finite glOrbitalTheta) ν hν
  have hM' : OrbitalBeta.Draft.Coherent glOrbitalBoundary.links M := by
    obtain ⟨L, _, huniq⟩ := OrbitalBeta.existsUnique_dixonAnderson (.finite glOrbitalTheta)
    have he := (huniq _ glOrbitalBoundary.links_spec).trans
      (huniq _ (OrbitalBeta.dixonAnderson_spec (.finite glOrbitalTheta))).symm
    rwa [he]
  obtain ⟨μ, hμ⟩ := glOrbitalBoundary.mixture.2.2.2 M hM'
  have hmarg (k : ℕ) : Measure.map (fun a : OrbitalBeta.Draft.Array => a k) (M : Measure OrbitalBeta.Draft.Array) =
      (ν k : Measure (Row (k+1))) := orbitalBetaExtension_row (.finite glOrbitalTheta) ν hν k
  refine ⟨μ, ?_, ?_⟩
  · intro k
    rw [glSignedOrbitalBoundaryLink_comp_measure, hμ]
    exact hmarg k
  · intro ρ hρ
    apply glOrbitalBoundary.mixture.2.2.1
    apply coherent_law_ext (.finite glOrbitalTheta)
      (glOrbitalBoundary.mix ρ) (glOrbitalBoundary.mix μ) (glSignedMixture_coherent ρ) (glSignedMixture_coherent μ)
    intro k
    change (lawRowMarginals (glOrbitalBoundary.mix ρ) k : Measure (Row (k+1))) =
      (lawRowMarginals (glOrbitalBoundary.mix μ) k : Measure (Row (k+1)))
    rw [← glSignedOrbitalBoundaryLink_comp_measure, ← glSignedOrbitalBoundaryLink_comp_measure,
      hρ, glSignedOrbitalBoundaryLink_comp_measure, hμ]
    exact (hmarg k).symm

private theorem bind_map_preserving {A B C D : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] (μ : Measure A) (K : Kernel A B) (L : Kernel C D)
    {f : A → C} {g : B → D} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ x, L (f x) = (K x).map g) :
    (μ.map f).bind L = (μ.bind K).map g := by
  rw [Measure.bind_map hf.aemeasurable L.aemeasurable, Measure.map_bind K.aemeasurable hg.aemeasurable]
  exact Measure.bind_congr_right (ae_of_all _ h)

/-- The positive boundary projection, after forgetting positivity, is the
signed projection of the identical pushed-forward boundary probability. -/
theorem glPositiveOrbitalBoundaryLink_map_measure (μ : ProbabilityMeasure UpsilonPlus) (k : ℕ) :
    (glPositiveOrbitalBoundaryLink k ∘ₘ (μ : Measure UpsilonPlus)).map glOrbitalRow =
      glSignedOrbitalBoundaryLink k ∘ₘ ((μ : Measure UpsilonPlus).map positiveOrbitalParameter) :=
  (bind_map_preserving _ (glPositiveOrbitalBoundaryLink k) (glSignedOrbitalBoundaryLink k)
    continuous_positiveOrbitalParameter.measurable continuous_glOrbitalRow.measurable
    (fun v => (glPositiveOrbitalBoundaryLink_map_signed v k).symm)).symm

/-- Boundary probabilities are separated by their actual finite positive
Haar projections. -/
theorem glPositiveOrbitalBoundary_probability_ext {μ ν : ProbabilityMeasure UpsilonPlus}
    (h : ∀ k, glPositiveOrbitalBoundaryLink k ∘ₘ (μ : Measure UpsilonPlus) =
      glPositiveOrbitalBoundaryLink k ∘ₘ (ν : Measure UpsilonPlus)) : μ = ν := by
  let μs := μ.map positiveOrbitalParameter
  let νs := ν.map positiveOrbitalParameter
  have he : glOrbitalBoundary.mix μs = glOrbitalBoundary.mix νs := by
    apply coherent_law_ext (.finite glOrbitalTheta) _ _ (glSignedMixture_coherent μs) (glSignedMixture_coherent νs)
    intro k
    change (lawRowMarginals (glOrbitalBoundary.mix μs) k : Measure (Row (k+1))) =
      (lawRowMarginals (glOrbitalBoundary.mix νs) k : Measure (Row (k+1)))
    rw [← glSignedOrbitalBoundaryLink_comp_measure, ← glSignedOrbitalBoundaryLink_comp_measure]
    change glSignedOrbitalBoundaryLink k ∘ₘ (μ : Measure UpsilonPlus).map positiveOrbitalParameter =
      glSignedOrbitalBoundaryLink k ∘ₘ (ν : Measure UpsilonPlus).map positiveOrbitalParameter
    rw [← glPositiveOrbitalBoundaryLink_map_measure, ← glPositiveOrbitalBoundaryLink_map_measure, h k]
  have hp := glOrbitalBoundary.mixture.2.2.1 he
  apply ProbabilityMeasure.toMeasure_injective
  apply measurableEmbedding_positiveOrbitalParameter.map_injective
  exact congrArg (fun ρ : ProbabilityMeasure Omega => (ρ : Measure Omega)) hp

private theorem glOrbitalRow_map_injective (n : ℕ) :
    Function.Injective (fun μ : Measure (WPlus n) => μ.map glOrbitalRow) := by
  intro μ ν h
  have h' := congrArg (fun ρ : Measure (Row n) => ρ.map glOrbitalPositivePart) h
  have hId : glOrbitalPositivePart ∘ glOrbitalRow = (id : WPlus n → WPlus n) := by
    funext x
    apply Subtype.ext
    funext i
    exact max_eq_left (x.property.2 i)
  simpa only [Measure.map_map continuous_glOrbitalPositivePart.measurable continuous_glOrbitalRow.measurable,
    hId, Measure.map_id] using h'

/-- Every coherent probability system for the actual closed positive Haar
links has one and only one enhanced positive boundary probability. -/
theorem glPositiveOrbitalBoundary_existsUnique
    (ν : ∀ k, ProbabilityMeasure (WPlus (k+1)))
    (hν : ∀ k, glClosedOrbitalLink k ∘ₘ (ν (k+1) : Measure (WPlus (k+2))) =
      (ν k : Measure (WPlus (k+1)))) :
    ∃! μ : ProbabilityMeasure UpsilonPlus, ∀ k,
      glPositiveOrbitalBoundaryLink k ∘ₘ (μ : Measure UpsilonPlus) = (ν k : Measure (WPlus (k+1))) := by
  let ρ : RowMarginals := fun k => (ν k).map glOrbitalRow
  have hρ : BackwardMarginals (OrbitalBeta.dixonAnderson (.finite glOrbitalTheta)) ρ := by
    intro k
    change (ν k : Measure (WPlus (k+1))).map glOrbitalRow =
      OrbitalBeta.dixonAnderson (.finite glOrbitalTheta) k ∘ₘ (ν (k+1) : Measure (WPlus (k+2))).map glOrbitalRow
    rw [bind_map_preserving _ (glClosedOrbitalLink k) (OrbitalBeta.dixonAnderson (.finite glOrbitalTheta) k)
      continuous_glOrbitalRow.measurable continuous_glOrbitalRow.measurable
      (fun x => (glClosedOrbitalLink_map_signed k x).symm), hν k]
  let M := orbitalBetaExtension (.finite glOrbitalTheta) ρ
  have hM := orbitalBetaExtension_coherent (.finite glOrbitalTheta) ρ hρ
  obtain ⟨σ, hσ, _⟩ := glSignedOrbitalBoundary_existsUnique ρ hρ
  have hmixed : glOrbitalBoundary.mix σ = M := by
    apply coherent_law_ext (.finite glOrbitalTheta) _ _ (glSignedMixture_coherent σ) hM
    intro k
    change (lawRowMarginals (glOrbitalBoundary.mix σ) k : Measure (Row (k+1))) =
      (lawRowMarginals M k : Measure (Row (k+1)))
    rw [← glSignedOrbitalBoundaryLink_comp_measure, hσ k]
    exact (orbitalBetaExtension_row (.finite glOrbitalTheta) ρ hρ k).symm
  have hpos : ∀ᵐ a ∂(M : Measure OrbitalBeta.Draft.Array), ∀ n i, 0 ≤ (a n).val i := by
    apply ae_all_iff.mpr
    intro n
    have hn : ∀ᵐ r ∂(ρ n : Measure (Row (n+1))), ∀ i, 0 ≤ r.val i := by
      change ∀ᵐ r ∂(ν n : Measure (WPlus (n+1))).map glOrbitalRow, ∀ i, 0 ≤ r.val i
      exact (ae_map_iff continuous_glOrbitalRow.measurable.aemeasurable
        (isClosed_nonnegativeOrbitalRow (n+1)).measurableSet).mpr (ae_of_all _ fun x => x.property.2)
    rw [← orbitalBetaExtension_row (.finite glOrbitalTheta) ρ hρ n] at hn
    exact ae_of_ae_map (measurable_pi_apply n).aemeasurable hn
  obtain ⟨lim, hlim, _, hrec⟩ := glOrbitalBoundary.recovery
  have hsupport : ∀ᵐ ω ∂(σ : Measure Omega), ω ∈ range positiveOrbitalParameter := by
    rw [← (hrec σ).2]
    apply (ae_map_iff hlim.aemeasurable measurableEmbedding_positiveOrbitalParameter.measurableSet_range).mpr
    rw [← hmixed] at hpos
    filter_upwards [(hrec σ).1, hpos] with a ha hp
    exact positiveOrbitalParameter_of_nonnegative_ovLimit a hp (lim a) ha
  let μ : ProbabilityMeasure UpsilonPlus :=
    ⟨(σ : Measure Omega).comap positiveOrbitalParameter,
      measurableEmbedding_positiveOrbitalParameter.isProbabilityMeasure_comap hsupport⟩
  have hμ : (μ : Measure UpsilonPlus).map positiveOrbitalParameter = (σ : Measure Omega) := by
    rw [show (μ : Measure UpsilonPlus) = (σ : Measure Omega).comap positiveOrbitalParameter from rfl,
      measurableEmbedding_positiveOrbitalParameter.map_comap]
    exact Measure.restrict_eq_self_of_ae_mem hsupport
  have hproj (k : ℕ) : glPositiveOrbitalBoundaryLink k ∘ₘ (μ : Measure UpsilonPlus) =
      (ν k : Measure (WPlus (k+1))) := by
    apply glOrbitalRow_map_injective (k+1)
    change (glPositiveOrbitalBoundaryLink k ∘ₘ (μ : Measure UpsilonPlus)).map glOrbitalRow =
      (ν k : Measure (WPlus (k+1))).map glOrbitalRow
    rw [glPositiveOrbitalBoundaryLink_map_measure, hμ, hσ k]
    rfl
  exact ⟨μ, hproj, fun η hη => glPositiveOrbitalBoundary_probability_ext (fun k => (hη k).trans (hproj k).symm)⟩

end GLNSpde
