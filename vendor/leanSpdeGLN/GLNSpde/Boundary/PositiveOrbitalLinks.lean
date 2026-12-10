module

public import GLNSpde.Boundary.PositiveOrbitalFinite
public import OrbitalBeta.Boundary.MainResults
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! The actual positive boundary links, obtained by restricting the checked
signed pure orbital family. Nonnegativity is proved from positive finite
approximants and closed support, rather than assumed in the restriction. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators ENNReal
namespace GLNSpde
open Draft
open OrbitalBeta.Draft OrbitalBeta.Foundations

/-- The existing signed beta-two classification package. -/
def glOrbitalBoundary : BoundaryInterface glOrbitalTheta := OrbitalBeta.boundaryInterface glOrbitalTheta

private theorem glOrbitalBoundary_links : glOrbitalBoundary.links = OrbitalBeta.dixonAnderson (.finite glOrbitalTheta) := by
  obtain ⟨L, _, huniq⟩ := OrbitalBeta.existsUnique_dixonAnderson (.finite glOrbitalTheta)
  exact (huniq _ glOrbitalBoundary.links_spec).trans
    (huniq _ (OrbitalBeta.dixonAnderson_spec (.finite glOrbitalTheta))).symm

theorem glOrbitalPure_coherent (ω : Omega) :
    OrbitalBeta.Draft.Coherent (OrbitalBeta.dixonAnderson (.finite glOrbitalTheta)) (glOrbitalBoundary.pure ω) := by
  rw [← glOrbitalBoundary_links]
  exact (glOrbitalBoundary.classification.1 ω).1

/-- Actual signed boundary-to-finite links, retaining the checked pure array law. -/
def glSignedOrbitalBoundaryLink (k : ℕ) : Kernel Omega (Row (k+1)) :=
  (OrbitalBeta.pureKernel glOrbitalBoundary.pure glOrbitalBoundary.mixture.1).map (fun a : OrbitalBeta.Draft.Array => a k)

instance glSignedOrbitalBoundaryLink_markov (k : ℕ) : IsMarkovKernel (glSignedOrbitalBoundaryLink k) := by
  have := OrbitalBeta.pureKernel_isMarkov glOrbitalBoundary.pure glOrbitalBoundary.mixture.1
  exact Kernel.IsMarkovKernel.map _ (measurable_pi_apply k)

theorem glSignedOrbitalBoundaryLink_apply (k : ℕ) (ω : Omega) :
    glSignedOrbitalBoundaryLink k ω =
      (lawRowMarginals (glOrbitalBoundary.pure ω) k : Measure (Row (k+1))) := by
  rw [glSignedOrbitalBoundaryLink, Kernel.map_apply _ (measurable_pi_apply k)]
  rfl

theorem glSignedOrbitalBoundaryLink_coherent (k : ℕ) :
    OrbitalBeta.dixonAnderson (.finite glOrbitalTheta) k ∘ₖ glSignedOrbitalBoundaryLink (k+1) =
      glSignedOrbitalBoundaryLink k := by
  ext ω S hS
  change ((OrbitalBeta.dixonAnderson (.finite glOrbitalTheta) k) ∘ₘ (glSignedOrbitalBoundaryLink (k+1) ω)) S = _
  rw [glSignedOrbitalBoundaryLink_apply, glSignedOrbitalBoundaryLink_apply,
    ← coherent_backwardMarginals _ _ (glOrbitalPure_coherent ω) k]

/-- Exact pure orbital row limits for the paper's enhanced positive initial data. -/
theorem glPositiveOrbitalRowLaw_tendsto (a : (n : ℕ) → WPlus (n+1)) (v : UpsilonPlus)
    (ha : Tendsto (fun n => positiveEmbedding (a n).val) atTop (𝓝 v.val)) (k : ℕ) :
    Tendsto (fun m => orbitalRowLaw (.finite glOrbitalTheta) k m (fun n => glOrbitalRow (a n))) atTop
      (𝓝 (lawRowMarginals (glOrbitalBoundary.pure (positiveOrbitalParameter v)) k)) := by
  have h := OrbitalBeta.orbitalPrefixLaw_tendsto_of_iidDiagonalInputs glOrbitalTheta
    (OrbitalBeta.orbitalJointDiagonalLimit glOrbitalTheta) (OrbitalBeta.coherentIIDDiagonalUnique glOrbitalTheta)
    (fun n => glOrbitalRow (a n)) (positiveOrbitalParameter v) (positiveEnhanced_ovLimit a v ha) k
  have ht := (ProbabilityMeasure.continuous_map (continuous_snd : Continuous (Prod.snd : OrbitalPrefix (k+1) → Row (k+1)))).tendsto
    (OrbitalBeta.arrayPrefixLaw (glOrbitalBoundary.pure (positiveOrbitalParameter v)) k)
  have he : (OrbitalBeta.arrayPrefixLaw (glOrbitalBoundary.pure (positiveOrbitalParameter v)) k).map Prod.snd =
      lawRowMarginals (glOrbitalBoundary.pure (positiveOrbitalParameter v)) k := by
    apply ProbabilityMeasure.toMeasure_injective
    change (Measure.map (arrayPrefix k) _).map Prod.snd = _
    rw [Measure.map_map measurable_snd (measurable_arrayPrefix k)]
    have htop : Prod.snd ∘ arrayPrefix k = (fun a : OrbitalBeta.Draft.Array => a k) := by
      funext a
      simpa only [Function.comp_def, Fin.val_last, prefixRows, Fin.lastCases_last] using arrayPrefix_row k a (Fin.last k)
    rw [htop]
    rfl
  rw [← he]
  exact ht.comp h

/-- The actual signed pure link has nonnegative support at every positive boundary point. -/
theorem glSignedOrbitalBoundaryLink_nonnegative (v : UpsilonPlus) (k : ℕ) :
    ∀ᵐ a ∂glSignedOrbitalBoundaryLink k (positiveOrbitalParameter v), ∀ i, 0 ≤ a.val i := by
  rw [glSignedOrbitalBoundaryLink_apply]
  let F : Set (Row (k+1)) := {a | ∀ i, 0 ≤ a.val i}
  have hF : IsClosed F := isClosed_nonnegativeOrbitalRow (k+1)
  have ht := glPositiveOrbitalRowLaw_tendsto (positiveApproximation v) v (tendsto_positiveApproximation v) k
  have hb := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto ht hF
  have he (m : ℕ) :
      (orbitalRowLaw (.finite glOrbitalTheta) k m (fun n => glOrbitalRow (positiveApproximation v n)) : Measure (Row (k+1))) F = 1 :=
    (mem_ae_iff_prob_eq_one hF.measurableSet).mp (glOrbitalRowLaw_nonnegative (positiveApproximation v) (.finite glOrbitalTheta) k m)
  simp only [he, limsup_const] at hb
  exact (mem_ae_iff_prob_eq_one hF.measurableSet).mpr (le_antisymm (prob_le_one) hb)

/-- The actual positive boundary-to-finite links. The positive-part map is
an identity on the support, by the preceding theorem. -/
def glPositiveOrbitalBoundaryLink (k : ℕ) : Kernel UpsilonPlus (WPlus (k+1)) :=
  ((glSignedOrbitalBoundaryLink k).comap positiveOrbitalParameter continuous_positiveOrbitalParameter.measurable).map glOrbitalPositivePart

instance glPositiveOrbitalBoundaryLink_markov (k : ℕ) : IsMarkovKernel (glPositiveOrbitalBoundaryLink k) :=
  Kernel.IsMarkovKernel.map _ continuous_glOrbitalPositivePart.measurable

/-- Forgetting the positivity proof gives the SAME signed pure law, with no clipping. -/
theorem glPositiveOrbitalBoundaryLink_map_signed (v : UpsilonPlus) (k : ℕ) :
    (glPositiveOrbitalBoundaryLink k v).map glOrbitalRow = glSignedOrbitalBoundaryLink k (positiveOrbitalParameter v) := by
  rw [glPositiveOrbitalBoundaryLink, Kernel.map_apply _ continuous_glOrbitalPositivePart.measurable,
    Kernel.comap_apply, Measure.map_map continuous_glOrbitalRow.measurable continuous_glOrbitalPositivePart.measurable]
  refine Eq.trans (Measure.map_congr (g := id) ?_) Measure.map_id
  filter_upwards [glSignedOrbitalBoundaryLink_nonnegative v k] with a ha
  apply Subtype.ext
  funext i
  exact max_eq_left (ha i)

private theorem bind_map_of_preserving {A B C D : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] (μ : Measure A) (K : Kernel A B) (L : Kernel C D)
    {f : A → C} {g : B → D} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ x, L (f x) = (K x).map g) :
    (μ.map f).bind L = (μ.bind K).map g := by
  rw [Measure.bind_map hf.aemeasurable L.aemeasurable, Measure.map_bind K.aemeasurable hg.aemeasurable]
  exact Measure.bind_congr_right (ae_of_all _ h)

/-- Exact coherence of the actual positive boundary links with the Haar
closed-corner links, including all singular boundary parameters. -/
theorem glPositiveOrbitalBoundaryLink_coherent (k : ℕ) :
    glClosedOrbitalLink k ∘ₖ glPositiveOrbitalBoundaryLink (k+1) = glPositiveOrbitalBoundaryLink k := by
  ext1 v
  have he : Function.Injective (fun μ : Measure (WPlus (k+1)) => μ.map glOrbitalRow) := by
    intro μ ν h
    have h' := congrArg (fun ρ : Measure (Row (k+1)) => ρ.map glOrbitalPositivePart) h
    have hId : glOrbitalPositivePart ∘ glOrbitalRow = (id : WPlus (k+1) → WPlus (k+1)) := by
      funext x
      apply Subtype.ext
      funext i
      exact max_eq_left (x.property.2 i)
    simpa only [Measure.map_map continuous_glOrbitalPositivePart.measurable continuous_glOrbitalRow.measurable,
      hId, Measure.map_id] using h'
  apply he
  change ((glClosedOrbitalLink k ∘ₖ glPositiveOrbitalBoundaryLink (k+1)) v).map glOrbitalRow =
    (glPositiveOrbitalBoundaryLink k v).map glOrbitalRow
  rw [glPositiveOrbitalBoundaryLink_map_signed]
  change ((glPositiveOrbitalBoundaryLink (k+1) v).bind (glClosedOrbitalLink k)).map glOrbitalRow = _
  rw [← bind_map_of_preserving _ (glClosedOrbitalLink k)
    (OrbitalBeta.dixonAnderson (.finite glOrbitalTheta) k)
    continuous_glOrbitalRow.measurable continuous_glOrbitalRow.measurable
    (fun x => (glClosedOrbitalLink_map_signed k x).symm),
    glPositiveOrbitalBoundaryLink_map_signed]
  exact congrArg (fun K : Kernel Omega (Row (k+1)) => K (positiveOrbitalParameter v))
    (glSignedOrbitalBoundaryLink_coherent k)

end GLNSpde
