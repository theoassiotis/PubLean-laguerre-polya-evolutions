module

public import LaguerreEvolution.Internal.DixonAndersonBoundaryExtension
import Mathlib.Tactic

/-! Full moment characterization and weak convergence for the unique continuous
extension, without choosing a new boundary kernel definition. -/

public section

open Set Filter MeasureTheory MvPolynomial
open scoped Topology

namespace LaguerreGeneral.Internal

lemma continuous_strictOrderedCubeInclusion (n : ℕ) :
    Continuous (strictOrderedCubeInclusion n) := by
  exact continuous_subtype_val.subtype_mk _

lemma dixonAnderson_cube_extension_momentMap (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (F : C(orderedUnitCube (n + 1), ProbabilityMeasure (orderedUnitCube n)))
    (hF : ∀ z : strictOrderedUnitCube (n + 1),
      F (strictOrderedCubeInclusion (n + 1) z) = dixonAndersonOrderedCubeLaw n θ hθ z)
    (x : orderedUnitCube (n + 1)) :
    orderedProbabilityMomentMap n (F x) = orderedCubeLinkMomentMap n θ hθ x := by
  exact (denseRange_strictOrderedCubeInclusion (n + 1)).induction_on
    (p := fun x => orderedProbabilityMomentMap n (F x) = orderedCubeLinkMomentMap n θ hθ x) x
    (isClosed_eq ((continuous_orderedProbabilityMomentMap n).comp F.continuous)
      (continuous_orderedCubeLinkMomentMap n θ hθ))
    (fun z => by rw [hF z]; exact dixonAndersonOrderedCubeLaw_momentMap n θ hθ z)

lemma continuous_dixonAndersonOrderedCubeLaw (n : ℕ) (θ : ℝ) (hθ : 0 < θ) :
    Continuous (dixonAndersonOrderedCubeLaw n θ hθ) := by
  obtain ⟨F, hF, _⟩ := exists_unique_continuous_dixonAnderson_cube_extension n θ hθ
  have heq : dixonAndersonOrderedCubeLaw n θ hθ =
      F ∘ strictOrderedCubeInclusion (n + 1) := by
    funext z
    exact (hF z).symm
  rw [heq]
  exact F.continuous.comp (continuous_strictOrderedCubeInclusion (n + 1))

lemma dixonAnderson_strict_laws_tendsto_cube_extension
    (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (F : C(orderedUnitCube (n + 1), ProbabilityMeasure (orderedUnitCube n)))
    (hF : ∀ z : strictOrderedUnitCube (n + 1),
      F (strictOrderedCubeInclusion (n + 1) z) = dixonAndersonOrderedCubeLaw n θ hθ z)
    {ι : Type*} (l : Filter ι) (z : ι → strictOrderedUnitCube (n + 1))
    (x : orderedUnitCube (n + 1))
    (hz : Tendsto (fun i => strictOrderedCubeInclusion (n + 1) (z i)) l (𝓝 x)) :
    Tendsto (fun i => dixonAndersonOrderedCubeLaw n θ hθ (z i)) l (𝓝 (F x)) := by
  have ht := (F.continuous.tendsto x).comp hz
  simpa only [Function.comp_def, hF] using ht

lemma exists_unique_continuous_dixonAnderson_cube_extension_with_moments
    (n : ℕ) (θ : ℝ) (hθ : 0 < θ) :
    ∃! F : C(orderedUnitCube (n + 1), ProbabilityMeasure (orderedUnitCube n)),
      (∀ z : strictOrderedUnitCube (n + 1),
        F (strictOrderedCubeInclusion (n + 1) z) = dixonAndersonOrderedCubeLaw n θ hθ z) ∧
      (∀ x : orderedUnitCube (n + 1),
        orderedProbabilityMomentMap n (F x) = orderedCubeLinkMomentMap n θ hθ x) := by
  obtain ⟨F, hF, huniq⟩ := exists_unique_continuous_dixonAnderson_cube_extension n θ hθ
  exact ⟨F, ⟨hF, dixonAnderson_cube_extension_momentMap n θ hθ F hF⟩,
    fun G hG => huniq G hG.1⟩

end LaguerreGeneral.Internal
