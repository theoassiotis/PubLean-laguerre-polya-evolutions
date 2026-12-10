module

public import GLNSpde.Finite.MatrixGLSpectralChartLogGenerator

/-! Globally smooth compact tests for the genuine logarithmic spectral
coordinate on a whole positive simple compact stratum. -/

@[expose] public section

open Filter Set Matrix
open scoped BigOperators Topology ContDiff
open MatrixBougerol.MultiplicativeCoordinates

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde

open Draft

theorem spectralChartLogEigenvalue_exists_compact_extension {n : ℕ}
    (K : Set (MatrixDriver n → ℝ)) (hK : IsCompact K)
    (hs : ∀ z ∈ K, Function.Injective (fun j => spectralChartEigenvalue j z))
    (hp : ∀ z ∈ K, ∀ j, 0 < spectralChartEigenvalue j z) (i : Fin n) :
    ∃ g : (MatrixDriver n → ℝ) → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      ∀ z ∈ K, g =ᶠ[𝓝 z] (fun w => Real.log (spectralChartEigenvalue i w)) := by
  let S : Set (MatrixDriver n → ℝ) := {z | Function.Injective (fun j => spectralChartEigenvalue j z)} ∩
    {z | 0 < spectralChartEigenvalue i z}
  have hS : IsOpen S := (isOpen_spectralChartSimpleSet n).inter
    (isOpen_lt continuous_const (continuous_spectralChartEigenvalue i))
  obtain ⟨g,hg,hgc,_,hge⟩ := spectralChart_exists_contDiff_compact_extension
    (fun w => Real.log (spectralChartEigenvalue i w)) K S hK hS
    (fun z hz => ⟨hs z hz,hp z hz i⟩)
    (fun z hz => (contDiffAt_spectralChartEigenvalue_of_simple z i hz.1).log hz.2.ne')
  exact ⟨g,hg,hgc,hge⟩

/-- The actual finite Gram generator is local in the test function and its
genuine first and second derivatives. -/
theorem glGramGenerator_congr_of_eventuallyEq {n : ℕ} (θ : ℝ) (M : ComplexMatrix n)
    (f g : (MatrixDriver n → ℝ) → ℝ)
    (hg : g =ᶠ[𝓝 (coordinatesOfMatrix (glLeftGram M))] f) :
    glGramGenerator θ g M = glGramGenerator θ f M := by
  simp only [glGramGenerator_fderiv_expression,hg.fderiv_eq,(hg.fderiv (𝕜:=ℝ)).fderiv_eq]

theorem glGramGenerator_spectralChartLogCutoff {n : ℕ} (θ : ℝ) (M : ComplexMatrix n)
    (hs : Function.Injective (glMatrix_sortedGram M).1) (hp : ∀ i, 0 < (glMatrix_sortedGram M).1 i)
    (i : Fin n) (g : (MatrixDriver n → ℝ) → ℝ)
    (hg : g =ᶠ[𝓝 (coordinatesOfMatrix (glLeftGram M))]
      (fun z => Real.log (spectralChartEigenvalue i z))) :
    glGramGenerator θ g M =
      4*glLogParticleDrift θ (fun j => Real.log ((glMatrix_sortedGram M).1 j)) i+2*(n:ℝ) := by
  rw [glGramGenerator_congr_of_eventuallyEq θ M _ g hg]
  exact glGramGenerator_spectralChartLogEigenvalue θ M hs hp i

/-- Exact additive-log noise factor on the intended positive simple chart.
It is twice the normalized actual Brownian rotation row. -/
theorem glGramNoiseCoefficient_logCutoff {n : ℕ} {Ω : Type}
    (M : Process Ω (ComplexMatrix n)) (t : Time) (sample : Ω)
    (hs : Function.Injective (glMatrix_sortedGram (M t sample)).1)
    (hp : ∀ i, 0 < (glMatrix_sortedGram (M t sample)).1 i)
    (i : Fin n) (a : MatrixDriver n) (g : (MatrixDriver n → ℝ) → ℝ)
    (hg : g =ᶠ[𝓝 (coordinatesOfMatrix (glLeftGram (M t sample)))]
      (fun z => Real.log (spectralChartEigenvalue i z))) :
    glGramNoiseCoefficient M g a t sample = 2*spectralChartNoiseCoefficient (M t sample) i a := by
  have hsimple : Function.Injective (fun j => spectralChartEigenvalue j (coordinatesOfMatrix (glLeftGram (M t sample)))) := by
    simpa only [spectralChartEigenvalue_coordinates _ (glLeftGram_isHermitian _),
      glMatrix_sortedGram,glMatrix_hermitianGram] using hs
  have hf := contDiffAt_spectralChartEigenvalue_of_simple _ i hsimple
  have hval := spectralChart_cutoff_value (M t sample) i (spectralChartEigenvalue i) Filter.EventuallyEq.rfl
  have hn : spectralChartEigenvalue i (coordinatesOfMatrix (glLeftGram (M t sample))) ≠ 0 := by
    intro hz
    exact (hp i).ne' (hval.symm.trans hz)
  rw [glGramNoiseCoefficient_eq_fderiv,hg.fderiv_eq,
    spectralChart_fderiv_log _ _ _ hf hn,hval]
  unfold spectralChartNoiseCoefficient
  field_simp

end GLNSpde
