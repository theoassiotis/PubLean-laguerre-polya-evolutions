module

public import GLNSpde.Finite.MatrixGLSpectralChartProjection

/-! Smoothness of the actual ordered Hermitian eigenvalue coordinate at
simple spectrum. The local implicit root is identified with the ordered
spectral coordinate by its already checked continuity and root equation. -/

@[expose] public section

open Filter Set Matrix
open scoped BigOperators Topology ContDiff
open MatrixBougerol.MultiplicativeCoordinates

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde

open Draft

/-- The actual ordered eigenvalue map of the Hermitian projection is smooth
at every simple-spectrum point of the receiving real coordinate carrier. -/
theorem contDiffAt_spectralChartEigenvalue_of_simple {n : ℕ}
    (z : MatrixDriver n → ℝ) (i : Fin n)
    (hs : Function.Injective (fun j => spectralChartEigenvalue j z)) :
    ContDiffAt ℝ ∞ (spectralChartEigenvalue i) z := by
  let x := fun j => spectralChartEigenvalue j z
  let c := ∏ j ∈ Finset.univ.erase i, (x i-x j)
  have hd : HasDerivAt (fun t => spectralChartEquation (z,t)) c (x i) := by
    apply (hasDerivAt_rootProduct x i).congr_of_eventuallyEq
    exact Eventually.of_forall fun t => spectralChartEquation_eq_product z t
  obtain ⟨ψ, hψ0, hψsmooth, hψroot⟩ := exists_smooth_simple_root spectralChartEquation
    (contDiff_spectralChartEquation n) z (x i) c (spectralChartEquation_eigenvalue z i)
    hd (rootProduct_derivative_ne_zero x hs i)
  have hpair : Tendsto (fun w => (w, spectralChartEigenvalue i w)) (𝓝 z) (𝓝 (z,x i)) :=
    (continuous_id.prodMk (continuous_spectralChartEigenvalue i)).continuousAt.tendsto
  have he : spectralChartEigenvalue i =ᶠ[𝓝 z] ψ := by
    filter_upwards [hpair.eventually hψroot] with w hw
    exact ((hw).mp (spectralChartEquation_eigenvalue w i)).symm
  exact hψsmooth.congr_of_eventuallyEq he

/-- Real coordinates of an actual Hermitian matrix give exactly its reused
ordered spectral coordinate; no projection or carrier gap remains. -/
theorem spectralChartEigenvalue_coordinates {n : ℕ} (A : ComplexMatrix n)
    (hA : A.IsHermitian) (i : Fin n) :
    spectralChartEigenvalue i (coordinatesOfMatrix A) = (OV.MatrixModel.eigenvalues ⟨A,hA⟩).x i := by
  have he : spectralChartHermitian (coordinatesOfMatrix A) = (⟨A,hA⟩ : OV.MatrixModel.Hermitian n) :=
    Subtype.ext (spectralChartProjection_coordinates A hA)
  exact congrArg (fun H : OV.MatrixModel.Hermitian n => (OV.MatrixModel.eigenvalues H).x i) he

/-- Local smoothness at every actual Hermitian matrix with simple ordered
spectrum, in exactly the real coordinates used by the spectral Itô bridge. -/
theorem contDiffAt_spectralChartEigenvalue_at_Hermitian {n : ℕ} (A : ComplexMatrix n)
    (hA : A.IsHermitian) (hs : Function.Injective (OV.MatrixModel.eigenvalues ⟨A,hA⟩).x) (i : Fin n) :
    ContDiffAt ℝ ∞ (spectralChartEigenvalue i) (coordinatesOfMatrix A) := by
  apply contDiffAt_spectralChartEigenvalue_of_simple
  simpa only [spectralChartEigenvalue_coordinates A hA] using hs

 
theorem isOpen_spectralChartSimpleSet (n : ℕ) :
    IsOpen {z : MatrixDriver n → ℝ | Function.Injective (fun j => spectralChartEigenvalue j z)} := by
  classical
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hne (i j : Fin n) : ∀ᶠ w in 𝓝 z,
      i ≠ j → spectralChartEigenvalue i w ≠ spectralChartEigenvalue j w := by
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    · have hzero : spectralChartEigenvalue i z ≠ spectralChartEigenvalue j z :=
        fun h => hij (hz h)
      have hh : ∀ᶠ w in 𝓝 z, spectralChartEigenvalue i w ≠ spectralChartEigenvalue j w :=
        (isOpen_ne_fun (continuous_spectralChartEigenvalue i)
          (continuous_spectralChartEigenvalue j)).mem_nhds hzero
      exact hh.mono fun _ h _ => h
  have hall : ∀ᶠ w in 𝓝 z, ∀ i j : Fin n,
      i ≠ j → spectralChartEigenvalue i w ≠ spectralChartEigenvalue j w :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => hne i j
  exact hall.mono fun w hw i j he => by
    by_contra hij
    exact hw i j hij he

/-- Every ordered spectral coordinate is smooth throughout the open
simple-spectrum locus; no collision smoothness is asserted. -/
theorem contDiffOn_spectralChartEigenvalue_simpleSet {n : ℕ} (i : Fin n) :
    ContDiffOn ℝ ∞ (spectralChartEigenvalue i)
      {z : MatrixDriver n → ℝ | Function.Injective (fun j => spectralChartEigenvalue j z)} :=
  fun z hz => (contDiffAt_spectralChartEigenvalue_of_simple z i hz).contDiffWithinAt

end GLNSpde
