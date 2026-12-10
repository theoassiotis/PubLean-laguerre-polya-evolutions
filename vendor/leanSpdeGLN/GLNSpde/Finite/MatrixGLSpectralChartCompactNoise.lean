module

public import GLNSpde.Finite.MatrixGLSpectralChartCompact
public import GLNSpde.Finite.MatrixGLSpectralChartNoiseAtlas

/-! One common globally smooth cutoff/noise family on any compact subset
of the actual positive simple spectral locus, with checked positive floors. -/

@[expose] public section

open Filter Set
open scoped Topology ContDiff

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde

open Draft

/-- On every compact positive simple stratum there are simultaneous global
smooth spectral tests, local derivative agreement at every stratum point,
and positive floors for every normalized noise denominator. -/
theorem spectralChartEigenvalue_exists_compact_noise_chart {n : ℕ}
    (K : Set (MatrixDriver n → ℝ)) (hK : IsCompact K)
    (hs : ∀ z ∈ K, Function.Injective (fun j => spectralChartEigenvalue j z))
    (hp : ∀ z ∈ K, ∀ i, 0 < spectralChartEigenvalue i z) :
    ∃ (g : Fin n → (MatrixDriver n → ℝ) → ℝ) (ε : Fin n → ℝ),
      (∀ i, 0 < ε i) ∧ (∀ i, ContDiff ℝ ∞ (g i) ∧ HasCompactSupport (g i)) ∧
      (∀ w ∈ K, Function.Injective (fun j => spectralChartEigenvalue j w) ∧
        ∀ i, ε i ≤ spectralChartEigenvalue i w ∧ g i =ᶠ[𝓝 w] spectralChartEigenvalue i) := by
  classical
  choose g hgsmooth hgcompact hgsupport hge using
    (fun i : Fin n => spectralChartEigenvalue_exists_compact_extension K hK hs i)
  choose ε hε hεbound using (fun i : Fin n => hK.exists_forall_le'
    (continuous_spectralChartEigenvalue i).continuousOn (fun z hz => hp z hz i))
  exact ⟨g,ε,hε,(fun i => ⟨hgsmooth i,hgcompact i⟩),
    fun w hw => ⟨hs w hw,fun i => ⟨hεbound i w hw,hge i w hw⟩⟩⟩

end GLNSpde
