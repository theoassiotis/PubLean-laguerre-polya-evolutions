module

public import GLNSpde.Finite.MatrixGLSpectralChartCutoffNoise
public import GLNSpde.Finite.MatrixGLSpectralChartClosedExitIto

/-! A common positive simple chart for all actual spectral coordinates and
the globally continuous normalized noise representatives. -/

@[expose] public section

open Filter Set Matrix
open scoped BigOperators Topology ContDiff

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde

open Draft

/-- All spectral coordinates admit globally smooth compact cutoff tests
on one common closed ball, with positive coordinate floors. This supplies
the exact local state chart for actual Brownian normalization. -/
theorem spectralChartEigenvalue_exists_closed_noise_chart {n : ℕ}
    (z : MatrixDriver n → ℝ)
    (hs : Function.Injective (fun j => spectralChartEigenvalue j z))
    (hp : ∀ i, 0 < spectralChartEigenvalue i z) :
    ∃ (g : Fin n → (MatrixDriver n → ℝ) → ℝ) (ε : Fin n → ℝ) (r : ℝ),
      0 < r ∧ (∀ i, 0 < ε i) ∧ (∀ i, ContDiff ℝ ∞ (g i) ∧ HasCompactSupport (g i)) ∧
      (∀ w ∈ Metric.closedBall z r,
        Function.Injective (fun j => spectralChartEigenvalue j w) ∧
          ∀ i, ε i ≤ spectralChartEigenvalue i w ∧ g i =ᶠ[𝓝 w] spectralChartEigenvalue i) := by
  classical
  choose g hgsmooth hgcompact hgsupport hge using
    (fun i : Fin n => spectralChartEigenvalue_exists_contDiff_extension z hs i)
  let ε : Fin n → ℝ := fun i => spectralChartEigenvalue i z / 2
  have hε (i : Fin n) : 0 < ε i := half_pos (hp i)
  have hnear : ∀ᶠ w in 𝓝 z, ∀ i, g i =ᶠ[𝓝 w] spectralChartEigenvalue i :=
    Filter.eventually_all.mpr fun i => (hge i).eventuallyEq_nhds
  have hpos : ∀ᶠ w in 𝓝 z, ∀ i, ε i < spectralChartEigenvalue i w := by
    apply Filter.eventually_all.mpr
    intro i
    exact (isOpen_lt continuous_const (continuous_spectralChartEigenvalue i)).mem_nhds
      (half_lt_self (hp i))
  have hsimple : {w | Function.Injective (fun j => spectralChartEigenvalue j w)} ∈ 𝓝 z :=
    (isOpen_spectralChartSimpleSet n).mem_nhds hs
  obtain ⟨r,hr,hrsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem hsimple (inter_mem hpos hnear))
  refine ⟨g,ε,r,hr,hε,(fun i => ⟨hgsmooth i,hgcompact i⟩),?_⟩
  intro w hw
  have hh := hrsub hw
  exact ⟨hh.1,fun i => ⟨(hh.2.1 i).le,hh.2.2 i⟩⟩

end GLNSpde
