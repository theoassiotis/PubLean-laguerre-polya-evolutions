module

public import GLNSpde.Finite.MatrixGLSpectralChartChoice
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-! Genuine globally smooth compactly supported local extensions of the
ordered spectral coordinates. The extension agrees on a neighborhood of
each simple point and is supported strictly inside the simple-spectrum
locus, supplying the analytical test-function input for local Itô. -/

@[expose] public section

open Filter Set Metric Function Module Bornology
open scoped Topology ContDiff

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde

/-- A finite-dimensional smooth bump supported in a prescribed neighborhood
can be chosen identically one on a smaller neighborhood. This adds the
plateau conclusion to the checked Mathlib Euclidean-bump construction. -/
theorem spectralChart_exists_bump {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {s : Set E} {z : E} (hs : s ∈ 𝓝 z) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ s ∧
      χ =ᶠ[𝓝 z] (fun _ => 1) := by
  obtain ⟨d : ℝ, hd : 0 < d, hds : Euclidean.closedBall z d ⊆ s⟩ :=
    Euclidean.nhds_basis_closedBall.mem_iff.mp hs
  let c : ContDiffBump (toEuclidean z) :=
    { rIn := d/2, rOut := d, rIn_pos := half_pos hd, rIn_lt_rOut := half_lt_self hd }
  let χ : E → ℝ := c ∘ toEuclidean
  have hsupp : support χ ⊆ Euclidean.ball z d := by
    intro y hy
    have hh : toEuclidean y ∈ support c := by
      simpa only [mem_support, Function.comp_apply, χ] using hy
    rwa [c.support_eq] at hh
  have htsupp : tsupport χ ⊆ Euclidean.closedBall z d := by
    rw [tsupport, ← Euclidean.closure_ball _ hd.ne']
    exact closure_mono hsupp
  refine ⟨χ, ?_, ?_, htsupp.trans hds, ?_⟩
  · exact c.contDiff.comp (ContinuousLinearEquiv.contDiff _)
  · apply isCompact_of_isClosed_isBounded isClosed_closure
    exact Euclidean.isCompact_closedBall.isBounded.subset htsupp
  · exact c.eventuallyEq_one.comp_tendsto (toEuclidean.continuous.continuousAt.tendsto)

/-- Extend any smooth real function on an open set to a globally smooth
compactly supported function agreeing near one chosen point. -/
theorem spectralChart_exists_contDiff_extension {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (f : E → ℝ) {s : Set E} (hs : IsOpen s)
    (hf : ∀ w ∈ s, ContDiffAt ℝ ∞ f w) {z : E} (hz : z ∈ s) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ s ∧
      g =ᶠ[𝓝 z] f := by
  obtain ⟨χ,hχ,hχc,hχs,hχone⟩ := spectralChart_exists_bump (hs.mem_nhds hz)
  let g := χ*f
  refine ⟨g, ?_, hχc.mul_right, (tsupport_mul_subset_left).trans hχs, ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro w
    by_cases hw : w ∈ tsupport χ
    · exact hχ.contDiffAt.mul (hf w (hχs hw))
    · have hzero : χ =ᶠ[𝓝 w] (fun _ => 0) := notMem_tsupport_iff_eventuallyEq.mp hw
      apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      exact hzero.mono fun y hy => by simp [g, hy]
  · exact hχone.mono fun y hy => by simp [g, hy]

/-- The actual ordered spectral coordinate at every simple point has a
compactly supported globally smooth extension agreeing on a neighborhood.
Its support lies in the genuine simple-spectrum locus. -/
theorem spectralChartEigenvalue_exists_contDiff_extension {n : ℕ}
    (z : Draft.MatrixDriver n → ℝ)
    (hs : Function.Injective (fun j => spectralChartEigenvalue j z)) (i : Fin n) :
    ∃ g : (Draft.MatrixDriver n → ℝ) → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      tsupport g ⊆ {w | Function.Injective (fun j => spectralChartEigenvalue j w)} ∧
      g =ᶠ[𝓝 z] spectralChartEigenvalue i :=
  spectralChart_exists_contDiff_extension (spectralChartEigenvalue i)
    (isOpen_spectralChartSimpleSet n)
    (fun w hw => contDiffAt_spectralChartEigenvalue_of_simple w i hw) hs

end GLNSpde
