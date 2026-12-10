import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The radial cutoffs used for the finite positive generator core. -/

open Filter Function Finset Set Topology
open scoped ContDiff Topology

namespace ISDE.Finite

variable {N : ℕ}

private def orbitCutoffBump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, by norm_num, by norm_num⟩

/-- This cutoff is one on the inner Euclidean ball and vanishes outside a
larger Euclidean ball. Its scale parameter is the reciprocal radius. -/
noncomputable def orbitRadialCutoff (r : ℝ) (z : Fin N → ℝ) : ℝ :=
  orbitCutoffBump (∑ i, (r * z i)^2)

theorem contDiff_orbitRadialCutoff (r : ℝ) :
    ContDiff ℝ ∞ (@orbitRadialCutoff N r) := by
  apply orbitCutoffBump.contDiff.comp
  apply ContDiff.sum
  intro i _
  exact ((contDiff_const (c := r)).mul (contDiff_apply ℝ (fun _ : Fin N => ℝ) i)).pow 2

theorem orbitRadialCutoff_nonneg (r : ℝ) (z : Fin N → ℝ) :
    0 ≤ orbitRadialCutoff r z :=
  orbitCutoffBump.nonneg

theorem orbitRadialCutoff_le_one (r : ℝ) (z : Fin N → ℝ) :
    orbitRadialCutoff r z ≤ 1 :=
  orbitCutoffBump.le_one

theorem orbitRadialCutoff_symmetric (r : ℝ)
    (σ : Equiv.Perm (Fin N)) (z : Fin N → ℝ) :
    orbitRadialCutoff r (z ∘ σ) = orbitRadialCutoff r z := by
  unfold orbitRadialCutoff
  congr 1
  exact Equiv.sum_comp σ (fun i => (r * z i)^2)

theorem orbitRadialCutoff_eq_dilation (r : ℝ) (z : Fin N → ℝ) :
    orbitRadialCutoff r z = orbitRadialCutoff 1 (r • z) := by
  simp only [orbitRadialCutoff, one_mul, Pi.smul_apply, smul_eq_mul]

private theorem hasCompactSupport_baseCutoff (N : ℕ) :
    HasCompactSupport (@orbitRadialCutoff N 1) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Fin N → ℝ) 2)
  intro z hz
  have h : ∑ i, (z i)^2 < 2 := by
    change orbitCutoffBump (∑ i, (1 * z i)^2) ≠ 0 at hz
    simp only [one_mul] at hz
    rw [← mem_support, orbitCutoffBump.support_eq, Metric.mem_ball, dist_zero_right] at hz
    exact (le_abs_self _).trans_lt hz
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  intro i
  rw [Real.norm_eq_abs]
  have hi : (z i)^2 ≤ ∑ k, (z k)^2 := single_le_sum (fun k _ => sq_nonneg (z k)) (mem_univ i)
  rw [← sq_abs] at hi
  by_contra! hh
  nlinarith [mul_pos (sub_pos.mpr hh) (by positivity : 0 < |z i| + 2)]

theorem hasCompactSupport_orbitRadialCutoff {r : ℝ} (hr : r ≠ 0) :
    HasCompactSupport (@orbitRadialCutoff N r) := by
  rw [funext (orbitRadialCutoff_eq_dilation r)]
  exact (hasCompactSupport_baseCutoff N).comp_smul hr

theorem orbitRadialCutoff_eventuallyEq_one (r : ℝ) (z : Fin N → ℝ)
    (hz : ∑ i, (r * z i)^2 < 1) :
    orbitRadialCutoff r =ᶠ[𝓝 z] (fun _ => 1) := by
  let q (y : Fin N → ℝ) := ∑ i, (r * y i)^2
  have hq : Continuous q := by
    apply continuous_finsetSum
    intro i _
    have hi : Continuous (fun y : Fin N → ℝ => y i) := continuous_apply i
    exact (hi.const_mul r).pow 2
  have hz' : q z ∈ Metric.ball (0 : ℝ) orbitCutoffBump.rIn := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]
    exact hz
  have h:= (hq.tendsto z).eventually (orbitCutoffBump.eventuallyEq_one_of_mem_ball hz')
  exact h.mono fun y hy => hy

end ISDE.Finite
