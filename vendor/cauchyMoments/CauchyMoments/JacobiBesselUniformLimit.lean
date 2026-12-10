module
public import CauchyMoments.JacobiBesselError
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.Ring

/-! Actual compact-uniform Bessel limits of the two adjacent scaled reverse polynomials,
including their actual analytic derivatives. -/

public section
noncomputable section
open Set Filter Topology
namespace CauchyMoments

theorem tendstoUniformlyOn_scaledJacobiReverse_disk (r R : ℝ) (d : ℕ)
    (hr : 0<r) (hR : 0≤R) (hd : d≤1) :
    TendstoUniformlyOn (fun N : ℕ => fun z : ℂ => (scaledJacobiReverse r N d).eval z)
      (jacobiBesselLimit r) atTop (Metric.closedBall 0 R) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have ht := (tendsto_jacobiBesselSeriesError r R d hr hR hd).eventually (eventually_lt_nhds hε)
  filter_upwards [ht] with N hN z hz
  rw [dist_eq_norm,norm_sub_rev]
  apply (scaledJacobiReverse_error_le r R N d hr hR hd z _).trans_lt hN
  simpa only [Metric.mem_closedBall,dist_zero_right] using hz

/-- Uniform convergence of the actual two adjacent reverse polynomial
sequences to the actual entire Bessel limit on every compact complex set. -/
theorem tendstoUniformlyOn_scaledJacobiReverse (r : ℝ) (d : ℕ) (hr : 0<r) (hd : d≤1)
    (K : Set ℂ) (hK : IsCompact K) :
    TendstoUniformlyOn (fun N : ℕ => fun z : ℂ => (scaledJacobiReverse r N d).eval z)
      (jacobiBesselLimit r) atTop K := by
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  apply (tendstoUniformlyOn_scaledJacobiReverse_disk r (max R 0) d hr (le_max_right _ _) hd).mono
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (hR z hz).trans (le_max_left _ _)

theorem tendstoLocallyUniformlyOn_scaledJacobiReverse (r : ℝ) (d : ℕ) (hr : 0<r) (hd : d≤1) :
    TendstoLocallyUniformlyOn (fun N : ℕ => fun z : ℂ => (scaledJacobiReverse r N d).eval z)
      (jacobiBesselLimit r) atTop univ := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
  intro K _ hK
  exact tendstoUniformlyOn_scaledJacobiReverse r d hr hd K hK

/-- Actual derivatives also converge locally uniformly; the finite
functions are actual holomorphic polynomials, not a formal derivative sequence. -/
theorem tendstoLocallyUniformlyOn_deriv_scaledJacobiReverse (r : ℝ) (d : ℕ) (hr : 0<r) (hd : d≤1) :
    TendstoLocallyUniformlyOn (fun N : ℕ => deriv (fun z : ℂ => (scaledJacobiReverse r N d).eval z))
      (deriv (jacobiBesselLimit r)) atTop univ := by
  apply (tendstoLocallyUniformlyOn_scaledJacobiReverse r d hr hd).deriv _ isOpen_univ
  exact Eventually.of_forall (fun N => (scaledJacobiReverse r N d).differentiable.differentiableOn)

theorem tendstoUniformlyOn_deriv_scaledJacobiReverse (r : ℝ) (d : ℕ) (hr : 0<r) (hd : d≤1)
    (K : Set ℂ) (hK : IsCompact K) :
    TendstoUniformlyOn (fun N : ℕ => deriv (fun z : ℂ => (scaledJacobiReverse r N d).eval z))
      (deriv (jacobiBesselLimit r)) atTop K := by
  exact ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mp
    (tendstoLocallyUniformlyOn_deriv_scaledJacobiReverse r d hr hd)) K (subset_univ _) hK

end CauchyMoments
end
