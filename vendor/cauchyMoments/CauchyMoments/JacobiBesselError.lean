module
public import CauchyMoments.JacobiReversePolynomial
public import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A scalar summable error bound for the actual polynomial-to-Bessel limit on each complex disk. -/

public section
noncomputable section
open Filter Topology
namespace CauchyMoments

@[expose] def jacobiBesselSeriesError (r : ℝ) (N d : ℕ) (R : ℝ) : ℝ :=
  ∑' j : ℕ,|jacobiFallingRatio N d (2*j)-1| * |jacobiBesselCoefficient r j| * R^(2*j)

theorem jacobiFallingRatio_sub_one_abs_le (N d k : ℕ) (hd : d≤1) :
    |jacobiFallingRatio N d k-1|≤1 := by
  rw [abs_le]
  constructor <;> linarith only [jacobiFallingRatio_nonneg N d k,jacobiFallingRatio_le_one N d k hd]

theorem summable_jacobiBesselSeriesError (r R : ℝ) (N d : ℕ) (hr : 0<r) (hR : 0≤R) (hd : d≤1) :
    Summable (fun j : ℕ => |jacobiFallingRatio N d (2*j)-1| * |jacobiBesselCoefficient r j| * R^(2*j)) := by
  have h := summable_jacobiBesselCoefficient r R hr
  rw [abs_of_nonneg hR] at h
  apply h.of_nonneg_of_le (fun j => by positivity)
  intro j
  calc
    _ ≤ 1*|jacobiBesselCoefficient r j| * R^(2*j) := by
      gcongr
      exact jacobiFallingRatio_sub_one_abs_le N d (2*j) hd
    _ = _ := by ring

theorem tendsto_jacobiBesselSeriesError (r R : ℝ) (d : ℕ) (hr : 0<r) (hR : 0≤R) (hd : d≤1) :
    Tendsto (fun N : ℕ => jacobiBesselSeriesError r N d R) atTop (𝓝 0) := by
  have hs := summable_jacobiBesselCoefficient r R hr
  rw [abs_of_nonneg hR] at hs
  have h := tendsto_tsum_of_dominated_convergence hs (g := fun _ : ℕ => (0:ℝ))
    (f := fun N j : ℕ => |jacobiFallingRatio N d (2*j)-1| * |jacobiBesselCoefficient r j| * R^(2*j))
    (fun j => by
      have ht := (((tendsto_jacobiFallingRatio d (2*j)).sub_const 1).abs.mul_const
        |jacobiBesselCoefficient r j|).mul_const (R^(2*j))
      simpa only [sub_self,abs_zero,zero_mul] using ht)
    (Eventually.of_forall (fun N j => by
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity :
        0≤|jacobiFallingRatio N d (2*j)-1| * |jacobiBesselCoefficient r j| * R^(2*j))]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (jacobiFallingRatio_sub_one_abs_le N d (2*j) hd) (abs_nonneg _))
        (pow_nonneg hR _) |>.trans (by rw [one_mul])))
  simpa only [jacobiBesselSeriesError,tsum_zero] using h

/-- One bound, independent of z throughout the disk, controls the actual
finite-polynomial error against the actual entire Bessel limit. -/
theorem scaledJacobiReverse_error_le (r R : ℝ) (N d : ℕ) (hr : 0<r) (hR : 0≤R) (hd : d≤1)
    (z : ℂ) (hz : ‖z‖≤R) :
    ‖(scaledJacobiReverse r N d).eval z-jacobiBesselLimit r z‖≤jacobiBesselSeriesError r N d R := by
  let g : ℕ → ℂ := fun j => (jacobiBesselCoefficient r j:ℂ)*z^(2*j)
  let f : ℕ → ℂ := fun j => (jacobiFallingRatio N d (2*j):ℂ)*g j
  have hb := summable_jacobiBesselCoefficient r R hr
  rw [abs_of_nonneg hR] at hb
  have hg : Summable (fun j => ‖g j‖) := by
    apply hb.of_norm_bounded
    intro j
    dsimp [g]
    rw [abs_of_nonneg (norm_nonneg _),norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz _) (abs_nonneg _)
  have hf : Summable (fun j => ‖f j‖) := by
    apply hg.of_norm_bounded
    intro j
    dsimp only [f]
    rw [norm_norm,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (jacobiFallingRatio_nonneg N d (2*j))]
    exact mul_le_of_le_one_left (norm_nonneg _) (jacobiFallingRatio_le_one N d (2*j) hd)
  rw [scaledJacobiReverse_eval_eq_tsum,jacobiBesselLimit_eq_tsum r hr]
  simp_rw [mul_assoc]
  change ‖(∑' j : ℕ,f j)-(∑' j : ℕ,g j)‖≤jacobiBesselSeriesError r N d R
  rw [←hf.of_norm.tsum_sub hg.of_norm]
  apply tsum_of_norm_bounded (summable_jacobiBesselSeriesError r R N d hr hR hd).hasSum
  intro j
  change ‖(jacobiFallingRatio N d (2*j):ℂ)*((jacobiBesselCoefficient r j:ℂ)*z^(2*j))-
    (jacobiBesselCoefficient r j:ℂ)*z^(2*j)‖≤_
  rw [show (jacobiFallingRatio N d (2*j):ℂ)*((jacobiBesselCoefficient r j:ℂ)*z^(2*j))-
      (jacobiBesselCoefficient r j:ℂ)*z^(2*j)=
      ((jacobiFallingRatio N d (2*j)-1:ℝ):ℂ)*(jacobiBesselCoefficient r j:ℂ)*z^(2*j) by push_cast; ring,
    norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz _) (by positivity)

end CauchyMoments
end
