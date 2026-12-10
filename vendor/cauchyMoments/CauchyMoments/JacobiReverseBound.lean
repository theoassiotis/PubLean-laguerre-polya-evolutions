module
public import CauchyMoments.JacobiBesselAsymptotic
public import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! All-size value and derivative bounds from the summable actual coefficients. -/
public section
noncomputable section
open Set Filter Topology
namespace CauchyMoments

@[expose] def jacobiReverseBound (r : ℝ) : ℝ :=
  ∑' j : ℕ, |jacobiBesselCoefficient r j| * (2:ℝ)^(2*j)

theorem jacobiReverseBound_nonneg (r : ℝ) : 0≤jacobiReverseBound r :=
  tsum_nonneg (fun _ => by positivity)

theorem norm_scaledJacobiReverse_le (r : ℝ) (N d : ℕ) (hr : 0<r) (hd : d≤1)
    (z : ℂ) (hz : ‖z‖≤2) : ‖(scaledJacobiReverse r N d).eval z‖≤jacobiReverseBound r := by
  rw [scaledJacobiReverse_eval_eq_tsum]
  apply tsum_of_norm_bounded (by simpa [jacobiReverseBound] using (summable_jacobiBesselCoefficient r 2 hr).hasSum)
  intro j
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (jacobiFallingRatio_nonneg N d (2*j)),norm_pow]
  calc
    _ ≤ 1*|jacobiBesselCoefficient r j| * (2:ℝ)^(2*j) := by
      gcongr
      exact jacobiFallingRatio_le_one N d (2*j) hd
    _ = _ := by ring

theorem norm_deriv_scaledJacobiReverse_le (r : ℝ) (N d : ℕ) (hr : 0<r) (hd : d≤1)
    (z : ℂ) (hz : ‖z‖≤1) :
    ‖deriv (fun w : ℂ => (scaledJacobiReverse r N d).eval w) z‖≤jacobiReverseBound r := by
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c:=z) (R:=1) (by norm_num)
    (scaledJacobiReverse r N d).differentiable.diffContOnCl (fun w hw =>
      norm_scaledJacobiReverse_le r N d hr hd w (by
        have hw' : ‖w-z‖=1 := by simpa only [Metric.mem_sphere,dist_eq_norm] using hw
        have htriangle := norm_add_le (w-z) z
        rw [sub_add_cancel] at htriangle
        linarith))
  simpa only [div_one] using h

/-- On x≥1 the actual normalized polynomials are uniformly bounded. -/
theorem abs_scaledPseudoJacobiRatio_le (r : ℝ) (N d : ℕ) (hr : 0<r) (hd : d≤1)
    (x : ℝ) (hx : 1≤x) : |scaledPseudoJacobiRatio r N d hr x|≤jacobiReverseBound r := by
  have hx0 : 0<x := by linarith
  have hz : ‖((x⁻¹:ℝ):ℂ)‖≤1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hx0)]
    exact inv_le_one_of_one_le₀ hx
  have h := norm_scaledJacobiReverse_le r N d hr hd ((x⁻¹:ℝ):ℂ) (hz.trans (by norm_num))
  rw [←scaledPseudoJacobiRatio_eq_reverse r N d hr x hx0.ne',Complex.norm_real,Real.norm_eq_abs] at h
  exact h

/-- The reciprocal-variable chain factor also controls x times the derivative. -/
theorem abs_mul_deriv_scaledPseudoJacobiRatio_le (r : ℝ) (N d : ℕ) (hr : 0<r) (hd : d≤1)
    (x : ℝ) (hx : 1≤x) : |x*deriv (scaledPseudoJacobiRatio r N d hr) x|≤jacobiReverseBound r := by
  have hx0 : 0<x := by linarith
  have hz : ‖((x⁻¹:ℝ):ℂ)‖≤1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hx0)]
    exact inv_le_one_of_one_le₀ hx
  have hb := norm_deriv_scaledJacobiReverse_le r N d hr hd ((x⁻¹:ℝ):ℂ) hz
  have hre := Complex.abs_re_le_norm (deriv (fun z : ℂ => (scaledJacobiReverse r N d).eval z) ((x⁻¹:ℝ):ℂ))
  rw [deriv_scaledPseudoJacobiRatio r N d hr x hx0,abs_mul,abs_mul,abs_inv,abs_neg,abs_pow,
    abs_of_pos hx0]
  have he : x*(x^2)⁻¹=x⁻¹ := by field_simp
  rw [←mul_assoc,he]
  exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hx)).trans (hre.trans hb)

end CauchyMoments
end
