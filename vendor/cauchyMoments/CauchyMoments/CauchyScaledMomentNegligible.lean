module
public import CauchyMoments.HermitianAbsoluteMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Negligibility of actual scaled moments, including exponents at or below one. -/
public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace CauchyMoments

@[expose] def scaledCauchyMoment (s y : ℝ) (N : ℕ) (hs : 0<s) : ℝ :=
  ∫x : ℝ in Ioi 0,x^y*((N:ℝ)*pseudoJacobiKernelDensity s N hs ((N:ℝ)*x))

theorem scaledCauchyMoment_nonneg (s y : ℝ) (N : ℕ) (hs : 0<s) :
    0≤scaledCauchyMoment s y N hs := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
  exact mul_nonneg (Real.rpow_nonneg hx.le _) (mul_nonneg (Nat.cast_nonneg _)
    (pseudoJacobiKernelDensity_nonneg _ _ _ _))

theorem integrableOn_scaledCauchyMoment (s y : ℝ) (N : ℕ) (hs : 1/2<s)
    (hN : 0<N) (hy : 0<y) (hys : y<2*s+1) :
    IntegrableOn (fun x : ℝ => x^y*((N:ℝ)*pseudoJacobiKernelDensity s N (by linarith) ((N:ℝ)*x))) (Ioi 0) := by
  have hn : (0:ℝ)<N := Nat.cast_pos.mpr hN
  have hi := (integrable_absMoment s y N hs hy hys).comp_mul_left' hn.ne'
  have hconst := (hi.const_mul ((N:ℝ)/(N:ℝ)^y)).integrableOn (s:=Ioi 0)
  apply hconst.congr_fun _ measurableSet_Ioi
  intro x hx
  dsimp only
  rw [abs_mul,abs_of_pos hn,abs_of_pos hx,Real.mul_rpow hn.le hx.le]
  field_simp

private theorem density_half_mass (s : ℝ) (N : ℕ) (hs : 0<s) :
    (∫x : ℝ in Ioi 0,pseudoJacobiKernelDensity s N hs x)=(N:ℝ)/2 := by
  have hi := integrable_pseudoJacobiKernelDensity s N hs
  have he := integral_pseudoJacobiKernelDensity s N hs
  rw [←intervalIntegral.integral_Iic_add_Ioi hi.integrableOn hi.integrableOn] at he
  have hc := integral_comp_neg_Ioi 0 (pseudoJacobiKernelDensity s N hs)
  simp only [neg_zero,pseudoJacobiKernelDensity_neg] at hc
  rw [←hc] at he
  linarith

theorem integral_scaledCauchyDensity (s : ℝ) (N : ℕ) (hs : 0<s) (hN : 0<N) :
    (∫x : ℝ in Ioi 0,(N:ℝ)*pseudoJacobiKernelDensity s N hs ((N:ℝ)*x))=(N:ℝ)/2 := by
  have hn : (0:ℝ)<N := Nat.cast_pos.mpr hN
  rw [integral_const_mul,integral_comp_mul_left_Ioi _ 0 hn,mul_zero,smul_eq_mul,
    ←mul_assoc,mul_inv_cancel₀ hn.ne',one_mul,density_half_mass]

theorem integrableOn_scaledCauchyDensity (s : ℝ) (N : ℕ) (hs : 0<s) (hN : 0<N) :
    IntegrableOn (fun x : ℝ => (N:ℝ)*pseudoJacobiKernelDensity s N hs ((N:ℝ)*x)) (Ioi 0) :=
  ((integrable_pseudoJacobiKernelDensity s N hs).comp_mul_left' (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN))).const_mul _ |>.integrableOn

/-- A higher convergent moment controls every smaller positive scaled moment. -/
theorem scaledCauchyMoment_le_mass_add (s y z : ℝ) (N : ℕ) (hs : 1/2<s)
    (hN : 0<N) (hy : 0<y) (hyz : y≤z) (hzs : z<2*s+1) :
    scaledCauchyMoment s y N (by linarith)≤(N:ℝ)/2+scaledCauchyMoment s z N (by linarith) := by
  have hzs0 : 0<z := hy.trans_le hyz
  have hyint := integrableOn_scaledCauchyMoment s y N hs hN hy (hyz.trans_lt hzs)
  have hzint := integrableOn_scaledCauchyMoment s z N hs hN hzs0 hzs
  have hmass := integrableOn_scaledCauchyDensity s N (by linarith) hN
  unfold scaledCauchyMoment
  rw [←integral_scaledCauchyDensity s N (by linarith) hN,←integral_add hmass hzint]
  apply integral_mono_ae hyint (hmass.add hzint)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
  have h := mul_le_mul_of_nonneg_right (rpow_le_one_add_rpow x y z hx.le hy.le hyz)
    (mul_nonneg (Nat.cast_nonneg N) (pseudoJacobiKernelDensity_nonneg s N (by linarith) ((N:ℝ)*x)))
  simpa only [Pi.add_apply,add_mul,one_mul] using h

/-- Equation(47) at the level of actual scaled positive-half-line intensities. -/
theorem tendsto_scaledCauchyMoment_div_sq (s y : ℝ) (hs : 1/2<s)
    (hy : 0<y) (hys : y<2*s+1) :
    Tendsto (fun N : ℕ => scaledCauchyMoment s y N (by linarith)/(N:ℝ)^2) atTop (𝓝 0) := by
  let z := (max y 1+(2*s+1))/2
  have hz : 1<z := by dsimp [z];linarith [le_max_right y 1,max_lt hys (by linarith : (1:ℝ)<2*s+1)]
  have hyz : y<z := by dsimp [z];linarith [le_max_left y 1,max_lt hys (by linarith : (1:ℝ)<2*s+1)]
  have hzs : z<2*s+1 := by dsimp [z];linarith [max_lt hys (by linarith : (1:ℝ)<2*s+1)]
  have hzlim := tendsto_scaledCauchyMoment s z hs hz hzs
  have hn : Tendsto (fun N : ℕ => 1/(N:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hupper := ((hn.div_const 2).add (hzlim.mul (hn.pow 2)))
  simp only [zero_div,zero_pow (by omega : 2≠0),mul_zero,add_zero] at hupper
  apply squeeze_zero' _ _ hupper
  · exact Eventually.of_forall (fun N => div_nonneg (scaledCauchyMoment_nonneg _ _ _ _) (sq_nonneg _))
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    have hn0 : (0:ℝ)<N := Nat.cast_pos.mpr hN
    have h := div_le_div_of_nonneg_right
      (scaledCauchyMoment_le_mass_add s y z N hs hN hy hyz.le hzs) (sq_nonneg (N:ℝ))
    convert h using 1
    unfold scaledCauchyMoment
    field_simp

end CauchyMoments
end
