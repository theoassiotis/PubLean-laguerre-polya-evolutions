module
public import CauchyMoments.JacobiReverseBound
public import CauchyMoments.ScaledCauchyDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A uniform integrable tail envelope for the actual finite scaled intensity. -/
public section
noncomputable section
open Set Filter Topology
namespace CauchyMoments

theorem abs_cauchyScaledWronskian_le (s : ℝ) (N : ℕ) (hs : 0<s) (x : ℝ) (hx : 1≤x) :
    |cauchyScaledWronskian s N hs x|≤3*jacobiReverseBound s*jacobiReverseBound (s+1) := by
  have hA := abs_scaledPseudoJacobiRatio_le s N 1 hs (by norm_num) x hx
  have hB := abs_scaledPseudoJacobiRatio_le (s+1) N 0 (by linarith) (by norm_num) x hx
  have hDA := abs_mul_deriv_scaledPseudoJacobiRatio_le s N 1 hs (by norm_num) x hx
  have hDB := abs_mul_deriv_scaledPseudoJacobiRatio_le (s+1) N 0 (by linarith) (by norm_num) x hx
  have ha0 := jacobiReverseBound_nonneg s
  have hb0 := jacobiReverseBound_nonneg (s+1)
  let A := scaledPseudoJacobiRatio s N 1 hs x
  let B := scaledPseudoJacobiRatio (s+1) N 0 (by linarith) x
  let DA := x*deriv (scaledPseudoJacobiRatio s N 1 hs) x
  let DB := x*deriv (scaledPseudoJacobiRatio (s+1) N 0 (by linarith)) x
  have he : cauchyScaledWronskian s N hs x=A*B+(B*DA-A*DB) := by dsimp [cauchyScaledWronskian,A,B,DA,DB];ring
  rw [he]
  calc
    _ ≤ |A*B|+(|B*DA|+|A*DB|) := (abs_add_le _ _).trans (add_le_add_right (abs_sub _ _) _)
    _ ≤ jacobiReverseBound s*jacobiReverseBound (s+1)+
        (jacobiReverseBound (s+1)*jacobiReverseBound s+jacobiReverseBound s*jacobiReverseBound (s+1)) := by
      simp only [abs_mul]
      gcongr
    _ = _ := by ring

/-- The bound holds for every size, with constants supplied internally from
the actual norm prefactor and actual polynomial coefficients. -/
theorem exists_scaled_cauchyDensity_tail_bound (s : ℝ) (hs : 0<s) :
    ∃ C : ℝ,0≤C ∧ ∀N : ℕ,∀x : ℝ,1≤x→
      ((N+1:ℕ):ℝ)*pseudoJacobiKernelDensity s (N+1) hs (((N+1:ℕ):ℝ)*x)≤C*x^(-2*s-2) := by
  obtain ⟨b,hb⟩ := (tendsto_cauchyDensityScaleConstant s hs).bddAbove_range
  let B := max b 0
  have hB : 0≤B := le_max_right _ _
  have hcb (N : ℕ) : cauchyDensityScaleConstant s N hs≤B :=
    (hb (mem_range_self N)).trans (le_max_left _ _)
  let W := 3*jacobiReverseBound s*jacobiReverseBound (s+1)
  have hW : 0≤W := mul_nonneg (mul_nonneg (by norm_num) (jacobiReverseBound_nonneg _)) (jacobiReverseBound_nonneg _)
  refine ⟨B*W,mul_nonneg hB hW,?_⟩
  intro N x hx
  have hx0 : 0<x := by linarith
  have hc : 0≤cauchyDensityScaleConstant s N hs := by
    unfold cauchyDensityScaleConstant
    exact div_nonneg (Real.rpow_nonneg (by positivity) _) (pseudoJacobiNorm_pos _ _ _).le
  have hw0 : 0≤cauchyScalingWeight s N x := by unfold cauchyScalingWeight;positivity
  have hw1 : cauchyScalingWeight s N x≤1 := by
    unfold cauchyScalingWeight
    apply Real.rpow_le_one_of_one_le_of_nonpos
    · have hp : 0≤((((N+1:ℕ):ℝ)*x)^2)⁻¹ := by positivity
      linarith
    · have hN : (0:ℝ)≤((N+1:ℕ):ℝ) := by positivity
      linarith
  rw [scaledCauchyDensity_eq_factors s N hs x hx0]
  calc
    _ ≤ cauchyDensityScaleConstant s N hs*x^(-2*s-2)*cauchyScalingWeight s N x*|cauchyScaledWronskian s N hs x| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    _ ≤ B*x^(-2*s-2)*1*W := by
      gcongr
      · exact hcb N
      · exact abs_cauchyScaledWronskian_le s N hs x hx
    _ = _ := by ring

end CauchyMoments
end
