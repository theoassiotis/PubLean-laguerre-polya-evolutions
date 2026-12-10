module
public import CauchyMoments.CauchyScaledMomentNegligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring



public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace CauchyMoments

/-- Equation(46) for the actual Hermitian Cauchy matrix expectation. The
spectral transport, exact factor2, scaling and domination are proved internally. -/
theorem proposition6_3_46 (s y : ℝ) (hs : 1/2<s) (hy : 1<y) (hys : y<2*s+1) :
    Tendsto (fun N : ℕ =>
      (∫H : HermitianMatrix N,hermitianAbsolutePowerTrace y H
        ∂hermitianCauchyMeasure s N (by linarith))/(2*(N:ℝ)^y)) atTop
      (𝓝 (∫x : ℝ in Ioi 0,x^y*limitingCauchyBesselDensity s x)) := by
  apply (tendsto_scaledCauchyMoment s y hs hy hys).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  exact scaledCauchyMoment_eq_matrixMoment s y N hs hN (by linarith) hys

/-- Equation(47) on the full source range0<y<2s+1, including y≤1.
The matrix integral is the literal functional-calculus trace expectation. -/
theorem proposition6_3_47 (s y : ℝ) (hs : 1/2<s) (hy : 0<y) (hys : y<2*s+1) :
    Tendsto (fun N : ℕ =>
      (∫H : HermitianMatrix N,hermitianAbsolutePowerTrace y H
        ∂hermitianCauchyMeasure s N (by linarith))/(N:ℝ)^(y+2)) atTop (𝓝 0) := by
  have ht := (tendsto_scaledCauchyMoment_div_sq s y hs hy hys).const_mul 2
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  have hn : (0:ℝ)<N := Nat.cast_pos.mpr hN
  have he := scaledCauchyMoment_eq_matrixMoment s y N hs hN hy hys
  change scaledCauchyMoment s y N _=hermitianAbsoluteMoment s y N _/(2*(N:ℝ)^y) at he
  rw [he,Real.rpow_add hn,Real.rpow_two]
  unfold hermitianAbsoluteMoment
  ring

/-- Both assertions of source Proposition6.3 with their distinct exponent strips. -/
theorem proposition6_3 (s : ℝ) (hs : 1/2<s) :
    (∀ y : ℝ,1<y→y<2*s+1→
      Tendsto (fun N : ℕ => hermitianAbsoluteMoment s y N (by linarith)/(2*(N:ℝ)^y)) atTop
        (𝓝 (∫x : ℝ in Ioi 0,x^y*limitingCauchyBesselDensity s x))) ∧
    (∀ y : ℝ,0<y→y<2*s+1→
      Tendsto (fun N : ℕ => hermitianAbsoluteMoment s y N (by linarith)/(N:ℝ)^(y+2)) atTop (𝓝 0)) :=
  ⟨fun y hy hys => proposition6_3_46 s y hs hy hys,
    fun y hy hys => proposition6_3_47 s y hs hy hys⟩

end CauchyMoments
end
