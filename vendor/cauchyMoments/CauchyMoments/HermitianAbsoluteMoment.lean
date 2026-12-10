module
public import CauchyMoments.HermitianMatrixMoment
public import CauchyMoments.CauchyAbsoluteMomentIntegrability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The actual matrix absolute-power trace and its finite-density moment bridge. -/
public section
noncomputable section
open Matrix MeasureTheory Set
namespace CauchyMoments

/-- The literal functional-calculus trace Tr|H|^y. -/
@[expose] def hermitianAbsolutePowerTrace {N : ℕ} (y : ℝ) (H : HermitianMatrix N) : ℝ :=
  (Matrix.trace (cfc (fun t : ℝ => |t|^y) (H:Matrix (Fin N) (Fin N) ℂ))).re

theorem hermitianAbsolutePowerTrace_eq_complex {N : ℕ} (y : ℝ) (H : HermitianMatrix N) :
    hermitianAbsolutePowerTrace y H=(Matrix.trace (hermitianComplexCFC
      (H:Matrix (Fin N) (Fin N) ℂ) H.isHermitian (fun t : ℝ => ((|t|^y:ℝ):ℂ)))).re := by
  rw [hermitianComplexCFC_ofReal];rfl

theorem continuous_hermitianAbsolutePowerTrace (N : ℕ) (y : ℝ) (hy : 0≤y) :
    Continuous (@hermitianAbsolutePowerTrace N y) := by
  have he : @hermitianAbsolutePowerTrace N y=(fun H : HermitianMatrix N =>
      (Matrix.trace (hermitianComplexCFC (H:Matrix (Fin N) (Fin N) ℂ) H.isHermitian
        (fun t : ℝ => ((|t|^y:ℝ):ℂ)))).re) := funext (hermitianAbsolutePowerTrace_eq_complex y)
  rw [he]
  exact Complex.continuous_re.comp (continuous_trace_hermitianComplexCFC N _
    (Complex.continuous_ofReal.comp (continuous_abs_rpow y hy)))

theorem hermitianAbsolutePowerTrace_diagonal {N : ℕ} (y : ℝ) (x : Fin N→ℝ) :
    hermitianAbsolutePowerTrace y (hermitianDiagonal x)=∑i : Fin N,|x i|^y := by
  rw [hermitianAbsolutePowerTrace_eq_complex,trace_hermitianComplexCFC_diagonal]
  simp

theorem hermitianClassFunction_absolutePowerTrace (N : ℕ) (y : ℝ) :
    HermitianClassFunction (@hermitianAbsolutePowerTrace N y) := by
  intro U H
  simp_rw [hermitianAbsolutePowerTrace_eq_complex]
  rw [trace_hermitianComplexCFC_eq_of_charpoly_eq _ _ _ _ (charpoly_hermitianConjugate U H)]

theorem integrable_hermitianAbsolutePowerTrace (s y : ℝ) (N : ℕ) (hs : 1/2<s)
    (hy : 0<y) (hys : y<2*s+1) :
    Integrable (hermitianAbsolutePowerTrace y) (hermitianCauchyMeasure s N (by linarith)) := by
  have hs0 : 0<s := by linarith
  apply (integrable_hermitianCauchyMeasure_class_iff s N hs0 _
    (continuous_hermitianAbsolutePowerTrace N y hy.le).measurable
    (hermitianClassFunction_absolutePowerTrace N y)).mpr
  rw [integrable_cauchyEigenvalueMeasure_iff]
  simp only [hermitianAbsolutePowerTrace_diagonal,smul_eq_mul]
  convert integrable_statistic_cauchyEigenvalueDensity s N hs0
    (fun x : ℝ => |x|^y) (integrable_absPower_pair s y N hs hy hys) using 1
  funext x;ring

/-- Actual expectation under the determinant-density Hermitian Cauchy probability measure. -/
@[expose] def hermitianAbsoluteMoment (s y : ℝ) (N : ℕ) (hs : 0<s) : ℝ :=
  ∫H : HermitianMatrix N,hermitianAbsolutePowerTrace y H ∂hermitianCauchyMeasure s N hs

theorem hermitianAbsoluteMoment_eq_density (s y : ℝ) (N : ℕ) (hs : 1/2<s)
    (hy : 0<y) (hys : y<2*s+1) :
    hermitianAbsoluteMoment s y N (by linarith)=
      ∫x : ℝ,|x|^y*pseudoJacobiKernelDensity s N (by linarith) x := by
  have hs0 : 0<s := by linarith
  unfold hermitianAbsoluteMoment
  rw [integral_hermitianCauchyMeasure_class s N hs0 _
    (continuous_hermitianAbsolutePowerTrace N y hy.le).measurable
    (hermitianClassFunction_absolutePowerTrace N y),integral_cauchyEigenvalueMeasure]
  simp only [hermitianAbsolutePowerTrace_diagonal,smul_eq_mul]
  convert integral_statistic_cauchyEigenvalueDensity s N hs0
    (fun x : ℝ => |x|^y) (integrable_absPower_pair s y N hs hy hys) using 1
  congr 1;funext x;ring

theorem hermitianAbsoluteMoment_eq_twice (s y : ℝ) (N : ℕ) (hs : 1/2<s)
    (hy : 0<y) (hys : y<2*s+1) :
    hermitianAbsoluteMoment s y N (by linarith)=
      2*(∫x : ℝ in Ioi 0,x^y*pseudoJacobiKernelDensity s N (by linarith) x) := by
  rw [hermitianAbsoluteMoment_eq_density s y N hs hy hys]
  have hi := integrable_absMoment s y N hs hy hys
  rw [←intervalIntegral.integral_Iic_add_Ioi hi.integrableOn hi.integrableOn]
  have he : (∫x : ℝ in Iic 0,|x|^y*pseudoJacobiKernelDensity s N (by linarith) x)=
      ∫x : ℝ in Ioi 0,|x|^y*pseudoJacobiKernelDensity s N (by linarith) x := by
    have hc := integral_comp_neg_Ioi 0 (fun x : ℝ => |x|^y*pseudoJacobiKernelDensity s N (by linarith) x)
    simp only [neg_zero] at hc
    rw [←hc]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x _
    simp only [abs_neg,pseudoJacobiKernelDensity_neg]
  rw [he]
  have he' : (∫x : ℝ in Ioi 0,|x|^y*pseudoJacobiKernelDensity s N (by linarith) x)=
      ∫x : ℝ in Ioi 0,x^y*pseudoJacobiKernelDensity s N (by linarith) x :=
    setIntegral_congr_fun measurableSet_Ioi (fun x hx => by rw [abs_of_pos hx])
  rw [he'];ring

/-- The exact finite-N equality in source equation(46). -/
theorem scaledCauchyMoment_eq_matrixMoment (s y : ℝ) (N : ℕ) (hs : 1/2<s)
    (hN : 0<N) (hy : 0<y) (hys : y<2*s+1) :
    (∫x : ℝ in Ioi 0,x^y*((N:ℝ)*pseudoJacobiKernelDensity s N (by linarith) ((N:ℝ)*x)))=
      hermitianAbsoluteMoment s y N (by linarith)/(2*(N:ℝ)^y) := by
  have hn : (0:ℝ)<N := Nat.cast_pos.mpr hN
  have hnyp : (N:ℝ)^y≠0 := (Real.rpow_pos_of_pos hn _).ne'
  have hi := integral_comp_mul_left_Ioi (fun x : ℝ => x^y*pseudoJacobiKernelDensity s N (by linarith) x) 0 hn
  simp only [mul_zero,smul_eq_mul] at hi
  have he' : (∫x : ℝ in Ioi 0,((N:ℝ)*x)^y*pseudoJacobiKernelDensity s N (by linarith) ((N:ℝ)*x))=
      (N:ℝ)^y*(∫x : ℝ in Ioi 0,x^y*pseudoJacobiKernelDensity s N (by linarith) ((N:ℝ)*x)) := by
    calc
      _ = ∫x : ℝ in Ioi 0,(N:ℝ)^y*(x^y*pseudoJacobiKernelDensity s N (by linarith) ((N:ℝ)*x)) :=
        setIntegral_congr_fun measurableSet_Ioi (fun x hx => by rw [Real.mul_rpow hn.le hx.le];ring)
      _ = _ := integral_const_mul _ _
  rw [he'] at hi
  have hscale : (∫x : ℝ in Ioi 0,x^y*((N:ℝ)*pseudoJacobiKernelDensity s N (by linarith) ((N:ℝ)*x)))=
      (N:ℝ)*(∫x : ℝ in Ioi 0,x^y*pseudoJacobiKernelDensity s N (by linarith) ((N:ℝ)*x)) := by
    rw [←integral_const_mul]
    congr 1;funext x;ring
  rw [hscale,hermitianAbsoluteMoment_eq_twice s y N hs hy hys]
  field_simp at hi ⊢
  nlinarith

end CauchyMoments
end
