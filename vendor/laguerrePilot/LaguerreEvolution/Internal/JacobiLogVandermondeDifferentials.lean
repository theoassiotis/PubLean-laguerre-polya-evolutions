module

public import LaguerreEvolution.Internal.JacobiSmoothLogVandermonde
public import LaguerreEvolution.Internal.VectorItoDerivatives
import Mathlib.Tactic

/-! Actual first and second Fréchet differentials and coordinate formulas
for the literal global C² pair-log Vandermonde test. -/

public section

open Set Filter
open scoped NNReal BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma jacobiSmoothLogVandermonde_hasFDerivAt (n : ℕ) (δ : ℝ) (hδ : 0 < δ) (z : Fin n → ℝ) :
    HasFDerivAt (jacobiSmoothLogVandermonde n δ)
      ((1/2 : ℝ) • ∑ i,∑ j ∈ Finset.univ.erase i,
        deriv (jacobiSmoothLogGap δ) (z i-z j) •
          ((ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)-ContinuousLinearMap.proj j)) z := by
  have hp (x : ℝ) : HasDerivAt (jacobiSmoothLogGap δ) (deriv (jacobiSmoothLogGap δ) x) x :=
    ((jacobiSmoothLogGap_contDiff δ hδ).differentiable (by norm_num) x).hasDerivAt
  have hterm (i j : Fin n) : HasFDerivAt (fun w : Fin n → ℝ => jacobiSmoothLogGap δ (w i-w j))
      (deriv (jacobiSmoothLogGap δ) (z i-z j) •
        ((ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)-ContinuousLinearMap.proj j)) z := by
    simpa only [Function.comp_def] using (hp (z i-z j)).comp_hasFDerivAt z
      (((ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)-ContinuousLinearMap.proj j).hasFDerivAt)
  have h := (HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n))) (fun i _hi =>
    HasFDerivAt.fun_sum (u := Finset.univ.erase i) (fun j _hj => hterm i j))).const_smul (1/2 : ℝ)
  have hf : jacobiSmoothLogVandermonde n δ=
      fun w => (1/2)*∑ i,∑ j ∈ Finset.univ.erase i,jacobiSmoothLogGap δ (w i-w j) := by
    funext w
    rfl
  rw [hf]
  simpa only [Pi.smul_def,smul_eq_mul] using h
set_option backward.isDefEq.respectTransparency false in
lemma jacobiSmoothLogVandermonde_fderiv_hasFDerivAt (n : ℕ) (δ : ℝ) (hδ : 0 < δ) (z : Fin n → ℝ) :
    HasFDerivAt (fderiv ℝ (jacobiSmoothLogVandermonde n δ))
      ((1/2 : ℝ) • ∑ i,∑ j ∈ Finset.univ.erase i,
        ((iteratedDeriv 2 (jacobiSmoothLogGap δ) (z i-z j)) •
          ((ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)-ContinuousLinearMap.proj j)).smulRight
          ((ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)-ContinuousLinearMap.proj j)) z := by
  have hp (x : ℝ) : HasDerivAt (deriv (jacobiSmoothLogGap δ))
      (iteratedDeriv 2 (jacobiSmoothLogGap δ) x) x := by
    rw [show (2 : ℕ)=1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one]
    exact ((jacobiSmoothLogGap_contDiff δ hδ).differentiable_deriv_two x).hasDerivAt
  have hterm (i j : Fin n) : HasFDerivAt (fun w : Fin n → ℝ =>
      deriv (jacobiSmoothLogGap δ) (w i-w j) •
        ((ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)-ContinuousLinearMap.proj j))
      (((iteratedDeriv 2 (jacobiSmoothLogGap δ) (z i-z j)) •
        ((ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)-ContinuousLinearMap.proj j)).smulRight
        ((ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)-ContinuousLinearMap.proj j)) z := by
    have h := ((hp (z i-z j)).comp_hasFDerivAt z
      (((ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)-ContinuousLinearMap.proj j).hasFDerivAt)).smul_const
      ((ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)-ContinuousLinearMap.proj j)
    simpa only [Function.comp_def,sub_apply,ContinuousLinearMap.proj_apply] using h
  have h := (HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n))) (fun i _hi =>
    HasFDerivAt.fun_sum (u := Finset.univ.erase i) (fun j _hj => hterm i j))).const_smul (1/2 : ℝ)
  have hf : fderiv ℝ (jacobiSmoothLogVandermonde n δ)=fun w =>
      (1/2 : ℝ) • ∑ i,∑ j ∈ Finset.univ.erase i,
        deriv (jacobiSmoothLogGap δ) (w i-w j) •
          ((ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)-ContinuousLinearMap.proj j) := by
    funext w
    exact (jacobiSmoothLogVandermonde_hasFDerivAt n δ hδ w).fderiv
  rw [hf]
  simpa only [Pi.smul_def] using h
lemma jacobiSmoothLogVandermonde_vectorPartial_formula (n : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (z : Fin n → ℝ) (k : Fin n) :
    vectorPartial (jacobiSmoothLogVandermonde n δ) k z=
      (1/2)*∑ i,∑ j ∈ Finset.univ.erase i,deriv (jacobiSmoothLogGap δ) (z i-z j)*
        ((Pi.single k (1 : ℝ) : Fin n → ℝ) i-(Pi.single k (1 : ℝ) : Fin n → ℝ) j) := by
  unfold vectorPartial
  rw [(jacobiSmoothLogVandermonde_hasFDerivAt n δ hδ z).fderiv]
  simp only [smul_apply,sum_apply,
    sub_apply,ContinuousLinearMap.proj_apply,smul_eq_mul]
lemma jacobiSmoothLogVandermonde_vectorSecondPartial_diag_formula (n : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (z : Fin n → ℝ) (k : Fin n) :
    vectorSecondPartial (jacobiSmoothLogVandermonde n δ) k k z=
      (1/2)*∑ i,∑ j ∈ Finset.univ.erase i,iteratedDeriv 2 (jacobiSmoothLogGap δ) (z i-z j)*
        ((Pi.single k (1 : ℝ) : Fin n → ℝ) i-(Pi.single k (1 : ℝ) : Fin n → ℝ) j)^2 := by
  unfold vectorSecondPartial
  rw [(jacobiSmoothLogVandermonde_fderiv_hasFDerivAt n δ hδ z).fderiv]
  simp only [smul_apply,sum_apply,ContinuousLinearMap.smulRight_apply,
    sub_apply,ContinuousLinearMap.proj_apply,smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _hi
  apply Finset.sum_congr rfl
  intro j _hj
  ring

end LaguerreGeneral.Internal
