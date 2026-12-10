module

public import LaguerreEvolution.Internal.JacobiItoCoefficients
import Mathlib.Tactic

/-! Actual C² Itô drift equals the OLD source Jacobi generator on the cube, with no polynomial or separation restriction. -/

public section

open Set
open scoped BigOperators

namespace LaguerreGeneral.Internal

lemma jacobi_C2_ito_drift (n : ℕ) (a b θ : ℝ) (f : (Fin n → ℝ) → ℝ)
    (hf : ContDiff ℝ 2 f) (z : Fin n → ℝ) (hz : z ∈ Icc (0 : Fin n → ℝ) 1) :
    (∑ i, vectorPartial f i z * jacobiItoDrift n a b θ z i) +
      (1/2 : ℝ)*(∑ i,vectorSecondPartial f i i z * jacobiItoDiffusion (z i)^2)=
      jacobiGeneratorExpr n a b θ f z := by
  have hp (i : Fin n) : partialExpr n i f=vectorPartial f i := by
    funext x
    exact partialExpr_eq_fderiv_single n f x
      (hf.differentiable (by norm_num)).differentiableAt i
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hdp (i : Fin n) : ContDiff ℝ 1 (vectorPartial f i) := hd.clm_apply contDiff_const
  have hpp (i : Fin n) : partialExpr n i (partialExpr n i f) z=vectorSecondPartial f i i z := by
    rw [hp,vectorSecondPartial_eq_iterated n f hf]
    exact partialExpr_eq_fderiv_single n _ z
      ((hdp i).differentiable (by norm_num)).differentiableAt i
  have hs (i : Fin n) : jacobiItoDiffusion (z i)^2=4*z i*(1-z i) :=
    jacobiItoDiffusion_sq (z i) ⟨hz.1 i,hz.2 i⟩
  simp only [jacobiGeneratorExpr,hpp]
  simp only [hp,jacobiItoDrift,hs,Finset.mul_sum]
  rw [add_comm]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring
end LaguerreGeneral.Internal
