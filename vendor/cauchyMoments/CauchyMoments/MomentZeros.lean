module
public import CauchyMoments.HahnZeros
public import CauchyMoments.HermitianMatrixMoment
public import CauchyMoments.AllParameterConsequences
public import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Zeros of the entire normalized actual matrix moment

The literal continuous-Hahn identification and proved real-rootedness place
all zeros of the canonical moment polynomial on Re(k)=-1. This polynomial
is the entire continuation of the actual Gamma-normalized matrix trace
expectation, with degree N-1 and the source reflection. Equality with the
raw integral is retained only on the original convergence strip. Positive
matrix size is essential: the size-zero moment is identically zero.
-/

public section
noncomputable section
open Polynomial
namespace CauchyMoments

theorem pseudoJacobiWholeLineMomentPolynomial_root_re (s : ℝ) (N : ℕ) (hs : 0<s)
    (hN : 0<N) (k : ℂ) (hk : (pseudoJacobiWholeLineMomentPolynomial s N hs).eval k=0) :
    k.re=-1 := by
  cases N with
  | zero => omega
  | succ n =>
    rw [pseudoJacobiWholeLineMomentPolynomial_eq_continuousHahn_of_pos,
      eval_mul,eval_C,eval_comp] at hk
    have hc : 0<s*(2*s+((n+1:ℕ):ℝ))/
        (2*Real.sqrt Real.pi*Real.Gamma (s+((n+1:ℕ):ℝ)+1/2)) := by
      apply div_pos
      · positivity
      · exact mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr Real.pi_pos))
          (Real.Gamma_pos_of_pos (by positivity))
    have hphase : Complex.I^n*Complex.ofReal (s*(2*s+((n+1:ℕ):ℝ))/
        (2*Real.sqrt Real.pi*Real.Gamma (s+((n+1:ℕ):ℝ)+1/2)))≠0 :=
      mul_ne_zero (pow_ne_zero n Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hc.ne')
    have hroot : (continuousHahn s hs n).eval (-Complex.I*(k+1))=0 := by
      simpa only [eval_mul,eval_C,eval_add,eval_X,eval_one] using
        (mul_eq_zero.mp hk).resolve_left hphase
    have hh := continuousHahn_root_im_eq_zero s hs n (-Complex.I*(k+1)) hroot
    simp only [Complex.mul_im,Complex.neg_im,Complex.I_re,Complex.I_im,
      Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,zero_mul,
      neg_mul,one_mul,zero_add] at hh
    linarith only [hh]

theorem pseudoJacobiWholeLineMomentPolynomial_ne_zero_of_pos (s : ℝ) (N : ℕ)
    (hs : 0<s) (hN : 0<N) : pseudoJacobiWholeLineMomentPolynomial s N hs≠0 := by
  intro hz
  have hline := pseudoJacobiWholeLineMomentPolynomial_root_re s N hs hN 0
    (by rw [hz,eval_zero])
  norm_num at hline

theorem normalized_hermitianCauchyMoment (s : ℝ) (N : ℕ) (hs : 0<s) (hN : 0<N)
    (k : ℂ) (hk : -1/2<k.re) (hsk : k.re<s-1/2) :
    hermitianCauchyMoment s N hs k hk hsk /
      (Complex.Gamma (k+1/2)*Complex.Gamma ((s:ℂ)-k-1/2))=
      (pseudoJacobiWholeLineMomentPolynomial s N hs).eval k := by
  rw [hermitianCauchyMoment_eq_eigenvalueMoment]
  exact normalized_cauchyEigenvalueMoment s N hs hN k hk hsk

/-- The actual normalized matrix trace expectation has an entire polynomial
continuation, with the source reflection and vertical zero-location claims. -/
theorem exists_entire_normalized_hermitianCauchyMoment (s : ℝ) (N : ℕ)
    (hs : 0<s) (hN : 0<N) :
    ∃ q : ℂ[X],q.natDegree=N-1 ∧
      AnalyticOnNhd ℂ (fun k : ℂ => q.eval k) Set.univ ∧
      (∀ k : ℂ,q.eval (-k-2)=(-1:ℂ)^(N-1)*q.eval k) ∧
      (∀ k : ℂ,q.eval k=0 → k.re=-1) ∧
      ∀ (k : ℂ) (hk : -1/2<k.re) (hsk : k.re<s-1/2),
        hermitianCauchyMoment s N hs k hk hsk /
          (Complex.Gamma (k+1/2)*Complex.Gamma ((s:ℂ)-k-1/2))=q.eval k := by
  refine ⟨pseudoJacobiWholeLineMomentPolynomial s N hs,
    natDegree_pseudoJacobiWholeLineMomentPolynomial_of_pos s N hs hN,?_,?_,?_,?_⟩
  · exact AnalyticOnNhd.eval_polynomial _
  · exact pseudoJacobiWholeLineMomentPolynomial_eval_reflection_of_pos s N hs hN
  · exact pseudoJacobiWholeLineMomentPolynomial_root_re s N hs hN
  · exact normalized_hermitianCauchyMoment s N hs hN

/-- In the original convergence strip the actual matrix moment never
vanishes; all zeros of its normalized continuation lie strictly to its left. -/
theorem hermitianCauchyMoment_ne_zero (s : ℝ) (N : ℕ) (hs : 0<s) (hN : 0<N)
    (k : ℂ) (hk : -1/2<k.re) (hsk : k.re<s-1/2) :
    hermitianCauchyMoment s N hs k hk hsk≠0 := by
  intro hz
  have hn := normalized_hermitianCauchyMoment s N hs hN k hk hsk
  rw [hz,zero_div] at hn
  have hline := pseudoJacobiWholeLineMomentPolynomial_root_re s N hs hN k hn.symm
  linarith only [hk,hline]

end CauchyMoments
end
