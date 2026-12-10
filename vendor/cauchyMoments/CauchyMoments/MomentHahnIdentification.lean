/- Hahn identification of actual eigenvalue moments in the initial source range. -/
module
public import CauchyMoments.NormalizedMomentRecurrence
public import CauchyMoments.EigenvalueMomentReal
public import CauchyMoments.HahnIdentification
public import CauchyMoments.HahnComplex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-!
# Hahn identification and the second initial moment

For real s>3 the actual normalized moment polynomial satisfies the proved
source recurrence and is identified by its actual initial value with the
terminating continuous-Hahn polynomial. The prefactor is the nonsingular
Gamma expression obtained by positive-argument Gamma recurrence. The full
complex convergence strip is covered by the fixed polynomial identity.
Evaluating the proved global polynomial recurrence at zero gives the second
initial moment, without evaluating the raw moment at an invalid negative
argument. Extension to every s>0 and the Hermitian spectral bridge remain
separate obligations.
-/

public section
noncomputable section
open Polynomial MeasureTheory
namespace CauchyMoments

theorem hahnScale_eq_nat_mul_ascPochhammer (s : ℝ) (hs : 0<s) (n : ℕ) :
    hahnScale s hs n = ((n:ℝ)+1)*(ascPochhammer ℝ n).eval (s+3/2) := by
  have hp : (ascPochhammer ℝ n).eval 2 = ((n:ℝ)+1)*(n.factorial:ℝ) := by
    have h := ascPochhammer_eval_succ ℝ n 1
    simpa only [Nat.cast_one, one_mul, one_add_one_eq_two, ascPochhammer_eval_one, add_comm] using h
  unfold hahnScale
  rw [hp]
  have hf : (n.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp

theorem Real_Gamma_add_nat_of_pos (z : ℝ) (hz : 0<z) (n : ℕ) :
    Real.Gamma (z+(n:ℝ)) = (ascPochhammer ℝ n).eval z*Real.Gamma z := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, ofReal_ascPochhammer_eval]
  simp only [←Complex.Gamma_ofReal, Complex.ofReal_add, Complex.ofReal_natCast]
  exact Gamma_add_nat_of_re_pos (z:ℂ) (by simpa using hz) n

/-- The nonsingular source prefactor, obtained from the actual initial value
and the finite Hahn scale. No Gamma quotient at a pole is used. -/
theorem moment_hahn_prefactor_eq (s : ℝ) (hs : 0<s) (hhalf : 1/2<s) (n : ℕ) :
    (2*s*((n:ℝ)+1)*(2*s+((n:ℝ)+1))/((2*s-1)*(2*s+1))) /
      (realMomentGammaFactor s 0*hahnScale s hs n) =
      s*(2*s+((n:ℝ)+1)) /
        (2*Real.sqrt Real.pi*Real.Gamma (s+((n:ℝ)+1)+1/2)) := by
  have hg1 : Real.Gamma (s+1/2) = (s-1/2)*Real.Gamma (s-1/2) := by
    rw [show s+1/2=(s-1/2)+1 by ring]
    exact Real.Gamma_add_one (show s-1/2≠0 by linarith)
  have hg2 : Real.Gamma (s+3/2) = (s+1/2)*((s-1/2)*Real.Gamma (s-1/2)) := by
    rw [show s+3/2=(s+1/2)+1 by ring,
      Real.Gamma_add_one (show s+1/2≠0 by linarith), hg1]
  have hgn : Real.Gamma (s+((n:ℝ)+1)+1/2) =
      (ascPochhammer ℝ n).eval (s+3/2)*((s+1/2)*((s-1/2)*Real.Gamma (s-1/2))) := by
    rw [show s+((n:ℝ)+1)+1/2=(s+3/2)+(n:ℝ) by ring,
      Real_Gamma_add_nat_of_pos (s+3/2) (by linarith) n, hg2]
  rw [realMomentGammaFactor, zero_add, sub_zero, Real.Gamma_one_half_eq,
    hahnScale_eq_nat_mul_ascPochhammer, hgn]
  have hG := (Real.Gamma_pos_of_pos (show 0<s-1/2 by linarith)).ne'
  have hP := (ascPochhammer_pos n (s+3/2) (by linarith)).ne'
  have hS := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  have hm : 2*s-1≠0 := by linarith
  have hp : 2*s+1≠0 := by linarith
  have hm' : s-1/2≠0 := by linarith
  have hp' : s+1/2≠0 := by linarith
  field_simp

theorem pseudoJacobiRealMomentPolynomial_eval_zero_div_hahnScale
    (s : ℝ) (hs : 0<s) (hhalf : 1/2<s) (n : ℕ) :
    (pseudoJacobiRealMomentPolynomial s (n+1) hs).eval 0/hahnScale s hs n =
      s*(2*s+((n:ℝ)+1)) /
        (2*Real.sqrt Real.pi*Real.Gamma (s+((n:ℝ)+1)+1/2)) := by
  have h := normalized_real_pseudoJacobiKernelMoment s (n+1) hs (by omega) 0
    (by norm_num) (by linarith)
  simp only [mul_zero, Real.rpow_zero, one_mul] at h
  rw [integral_one_add_sq_pseudoJacobiKernelDensity s (n+1) hs hhalf] at h
  rw [←h, div_div]
  simpa only [Nat.cast_add, Nat.cast_one] using moment_hahn_prefactor_eq s hs hhalf n

private theorem polynomial_map_eq_continuousHahn_of_differenceOperator
    (s : ℝ) (hs : 0<s) (n : ℕ) (p : ℝ[X])
    (hp : differenceOperator s (n+1) p=0) :
    p.map Complex.ofRealHom =
      C (Complex.I^n*Complex.ofReal (p.eval 0/hahnScale s hs n))*
        (continuousHahn s hs n).comp (C (-Complex.I)*(X+1)) := by
  have hscalar : Complex.I^n*Complex.ofReal (p.eval 0/hahnScale s hs n)*
      (Complex.I^n*Complex.ofReal (hahnScale s hs n)) =
      Complex.ofReal ((-1:ℝ)^n*p.eval 0) := by
    have hd : (Complex.ofReal (hahnScale s hs n)) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hahnScale_pos s hs n).ne'
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_neg, Complex.ofReal_one]
    field_simp
    rw [←pow_mul, Nat.mul_comm n 2, pow_mul, Complex.I_sq]
    ring
  calc
    _ = C (Complex.ofReal ((-1:ℝ)^n*p.eval 0))*(hahnSeries s hs n).map Complex.ofRealHom := by
      conv_lhs => rw [eq_C_eval_zero_mul_hahnSeries s hs n p hp]
      rw [Polynomial.map_mul, Polynomial.map_C]
      rfl
    _ = _ := by
      rw [continuousHahn_moment_variable, realHahnPolynomial, Polynomial.map_mul,
        Polynomial.map_C, ←mul_assoc, ←mul_assoc, ←C_mul, ←C_mul]
      congr 2
      simpa only [mul_assoc, Complex.ofRealHom_eq_coe] using hscalar.symm

theorem pseudoJacobiWholeLineMomentPolynomial_eq_continuousHahn
    (s : ℝ) (n : ℕ) (hs : 0<s) (hs3 : 3<s) :
    pseudoJacobiWholeLineMomentPolynomial s (n+1) hs =
      C (Complex.I^n*Complex.ofReal (s*(2*s+((n:ℝ)+1)) /
        (2*Real.sqrt Real.pi*Real.Gamma (s+((n:ℝ)+1)+1/2))))*
          (continuousHahn s hs n).comp (C (-Complex.I)*(X+1)) := by
  rw [←pseudoJacobiRealMomentPolynomial_map]
  have h := polynomial_map_eq_continuousHahn_of_differenceOperator s hs n
    (pseudoJacobiRealMomentPolynomial s (n+1) hs)
    (differenceOperator_pseudoJacobiRealMomentPolynomial_eq_zero s (n+1) hs hs3 (by omega))
  rw [pseudoJacobiRealMomentPolynomial_eval_zero_div_hahnScale s hs (by linarith) n] at h
  exact h

theorem normalized_cauchyEigenvalueMoment_eq_continuousHahn
    (s : ℝ) (n : ℕ) (hs : 0<s) (hs3 : 3<s)
    (k : ℂ) (hk : -1/2<k.re) (hsk : k.re<s-1/2) :
    cauchyEigenvalueMoment s (n+1) hs k hk hsk /
      (Complex.Gamma (k+1/2)*Complex.Gamma ((s:ℂ)-k-1/2)) =
      Complex.I^n*Complex.ofReal (s*(2*s+((n:ℝ)+1)) /
        (2*Real.sqrt Real.pi*Real.Gamma (s+((n:ℝ)+1)+1/2)))*
          (continuousHahn s hs n).eval (-Complex.I*(k+1)) := by
  rw [normalized_cauchyEigenvalueMoment s (n+1) hs (by omega),
    pseudoJacobiWholeLineMomentPolynomial_eq_continuousHahn s n hs hs3]
  simp only [eval_mul, eval_C, eval_comp, eval_add, eval_X, eval_one]

theorem cauchyEigenvalueMoment_eq_continuousHahn
    (s : ℝ) (n : ℕ) (hs : 0<s) (hs3 : 3<s)
    (k : ℂ) (hk : -1/2<k.re) (hsk : k.re<s-1/2) :
    cauchyEigenvalueMoment s (n+1) hs k hk hsk =
      Complex.I^n*Complex.ofReal (s*(2*s+((n:ℝ)+1)) /
        (2*Real.sqrt Real.pi*Real.Gamma (s+((n:ℝ)+1)+1/2)))*
          Complex.Gamma (k+1/2)*Complex.Gamma ((s:ℂ)-k-1/2)*
            (continuousHahn s hs n).eval (-Complex.I*(k+1)) := by
  have h := normalized_cauchyEigenvalueMoment_eq_continuousHahn s n hs hs3 k hk hsk
  have hd : Complex.Gamma (k+1/2)*Complex.Gamma ((s:ℂ)-k-1/2) ≠ 0 := by
    apply mul_ne_zero
    · exact Complex.Gamma_ne_zero_of_re_pos (by norm_num; linarith)
    · exact Complex.Gamma_ne_zero_of_re_pos (by norm_num; linarith)
  apply (div_eq_iff hd).mp at h
  rw [h]
  ring

private theorem realMomentGammaFactor_zero_eq (s : ℝ) (hs : 3/2<s) :
    realMomentGammaFactor s 0 = (2*s-3)*realMomentGammaFactor s 1 := by
  have ha : Real.Gamma (1+1/2) = (1/2)*Real.Gamma (1/2) := by
    rw [show (1:ℝ)+1/2=(1/2)+1 by ring]
    exact Real.Gamma_add_one (by norm_num)
  have hb : Real.Gamma (s-1/2) = (s-3/2)*Real.Gamma (s-3/2) := by
    rw [show s-1/2=(s-3/2)+1 by ring]
    exact Real.Gamma_add_one (by linarith)
  unfold realMomentGammaFactor
  rw [zero_add,sub_zero,ha,hb,show s-1-1/2=s-3/2 by ring]
  ring

theorem pseudoJacobiRealMomentPolynomial_one_relation (s : ℝ) (N : ℕ)
    (hs : 0<s) (hs3 : 3<s) (hN : 0<N) :
    (2*s+3)*(pseudoJacobiRealMomentPolynomial s N hs).eval 1 =
      ((N:ℝ)*((N:ℝ)+2*s)+2)*(pseudoJacobiRealMomentPolynomial s N hs).eval 0 := by
  have h := congrArg (fun p : ℝ[X] => p.eval 0)
    (differenceOperator_pseudoJacobiRealMomentPolynomial_eq_zero s N hs hs3 hN)
  rw [differenceOperator_eval] at h
  norm_num at h
  nlinarith only [h]

theorem pseudoJacobiRealKernelMomentIntegral_one (s : ℝ) (N : ℕ)
    (hs : 0<s) (hs3 : 3<s) (hN : 0<N) :
    pseudoJacobiRealKernelMomentIntegral s N hs 1 =
      pseudoJacobiRealKernelMomentIntegral s N hs 0*
        ((N:ℝ)*((N:ℝ)+2*s)+2)/((2*s+3)*(2*s-3)) := by
  have h0 := normalized_real_pseudoJacobiKernelMoment s N hs hN 0 (by norm_num) (by linarith)
  have h1 := normalized_real_pseudoJacobiKernelMoment s N hs hN 1 (by norm_num) (by linarith)
  change pseudoJacobiRealKernelMomentIntegral s N hs 0 / realMomentGammaFactor s 0 = _ at h0
  change pseudoJacobiRealKernelMomentIntegral s N hs 1 / realMomentGammaFactor s 1 = _ at h1
  have hq := pseudoJacobiRealMomentPolynomial_one_relation s N hs hs3 hN
  rw [←h0,←h1,realMomentGammaFactor_zero_eq s (by linarith)] at hq
  have hg := (realMomentGammaFactor_pos s 1 (by norm_num) (by linarith)).ne'
  have hm : 2*s-3≠0 := by linarith
  have hp : 2*s+3≠0 := by linarith
  field_simp at hq ⊢
  nlinarith only [hq]

theorem cauchyEigenvalueMoment_one (s : ℝ) (N : ℕ)
    (hs : 0<s) (hs3 : 3<s) (hN : 0<N) :
    cauchyEigenvalueMoment s N hs 1 (by norm_num) (by norm_num; linarith) =
      Complex.ofReal ((2*s*(N:ℝ)*(2*s+(N:ℝ))/((2*s-1)*(2*s+1)))*
        (2*(N:ℝ)*s+(N:ℝ)^2+2)/((2*s+3)*(2*s-3))) := by
  have h := cauchyEigenvalueMoment_ofReal s N hs 1 (by norm_num) (by linarith)
  simp only [Complex.ofReal_one] at h
  rw [h,pseudoJacobiRealKernelMomentIntegral_one s N hs hs3 hN]
  have h0 : pseudoJacobiRealKernelMomentIntegral s N hs 0 =
      2*s*(N:ℝ)*(2*s+(N:ℝ))/((2*s-1)*(2*s+1)) := by
    unfold pseudoJacobiRealKernelMomentIntegral
    simp only [mul_zero,Real.rpow_zero,one_mul]
    exact integral_one_add_sq_pseudoJacobiKernelDensity s N hs (by linarith)
  rw [h0]
  congr 1
  ring

end CauchyMoments
end
