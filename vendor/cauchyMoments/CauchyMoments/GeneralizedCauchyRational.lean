module
public import CauchyMoments.GeneralizedCauchyDensity
public import CauchyMoments.PositiveRational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Rational dependence of the actual finite kernel after scaling by its actual ground norm.
The positive parameter t=s+1/2 covers the full real ensemble range. -/

public section
noncomputable section
open Polynomial MeasureTheory
namespace CauchyMoments
theorem cauchyMonomial_integral_recurrence (A : ℝ) (d : ℕ)
    (hd : ((d+2:ℕ):ℝ) < 2*A-1) :
    (2*A-(d:ℝ)-3)*(∫ x : ℝ, x^(d+2)*cauchyWeight A x) =
      ((d:ℝ)+1)*(∫ x : ℝ, x^d*cauchyWeight A x) := by
  have hd0 : (d:ℝ)<2*A-1 := by push_cast at hd; linarith
  rw [integral_cauchyMonomial A (d+2) hd, integral_cauchyMonomial A d hd0]
  have ha : ((d:ℝ)+1)/2 ≠ 0 := by positivity
  have hb : A-((d:ℝ)+1)/2-1 ≠ 0 := by push_cast at hd; linarith
  have hshift : (((d+2:ℕ):ℝ)+1)/2 = ((d:ℝ)+1)/2+1 := by push_cast; ring
  have hbshift : A-(((d+2:ℕ):ℝ)+1)/2 = A-((d:ℝ)+1)/2-1 := by push_cast; ring
  have hgb := Real.Gamma_add_one hb
  rw [show A-((d:ℝ)+1)/2-1+1 = A-((d:ℝ)+1)/2 by ring] at hgb
  rw [hshift, Real.Gamma_add_one ha]
  rw [show A-(((d:ℝ)+1)/2+1)=A-((d:ℝ)+1)/2-1 by ring]
  rw [hgb]
  simp only [pow_add, neg_one_sq, mul_one]
  ring

@[expose] def generalizedCauchyReferenceNorm (s : ℝ) (N : ℕ) (hs : -1/2<s) (hN : 0<N) : ℝ :=
  generalizedCauchyFiniteNorm s N hs ⟨0,hN⟩

theorem generalizedCauchyReferenceNorm_pos (s : ℝ) (N : ℕ) (hs : -1/2<s) (hN : 0<N) :
    0<generalizedCauchyReferenceNorm s N hs hN := generalizedCauchyFiniteNorm_pos s N hs _

theorem integral_cauchyWeight_eq_referenceNorm (s : ℝ) (N : ℕ) (hs : -1/2<s) (hN : 0<N) :
    (∫ x : ℝ,cauchyWeight (s+(N:ℝ)) x)=generalizedCauchyReferenceNorm s N hs hN := by
  simp [generalizedCauchyReferenceNorm,generalizedCauchyFiniteNorm,pseudoJacobiNorm,
    pseudoJacobiPolynomial,cauchyPolynomialIntegral]

theorem rationalOnPositive_generalizedCauchyMonomialRatio (N : ℕ) (hN : 0<N) (d : ℕ)
    (hd : d≤2*(N-1)) :
    RationalOnPositive (fun t : PositiveParameter =>
      (∫ x : ℝ,x^d*cauchyWeight (t.val-1/2+(N:ℝ)) x) /
        generalizedCauchyReferenceNorm (t.val-1/2) N (by linarith [t.property]) hN) := by
  induction d using Nat.twoStepInduction with
  | zero =>
    have he : (fun t : PositiveParameter =>
        (∫ x : ℝ,x^0*cauchyWeight (t.val-1/2+(N:ℝ)) x) /
          generalizedCauchyReferenceNorm (t.val-1/2) N (by linarith [t.property]) hN)=fun _ => (1:ℝ) := by
      funext t
      simp only [pow_zero,one_mul]
      have h0 := integral_cauchyWeight_eq_referenceNorm (t.val-1/2) N (by linarith [t.property]) hN
      rw [h0]
      exact div_self (generalizedCauchyReferenceNorm_pos _ _ _ _).ne'
    rw [he]
    exact RationalOnPositive.const 1
  | one =>
    have he : (fun t : PositiveParameter =>
        (∫ x : ℝ,x^1*cauchyWeight (t.val-1/2+(N:ℝ)) x) /
          generalizedCauchyReferenceNorm (t.val-1/2) N (by linarith [t.property]) hN)=fun _ => (0:ℝ) := by
      funext t
      have hc : (1:ℝ)<2*(t.val-1/2+(N:ℝ))-1 := by
        have hcast : ((2*(N-1):ℕ):ℝ)=2*((N:ℝ)-1) := by rw [Nat.cast_mul,Nat.cast_sub hN]; norm_num
        have hb : (1:ℝ)≤2*((N:ℝ)-1) := by
          rw [←hcast]
          exact_mod_cast hd
        linarith [t.property]
      have ho : (∫ x : ℝ,x^1*cauchyWeight (t.val-1/2+(N:ℝ)) x)=0 :=
        integral_cauchyMonomial_odd _ 0 (by simpa using hc)
      rw [ho,zero_div]
    rw [he]
    exact RationalOnPositive.const 0
  | more d ih _ =>
    have hprev := ih (by omega)
    have hfactor : RationalOnPositive (fun t : PositiveParameter =>
        ((d:ℝ)+1)/(2*(t.val-1/2+(N:ℝ))-(d:ℝ)-3)) := by
      apply (RationalOnPositive.const ((d:ℝ)+1)).div
        (((((RationalOnPositive.parameter.sub (RationalOnPositive.const (1/2))).add
          (RationalOnPositive.const (N:ℝ))).const_mul 2).sub
            (RationalOnPositive.const (d:ℝ))).sub (RationalOnPositive.const 3))
      intro t
      have hc : ((d+2:ℕ):ℝ)≤2*((N:ℝ)-1) := by
        have hb : ((d+2:ℕ):ℝ)≤((2*(N-1):ℕ):ℝ) := by exact_mod_cast hd
        rw [Nat.cast_mul,Nat.cast_sub hN] at hb
        norm_num at hb
        exact_mod_cast hb
      push_cast at hc
      linarith [t.property]
    have he (t : PositiveParameter) :
        (∫ x : ℝ,x^(d+2)*cauchyWeight (t.val-1/2+(N:ℝ)) x) /
          generalizedCauchyReferenceNorm (t.val-1/2) N (by linarith [t.property]) hN =
        (((d:ℝ)+1)/(2*(t.val-1/2+(N:ℝ))-(d:ℝ)-3))*
          ((∫ x : ℝ,x^d*cauchyWeight (t.val-1/2+(N:ℝ)) x) /
            generalizedCauchyReferenceNorm (t.val-1/2) N (by linarith [t.property]) hN) := by
      have hc : ((d+2:ℕ):ℝ)<2*(t.val-1/2+(N:ℝ))-1 := by
        have hb : ((d+2:ℕ):ℝ)≤((2*(N-1):ℕ):ℝ) := by exact_mod_cast hd
        rw [Nat.cast_mul,Nat.cast_sub hN] at hb
        norm_num at hb
        push_cast
        linarith [t.property]
      have hden : 2*(t.val-1/2+(N:ℝ))-(d:ℝ)-3≠0 := by push_cast at hc; linarith
      have hm := cauchyMonomial_integral_recurrence (t.val-1/2+(N:ℝ)) d hc
      rw [div_mul_eq_mul_div,←mul_div_assoc,←hm]
      rw [mul_div_assoc,mul_div_cancel_left₀ _ hden]
    simpa only [he] using hfactor.mul hprev

theorem rationalPolynomialOnPositive_generalizedCauchyFinitePolynomial (N : ℕ) (j : Fin N) :
    RationalPolynomialOnPositive (fun t : PositiveParameter =>
      generalizedCauchyFinitePolynomial (t.val-1/2) N (by linarith [t.property]) j) := by
  unfold generalizedCauchyFinitePolynomial pseudoJacobiPolynomial
  apply RationalPolynomialOnPositive.finset_sum
  intro d _
  apply RationalPolynomialOnPositive.mul
  · apply RationalPolynomialOnPositive.C
    have ha : RationalOnPositive (fun t : PositiveParameter =>
        t.val-1/2+(N:ℝ)-(j.val:ℝ)+1/2) :=
      (((RationalOnPositive.parameter.sub (RationalOnPositive.const (1/2))).add
        (RationalOnPositive.const (N:ℝ))).sub (RationalOnPositive.const (j.val:ℝ))).add
          (RationalOnPositive.const (1/2))
    have hd := ((RationalOnPositive.const ((4:ℝ)^d)).mul
      (RationalOnPositive.const (d.factorial:ℝ))).mul
        (RationalOnPositive.polynomial_eval (ascPochhammer ℝ d) ha)
    exact (RationalOnPositive.const ((-1:ℝ)^d*(j.val.descFactorial (2*d):ℝ))).div hd
      (fun t => (pseudoJacobiCoefficient_denominator_pos _ _ _
        (generalizedCauchyFinite_admissible (t.val-1/2) N (by linarith [t.property]) j)).ne')
  · exact RationalPolynomialOnPositive.const _

theorem rationalOnPositive_generalizedCauchyNormRatio_inv (N : ℕ) (hN : 0<N) (j : Fin N) :
    RationalOnPositive (fun t : PositiveParameter =>
      generalizedCauchyFiniteNorm (t.val-1/2) N (by linarith [t.property]) j /
        generalizedCauchyReferenceNorm (t.val-1/2) N (by linarith [t.property]) hN) := by
  have hp := (rationalPolynomialOnPositive_generalizedCauchyFinitePolynomial N j).pow 2
  have hterm (d : ℕ) (hd : d∈Finset.range (2*j.val+1)) :
      RationalOnPositive (fun t : PositiveParameter =>
        ((generalizedCauchyFinitePolynomial (t.val-1/2) N (by linarith [t.property]) j)^2).coeff d *
          ((∫ x : ℝ,x^d*cauchyWeight (t.val-1/2+(N:ℝ)) x) /
            generalizedCauchyReferenceNorm (t.val-1/2) N (by linarith [t.property]) hN)) := by
    exact (hp d).mul (rationalOnPositive_generalizedCauchyMonomialRatio N hN d (by
      have := Finset.mem_range.mp hd
      have := j.isLt
      omega))
  have he (t : PositiveParameter) :
      generalizedCauchyFiniteNorm (t.val-1/2) N (by linarith [t.property]) j /
        generalizedCauchyReferenceNorm (t.val-1/2) N (by linarith [t.property]) hN =
      ∑ d∈Finset.range (2*j.val+1),
        ((generalizedCauchyFinitePolynomial (t.val-1/2) N (by linarith [t.property]) j)^2).coeff d *
          ((∫ x : ℝ,x^d*cauchyWeight (t.val-1/2+(N:ℝ)) x) /
            generalizedCauchyReferenceNorm (t.val-1/2) N (by linarith [t.property]) hN) := by
    let p := generalizedCauchyFinitePolynomial (t.val-1/2) N (by linarith [t.property]) j
    have hd : (p^2).natDegree=2*j.val := by
      rw [natDegree_pow,natDegree_generalizedCauchyFinitePolynomial]
    have hdeg : ((p^2).natDegree:ℝ)<2*(t.val-1/2+(N:ℝ))-1 := by
      rw [hd]
      push_cast
      have hj := generalizedCauchyFinite_L2 (t.val-1/2) N (by linarith [t.property]) j
      linarith
    change cauchyPolynomialIntegral _ (p*p)/_=_
    rw [←pow_two,cauchyPolynomialIntegral_eq_sum _ _ hdeg,hd,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro d _
    exact mul_div_assoc _ _ _
  simpa only [←he] using RationalOnPositive.finset_sum (Finset.range (2*j.val+1)) _ hterm

theorem rationalOnPositive_generalizedCauchyNormRatio (N : ℕ) (hN : 0<N) (j : Fin N) :
    RationalOnPositive (fun t : PositiveParameter =>
      generalizedCauchyReferenceNorm (t.val-1/2) N (by linarith [t.property]) hN /
        generalizedCauchyFiniteNorm (t.val-1/2) N (by linarith [t.property]) j) := by
  simpa only [inv_div] using (rationalOnPositive_generalizedCauchyNormRatio_inv N hN j).inv
    (fun t => (div_pos (generalizedCauchyFiniteNorm_pos _ _ _ _)
      (generalizedCauchyReferenceNorm_pos _ _ _ _)).ne')

@[expose] def generalizedCauchyScaledKernel (N : ℕ) (hN : 0<N) (t : PositiveParameter) : ℝ[X] :=
  C (generalizedCauchyReferenceNorm (t.val-1/2) N (by linarith [t.property]) hN)*
    generalizedCauchyKernelPolynomial (t.val-1/2) N (by linarith [t.property])

theorem generalizedCauchyScaledKernel_eq_sum (N : ℕ) (hN : 0<N) (t : PositiveParameter) :
    generalizedCauchyScaledKernel N hN t = ∑ j : Fin N,
      C (generalizedCauchyReferenceNorm (t.val-1/2) N (by linarith [t.property]) hN /
        generalizedCauchyFiniteNorm (t.val-1/2) N (by linarith [t.property]) j)*
          (generalizedCauchyFinitePolynomial (t.val-1/2) N (by linarith [t.property]) j)^2 := by
  unfold generalizedCauchyScaledKernel generalizedCauchyKernelPolynomial
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [←mul_assoc,←map_mul]
  rfl

theorem rationalPolynomialOnPositive_generalizedCauchyScaledKernel (N : ℕ) (hN : 0<N) :
    RationalPolynomialOnPositive (generalizedCauchyScaledKernel N hN) := by
  have he : generalizedCauchyScaledKernel N hN = fun t => ∑ j : Fin N,
      C (generalizedCauchyReferenceNorm (t.val-1/2) N (by linarith [t.property]) hN /
        generalizedCauchyFiniteNorm (t.val-1/2) N (by linarith [t.property]) j)*
          (generalizedCauchyFinitePolynomial (t.val-1/2) N (by linarith [t.property]) j)^2 :=
    funext (generalizedCauchyScaledKernel_eq_sum N hN)
  rw [he]
  apply RationalPolynomialOnPositive.finset_sum
  intro j _
  exact (RationalPolynomialOnPositive.C (rationalOnPositive_generalizedCauchyNormRatio N hN j)).mul
    ((rationalPolynomialOnPositive_generalizedCauchyFinitePolynomial N j).pow 2)

end CauchyMoments
end
