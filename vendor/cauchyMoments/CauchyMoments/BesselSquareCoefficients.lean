module
public import CauchyMoments.BesselGaussianSeries
public import Mathlib.RingTheory.Binomial
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The actual finite Cauchy-product coefficients for a square Bessel series,
from generalized Chu-Vandermonde and positive Gamma identities. -/

public section
noncomputable section
open Polynomial Finset
namespace CauchyMoments

private theorem gamma_add_nat (z : ℝ) (hz : 0<z) (n : ℕ) :
    Real.Gamma (z+(n:ℝ))=(ascPochhammer ℝ n).eval z*Real.Gamma z := by
  induction n with
  | zero => simp only [Nat.cast_zero,add_zero,ascPochhammer_zero,eval_one,one_mul]
  | succ n ih =>
    rw [Nat.cast_succ,←add_assoc,Real.Gamma_add_one (ne_of_gt (by positivity : 0<z+(n:ℝ))),
      ih,ascPochhammer_succ_eval]
    ring

/-- A generalized binomial coefficient with strictly positive Gamma arguments. -/
theorem real_choose_eq_gamma (r : ℝ) (k : ℕ) (hk : (k:ℝ)<r+1) :
    Ring.choose r k=Real.Gamma (r+1)/((k.factorial:ℝ)*Real.Gamma (r-(k:ℝ)+1)) := by
  have hz : 0<r-(k:ℝ)+1 := by linarith
  have h := gamma_add_nat (r-(k:ℝ)+1) hz k
  rw [show r-(k:ℝ)+1+(k:ℝ)=r+1 by ring] at h
  have hf := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (r-(k:ℝ)+1) k
  rw [←ascPochhammer_smeval_cast ℝ,←eval_eq_smeval] at hf
  rw [nsmul_eq_mul] at hf
  change (k.factorial:ℝ)*Ring.choose r k=(ascPochhammer ℝ k).eval (r-(k:ℝ)+1) at hf
  rw [←hf] at h
  have hn : (k.factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero k
  apply (eq_div_iff (mul_ne_zero hn (Real.Gamma_pos_of_pos hz).ne')).mpr
  rw [h]
  ring

/-- Chu-Vandermonde evaluates the entire finite coefficient convolution. -/
theorem besselSquare_coefficient_convolution (a : ℝ) (ha : 0<a) (n : ℕ) :
    (∑ ij ∈ antidiagonal n,
      (1/((ij.1.factorial:ℝ)*Real.Gamma (a+1+(ij.1:ℝ))))*
      (1/((ij.2.factorial:ℝ)*Real.Gamma (a+1+(ij.2:ℝ)))))=
      Real.Gamma (2*a+2*(n:ℝ)+1)/
        ((n.factorial:ℝ)*Real.Gamma (2*a+(n:ℝ)+1)*Real.Gamma (a+(n:ℝ)+1)^2) := by
  have hG : Real.Gamma (a+(n:ℝ)+1)≠0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hchoose := Ring.add_choose_eq (r := a+(n:ℝ)) (s := a+(n:ℝ)) n (Commute.refl _)
  rw [show a+(n:ℝ)+(a+(n:ℝ))=2*a+2*(n:ℝ) by ring,
    real_choose_eq_gamma _ n (by linarith [Nat.cast_nonneg (α := ℝ) n])] at hchoose
  rw [show 2*a+2*(n:ℝ)-(n:ℝ)+1=2*a+(n:ℝ)+1 by ring] at hchoose
  calc
    _ = (∑ ij ∈ antidiagonal n,Ring.choose (a+(n:ℝ)) ij.1*Ring.choose (a+(n:ℝ)) ij.2)/
        Real.Gamma (a+(n:ℝ)+1)^2 := by
      apply (eq_div_iff (pow_ne_zero 2 hG)).mpr
      rw [sum_mul]
      apply sum_congr rfl
      intro ij hij
      have hn : ij.1+ij.2=n := mem_antidiagonal.mp hij
      have hc : (ij.1:ℝ)+(ij.2:ℝ)=(n:ℝ) := by exact_mod_cast hn
      rw [real_choose_eq_gamma _ ij.1 (by linarith [Nat.cast_nonneg (α := ℝ) ij.2]),
        real_choose_eq_gamma _ ij.2 (by linarith [Nat.cast_nonneg (α := ℝ) ij.1]),
        show a+(n:ℝ)-(ij.1:ℝ)+1=a+1+(ij.2:ℝ) by linarith,
        show a+(n:ℝ)-(ij.2:ℝ)+1=a+1+(ij.1:ℝ) by linarith]
      ring
    _ = _ := by rw [←hchoose]; ring

/-- Gamma duplication gives the coefficient shape used by the half-line
Sonine integral. All arguments are strictly positive. -/
theorem besselSquare_coefficient_duplication (a : ℝ) (ha : 0<a) (n : ℕ) :
    Real.Gamma (2*a+2*(n:ℝ)+1)/
      ((n.factorial:ℝ)*Real.Gamma (2*a+(n:ℝ)+1)*Real.Gamma (a+(n:ℝ)+1)^2)=
      (2:ℝ)^(2*a+2*(n:ℝ))*Real.Gamma (a+(n:ℝ)+1/2)/
        (Real.sqrt Real.pi*(n.factorial:ℝ)*Real.Gamma (2*a+(n:ℝ)+1)*Real.Gamma (a+(n:ℝ)+1)) := by
  have h := Real.Gamma_mul_Gamma_add_half (a+(n:ℝ)+1/2)
  rw [show a+(n:ℝ)+1/2+1/2=a+(n:ℝ)+1 by ring,
    show 2*(a+(n:ℝ)+1/2)=2*a+2*(n:ℝ)+1 by ring,
    show 1-(2*a+2*(n:ℝ)+1)= -(2*a+2*(n:ℝ)) by ring,
    Real.rpow_neg (by norm_num : (0:ℝ)≤2)] at h
  have hG : Real.Gamma (a+(n:ℝ)+1)≠0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hp : Real.sqrt Real.pi≠0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2 : (2:ℝ)^(2*a+2*(n:ℝ))≠0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have he : Real.Gamma (2*a+2*(n:ℝ)+1)=
      (2:ℝ)^(2*a+2*(n:ℝ))*Real.Gamma (a+(n:ℝ)+1/2)*Real.Gamma (a+(n:ℝ)+1)/Real.sqrt Real.pi := by
    apply (eq_div_iff hp).mpr
    calc
      _ = (2:ℝ)^(2*a+2*(n:ℝ))*(Real.Gamma (a+(n:ℝ)+1/2)*Real.Gamma (a+(n:ℝ)+1)) := by
        rw [h]
        field_simp
      _ = _ := by ring
  rw [he]
  field_simp

end CauchyMoments
end
