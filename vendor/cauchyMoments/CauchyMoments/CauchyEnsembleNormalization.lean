/- Printed and actual generalized Cauchy ensemble normalizers. -/
module
public import CauchyMoments.CauchyEigenvalueEnsemble
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Gamma formulas for the Cauchy ensemble normalizers

Equation (13) is the normalizer on unordered eigenvalue configurations,
`R^N / S_N`: it equals the product of the actual monic squared norms. The
labeled density on `R^N` instead uses `N!` times that product. Gamma duplication
and finite product cancellation prove both formulas from the actual norms.

The scalar normalizer in equation (2) equals the labeled normalizer times
`pi^(N*(N-1)/2) / product (j!, j=1,...,N)`. This convention corresponds to
entry-coordinate Hermitian Lebesgue measure, with one real diagonal coordinate
and real/imaginary off-diagonal coordinates. A Weyl integration theorem is a
separate obligation: this module proves only the scalar normalizer identities.
-/

public section
noncomputable section
open Polynomial Finset
namespace CauchyMoments

/-- Printed equation (13), the normalizer on unordered eigenvalue configurations. -/
@[expose] def printedCauchyEigenvalueNormalizer (s : ℝ) (N : ℕ) : ℝ :=
  Real.pi^N*(2:ℝ)^(-(N:ℝ)*((N:ℝ)+2*s-1))*
    ∏ j ∈ range N, (j.factorial:ℝ)*Real.Gamma (2*s+(N:ℝ)-(j:ℝ)) /
      Real.Gamma (s+(N:ℝ)-(j:ℝ))^2

/-- Printed equation (2), using entry-coordinate Lebesgue measure. -/
@[expose] def printedCauchyMatrixNormalizer (s : ℝ) (N : ℕ) : ℝ :=
  ∏ j ∈ range N, Real.pi^(j+1)*Real.Gamma (2*s+((j+1:ℕ):ℝ)) /
    ((2:ℝ)^(2*s+2*((j+1:ℕ):ℝ)-2)*Real.Gamma (s+((j+1:ℕ):ℝ))^2)

/-- Scalar angular constant for entry-coordinate Hermitian Lebesgue measure.
This definition and its scalar identities do not assert a Weyl integral formula. -/
@[expose] def cauchyWeylAngularConstant (N : ℕ) : ℝ :=
  Real.pi^(N*(N-1)/2)/(∏ j ∈ range N, ((j+1).factorial:ℝ))

private theorem gammaNorm_duplication (A : ℝ) (j : ℕ) (hj : (j:ℝ)+1<A) :
    pseudoJacobiGammaNorm A j =
      (j.factorial:ℝ)*Real.pi*(2:ℝ)^(2-2*A+2*(j:ℝ))*
        (Real.Gamma (2*A-2*(j:ℝ)-1)*Real.Gamma (2*A-2*(j:ℝ))) /
          (Real.Gamma (A-(j:ℝ))^2*Real.Gamma (2*A-(j:ℝ))) := by
  have hG : Real.Gamma (A-(j:ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2 : Real.Gamma (2*A-(j:ℝ)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by have hj0 : (0:ℝ)≤j := Nat.cast_nonneg j; linarith)).ne'
  have hd := Real.Gamma_mul_Gamma_add_half (A-(j:ℝ)-1/2)
  rw [show A-(j:ℝ)-1/2+1/2=A-(j:ℝ) by ring,
    show 1-2*(A-(j:ℝ)-1/2)=2-2*A+2*(j:ℝ) by ring,
    show 2*(A-(j:ℝ)-1/2)=2*A-2*(j:ℝ)-1 by ring] at hd
  have he : Real.Gamma (A-(j:ℝ)-1/2) =
      Real.Gamma (2*A-2*(j:ℝ)-1)*(2:ℝ)^(2-2*A+2*(j:ℝ))*Real.sqrt Real.pi /
        Real.Gamma (A-(j:ℝ)) := (eq_div_iff hG).mpr hd
  unfold pseudoJacobiGammaNorm
  rw [he]
  field_simp [hG,hG2]
  ring_nf
  rw [Real.sq_sqrt Real.pi_nonneg]
  ring

private theorem prod_pairs (f : ℕ → ℝ) (N : ℕ) :
    (∏ j ∈ range N, f (2*j)*f (2*j+1)) = ∏ j ∈ range (2*N), f j := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [prod_range_succ,show 2*(N+1)=2*N+1+1 by omega,prod_range_succ,prod_range_succ,ih]
    ring

private theorem gamma_pair_product (A : ℝ) (N : ℕ) :
    (∏ j ∈ range N, Real.Gamma (2*A-2*(j:ℝ)-1)*Real.Gamma (2*A-2*(j:ℝ))) =
      (∏ j ∈ range N, Real.Gamma (2*A-(j:ℝ)))*
        ∏ j ∈ range N, Real.Gamma (2*A-(N:ℝ)-(j:ℝ)) := by
  have h := prod_pairs (fun j => Real.Gamma (2*A-(j:ℝ))) N
  have he : (∏ j ∈ range N, Real.Gamma (2*A-2*(j:ℝ)-1)*Real.Gamma (2*A-2*(j:ℝ))) =
      ∏ j ∈ range (2*N), Real.Gamma (2*A-(j:ℝ)) := by
    rw [←h]
    apply prod_congr rfl
    intro j hj
    push_cast
    rw [show 2*A-(2*(j:ℝ)+1)=2*A-2*(j:ℝ)-1 by ring]
    ring
  rw [he,show 2*N=N+N by omega,prod_range_add]
  congr 1
  apply prod_congr rfl
  intro j hj
  push_cast
  congr 1
  ring

private theorem norm_exponent_sum (A : ℝ) (N : ℕ) :
    (∑ j ∈ range N, (2-2*A+2*(j:ℝ))) = -(N:ℝ)*(2*A-(N:ℝ)-1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ,ih]; push_cast; ring

private theorem gammaNorm_product (A : ℝ) (N : ℕ) (hA : (N:ℝ)<A) :
    (∏ j ∈ range N, pseudoJacobiGammaNorm A j) =
      Real.pi^N*(2:ℝ)^(-(N:ℝ)*(2*A-(N:ℝ)-1))*
        ∏ j ∈ range N, (j.factorial:ℝ)*Real.Gamma (2*A-(N:ℝ)-(j:ℝ)) /
          Real.Gamma (A-(j:ℝ))^2 := by
  have hbound (j : ℕ) (hj : j∈range N) : (j:ℝ)+1<A := by
    have hc : (j:ℝ)+1≤N := by exact_mod_cast (mem_range.mp hj)
    linarith
  have he : (∏ j ∈ range N, pseudoJacobiGammaNorm A j) =
      ∏ j ∈ range N,
        (j.factorial:ℝ)*Real.pi*(2:ℝ)^(2-2*A+2*(j:ℝ))*
          (Real.Gamma (2*A-2*(j:ℝ)-1)*Real.Gamma (2*A-2*(j:ℝ))) /
            (Real.Gamma (A-(j:ℝ))^2*Real.Gamma (2*A-(j:ℝ))) := by
    apply prod_congr rfl
    intro j hj
    exact gammaNorm_duplication A j (hbound j hj)
  rw [he]
  simp only [prod_div_distrib,prod_mul_distrib,prod_const,card_range]
  rw [←Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2),norm_exponent_sum]
  rw [←prod_mul_distrib,gamma_pair_product]
  have hhead : (∏ j ∈ range N, Real.Gamma (2*A-(j:ℝ)))≠0 := by
    apply prod_ne_zero_iff.mpr
    intro j hj
    apply (Real.Gamma_pos_of_pos _).ne'
    have hb := hbound j hj
    have hj0 : (0:ℝ)≤j := Nat.cast_nonneg j
    linarith
  have hden : (∏ j ∈ range N, Real.Gamma (A-(j:ℝ))^2)≠0 := by
    apply prod_ne_zero_iff.mpr
    intro j hj
    apply pow_ne_zero
    apply (Real.Gamma_pos_of_pos _).ne'
    linarith [hbound j hj]
  field_simp [hhead,hden]

/-- Equation (13) is the product of the actual monic squared norms. Its
configuration space is unordered; the labeled density has an additional `N!`. -/
theorem prod_pseudoJacobiFiniteNorm_eq_printed (s : ℝ) (N : ℕ) (hs : 0<s) :
    (∏ j : Fin N, pseudoJacobiFiniteNorm s N hs j) =
      printedCauchyEigenvalueNormalizer s N := by
  have he : (∏ j : Fin N, pseudoJacobiFiniteNorm s N hs j) =
      ∏ j : Fin N, pseudoJacobiGammaNorm (s+(N:ℝ)) j.val := by
    apply prod_congr rfl
    intro j hj
    apply pseudoJacobiNorm_eq_gamma
    have hjN : (j.val:ℝ)+1≤N := by exact_mod_cast j.isLt
    linarith
  rw [he,Fin.prod_univ_eq_prod_range,gammaNorm_product (s+(N:ℝ)) N (by linarith)]
  unfold printedCauchyEigenvalueNormalizer
  rw [show -(N:ℝ)*(2*(s+(N:ℝ))-(N:ℝ)-1)=-(N:ℝ)*((N:ℝ)+2*s-1) by ring]
  congr 1
  apply prod_congr rfl
  intro j hj
  rw [show 2*(s+(N:ℝ))-(N:ℝ)-(j:ℝ)=2*s+(N:ℝ)-(j:ℝ) by ring]

/-- The actual labeled eigenvalue normalizer is `N!` times printed equation (13). -/
theorem cauchyEigenvalueNormalizer_eq_factorial_mul_printed (s : ℝ) (N : ℕ) (hs : 0<s) :
    cauchyEigenvalueNormalizer s N hs = (N.factorial:ℝ)*printedCauchyEigenvalueNormalizer s N := by
  unfold cauchyEigenvalueNormalizer
  rw [prod_pseudoJacobiFiniteNorm_eq_printed]

private theorem printedT_rewrite (s : ℝ) (N : ℕ) :
    printedCauchyEigenvalueNormalizer s N =
      Real.pi^N*(2:ℝ)^(-(N:ℝ)*((N:ℝ)+2*s-1))*
        (∏ j ∈ range N, (j.factorial:ℝ))*
          ∏ j ∈ range N, Real.Gamma (2*s+((j+1:ℕ):ℝ))/Real.Gamma (s+((j+1:ℕ):ℝ))^2 := by
  let G : ℕ → ℝ := fun j => Real.Gamma (2*s+((j+1:ℕ):ℝ))/Real.Gamma (s+((j+1:ℕ):ℝ))^2
  have he : (∏ j ∈ range N, Real.Gamma (2*s+(N:ℝ)-(j:ℝ))/Real.Gamma (s+(N:ℝ)-(j:ℝ))^2) =
      ∏ j ∈ range N, G (N-1-j) := by
    apply prod_congr rfl
    intro j hj
    have hc : ((N-1-j+1:ℕ):ℝ)=(N:ℝ)-(j:ℝ) := by
      rw [show N-1-j+1=N-j by have := mem_range.mp hj; omega,Nat.cast_sub (by have := mem_range.mp hj; omega)]
    dsimp only [G]
    rw [hc,show 2*s+((N:ℝ)-(j:ℝ))=2*s+(N:ℝ)-(j:ℝ) by ring,
      show s+((N:ℝ)-(j:ℝ))=s+(N:ℝ)-(j:ℝ) by ring]
  unfold printedCauchyEigenvalueNormalizer
  have hsplit : (∏ j ∈ range N, (j.factorial:ℝ)*Real.Gamma (2*s+(N:ℝ)-(j:ℝ))/
      Real.Gamma (s+(N:ℝ)-(j:ℝ))^2) =
      (∏ j ∈ range N, (j.factorial:ℝ))*
        ∏ j ∈ range N, Real.Gamma (2*s+(N:ℝ)-(j:ℝ))/Real.Gamma (s+(N:ℝ)-(j:ℝ))^2 := by
    simp only [prod_mul_distrib,prod_div_distrib]
    ring
  rw [hsplit,he,prod_range_reflect]
  dsimp only [G]
  ring

private theorem matrix_exponent_sum (s : ℝ) (N : ℕ) :
    (∑ j ∈ range N, -(2*s+2*((j+1:ℕ):ℝ)-2)) = -(N:ℝ)*((N:ℝ)+2*s-1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ,ih]; push_cast; ring

private theorem matrix_pi_product (N : ℕ) :
    (∏ j ∈ range N, Real.pi^(j+1))=Real.pi^(N*(N-1)/2+N) := by
  have hs : (∑ j ∈ range N, (j+1))=N*(N-1)/2+N := by
    rw [sum_add_distrib,sum_range_id]
    simp
  rw [Finset.prod_pow_eq_pow_sum,hs]

private theorem printedF_rewrite (s : ℝ) (N : ℕ) :
    printedCauchyMatrixNormalizer s N =
      Real.pi^(N*(N-1)/2+N)*(2:ℝ)^(-(N:ℝ)*((N:ℝ)+2*s-1))*
        ∏ j ∈ range N, Real.Gamma (2*s+((j+1:ℕ):ℝ))/Real.Gamma (s+((j+1:ℕ):ℝ))^2 := by
  unfold printedCauchyMatrixNormalizer
  have he (j : ℕ) :
      Real.pi^(j+1)*Real.Gamma (2*s+((j+1:ℕ):ℝ))/
        ((2:ℝ)^(2*s+2*((j+1:ℕ):ℝ)-2)*Real.Gamma (s+((j+1:ℕ):ℝ))^2) =
      Real.pi^(j+1)*(2:ℝ)^(-(2*s+2*((j+1:ℕ):ℝ)-2))*
        (Real.Gamma (2*s+((j+1:ℕ):ℝ))/Real.Gamma (s+((j+1:ℕ):ℝ))^2) := by
    rw [Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  simp_rw [he]
  rw [prod_mul_distrib,prod_mul_distrib,matrix_pi_product,
    ←Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2),matrix_exponent_sum]

private theorem factorial_product (N : ℕ) :
    (∏ j ∈ range N, ((j+1).factorial:ℝ)) =
      (N.factorial:ℝ)*(∏ j ∈ range N, (j.factorial:ℝ)) := by
  have he := prod_range_succ' (fun j => (j.factorial:ℝ)) N
  rw [prod_range_succ] at he
  simpa only [Nat.factorial_zero,Nat.cast_one,mul_one,one_mul,mul_comm] using he.symm

/-- A scalar identity between printed equations (2) and (13). This is not a
change-of-variables theorem for Hermitian matrices. -/
theorem printedCauchyMatrixNormalizer_eq_angular_factorial_mul_printed (s : ℝ) (N : ℕ) :
    printedCauchyMatrixNormalizer s N =
      cauchyWeylAngularConstant N*(N.factorial:ℝ)*printedCauchyEigenvalueNormalizer s N := by
  rw [printedF_rewrite,printedT_rewrite,cauchyWeylAngularConstant,factorial_product,pow_add]
  have hf : (N.factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero N
  have hfp : (∏ j ∈ range N, (j.factorial:ℝ))≠0 := by
    apply prod_ne_zero_iff.mpr
    intro j hj
    exact_mod_cast Nat.factorial_ne_zero j
  field_simp [hf,hfp]

/-- The printed matrix normalizer equals the scalar angular constant times
the actual labeled eigenvalue normalizer. No Weyl integration claim is made. -/
theorem printedCauchyMatrixNormalizer_eq_angular_mul_actual (s : ℝ) (N : ℕ) (hs : 0<s) :
    printedCauchyMatrixNormalizer s N = cauchyWeylAngularConstant N*cauchyEigenvalueNormalizer s N hs := by
  rw [cauchyEigenvalueNormalizer_eq_factorial_mul_printed,
    printedCauchyMatrixNormalizer_eq_angular_factorial_mul_printed]
  ring

theorem printedCauchyEigenvalueNormalizer_pos (s : ℝ) (N : ℕ) (hs : 0<s) :
    0<printedCauchyEigenvalueNormalizer s N := by
  rw [←prod_pseudoJacobiFiniteNorm_eq_printed s N hs]
  exact prod_pos (fun j _ => pseudoJacobiFiniteNorm_pos s N hs j)

theorem cauchyWeylAngularConstant_pos (N : ℕ) : 0<cauchyWeylAngularConstant N := by
  apply div_pos (pow_pos Real.pi_pos _)
  apply prod_pos
  intro j hj
  exact_mod_cast Nat.factorial_pos (j+1)

theorem printedCauchyMatrixNormalizer_pos (s : ℝ) (N : ℕ) (hs : 0<s) :
    0<printedCauchyMatrixNormalizer s N := by
  rw [printedCauchyMatrixNormalizer_eq_angular_mul_actual s N hs]
  exact mul_pos (cauchyWeylAngularConstant_pos N) (cauchyEigenvalueNormalizer_pos s N hs)

end CauchyMoments
end
