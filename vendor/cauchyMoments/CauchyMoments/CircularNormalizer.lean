module
public import CauchyMoments.HermitianCauchyBase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The printed circular-Jacobi Gamma normalizer

Equation (5) retains its factorial and j=1,...,N indexing. The Gamma shift
removes the factorial in a proved product identity. Its exact relation to
the printed Hermitian normalizer is G(s,N)=4^(Ns)F(s,N)/F(0,N); this is an
algebraic identity for the ordinary totalized real Gamma/division formulas.
Positivity is proved on the full source range s>-1/2, including G(0,N)=1.
No ensemble or moment outside its proved domain is inferred from a scalar
normalizer identity.
-/

public section
noncomputable section
open Finset
namespace CauchyMoments

/-- Printed equation (5), indexed by j+1 with j ranging from zero to N-1. -/
@[expose] def printedCircularNormalizer (s : ℝ) (N : ℕ) : ℝ :=
  1/(N.factorial:ℝ)*∏ j ∈ range N,
    Real.Gamma (2*s+((j+1:ℕ):ℝ))*Real.Gamma ((j+2:ℕ):ℝ)/
      Real.Gamma (s+((j+1:ℕ):ℝ))^2

theorem printedCircularNormalizer_eq_prod (s : ℝ) (N : ℕ) :
    printedCircularNormalizer s N=∏ j ∈ range N,
      Real.Gamma (2*s+((j+1:ℕ):ℝ))*Real.Gamma ((j+1:ℕ):ℝ)/
        Real.Gamma (s+((j+1:ℕ):ℝ))^2 := by
  have hgamma (j : ℕ) : Real.Gamma ((j+2:ℕ):ℝ)=
      (((j+1:ℕ):ℝ))*Real.Gamma ((j+1:ℕ):ℝ) := by
    rw [show ((j+2:ℕ):ℝ)=((j+1:ℕ):ℝ)+1 by push_cast; ring]
    exact Real.Gamma_add_one (by positivity)
  have he (j : ℕ) :
      Real.Gamma (2*s+((j+1:ℕ):ℝ))*Real.Gamma ((j+2:ℕ):ℝ)/
        Real.Gamma (s+((j+1:ℕ):ℝ))^2=
      (((j+1:ℕ):ℝ))*(Real.Gamma (2*s+((j+1:ℕ):ℝ))*Real.Gamma ((j+1:ℕ):ℝ)/
        Real.Gamma (s+((j+1:ℕ):ℝ))^2) := by rw [hgamma]; ring
  have hfac : (∏ j ∈ range N,((j+1:ℕ):ℝ))=(N.factorial:ℝ) := by
    norm_cast
    exact (Nat.factorial_eq_prod_range_add_one N).symm
  rw [printedCircularNormalizer]
  simp_rw [he]
  rw [prod_mul_distrib,hfac,←mul_assoc,one_div_mul_cancel (by exact_mod_cast Nat.factorial_ne_zero N),one_mul]

theorem printedCircularNormalizer_pos (s : ℝ) (N : ℕ) (hs : -1/2<s) :
    0<printedCircularNormalizer s N := by
  rw [printedCircularNormalizer_eq_prod]
  apply prod_pos
  intro j _
  apply div_pos
  · apply mul_pos
    · apply Real.Gamma_pos_of_pos
      have hj : (1:ℝ)≤((j+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le j)
      linarith
    · apply Real.Gamma_pos_of_pos
      positivity
  · apply sq_pos_of_pos
    apply Real.Gamma_pos_of_pos
    have hj : (1:ℝ)≤((j+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le j)
    linarith

private theorem circular_normalizer_factor (s : ℝ) (j : ℕ) :
    (2:ℝ)^(2*s)*
      (Real.pi^(j+1)*Real.Gamma (2*s+((j+1:ℕ):ℝ))/
        ((2:ℝ)^(2*s+2*((j+1:ℕ):ℝ)-2)*Real.Gamma (s+((j+1:ℕ):ℝ))^2))=
      (Real.pi^(j+1)*Real.Gamma ((j+1:ℕ):ℝ)/
        ((2:ℝ)^(2*((j+1:ℕ):ℝ)-2)*Real.Gamma ((j+1:ℕ):ℝ)^2))*
          (Real.Gamma (2*s+((j+1:ℕ):ℝ))*Real.Gamma ((j+1:ℕ):ℝ)/
            Real.Gamma (s+((j+1:ℕ):ℝ))^2) := by
  have hG : Real.Gamma ((j+1:ℕ):ℝ)≠0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hP : (2:ℝ)^(2*s)≠0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hQ : (2:ℝ)^(2*((j+1:ℕ):ℝ)-2)≠0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  rw [show 2*s+2*((j+1:ℕ):ℝ)-2=2*s+(2*((j+1:ℕ):ℝ)-2) by ring,
    Real.rpow_add (by norm_num : (0:ℝ)<2)]
  by_cases hGs : Real.Gamma (s+((j+1:ℕ):ℝ))=0
  · simp only [hGs,pow_two,mul_zero,div_zero]
  · field_simp

theorem circular_two_power (s : ℝ) (N : ℕ) :
    ((2:ℝ)^(2*s))^N=(4:ℝ)^((N:ℝ)*s) := by
  rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
  rw [show (4:ℝ)=(2:ℝ)^(2:ℝ) by norm_num,←Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
  congr 1
  ring

theorem printedCircularNormalizer_eq_matrix_ratio (s : ℝ) (N : ℕ) :
    printedCircularNormalizer s N=(4:ℝ)^((N:ℝ)*s)*printedCauchyMatrixNormalizer s N /
      printedCauchyMatrixNormalizer 0 N := by
  have hp : (∏ j ∈ range N,(2:ℝ)^(2*s)*
      (Real.pi^(j+1)*Real.Gamma (2*s+((j+1:ℕ):ℝ))/
        ((2:ℝ)^(2*s+2*((j+1:ℕ):ℝ)-2)*Real.Gamma (s+((j+1:ℕ):ℝ))^2)))=
      ∏ j ∈ range N,(Real.pi^(j+1)*Real.Gamma ((j+1:ℕ):ℝ)/
        ((2:ℝ)^(2*((j+1:ℕ):ℝ)-2)*Real.Gamma ((j+1:ℕ):ℝ)^2))*
          (Real.Gamma (2*s+((j+1:ℕ):ℝ))*Real.Gamma ((j+1:ℕ):ℝ)/
            Real.Gamma (s+((j+1:ℕ):ℝ))^2) := by
    apply prod_congr rfl
    intro j _
    exact circular_normalizer_factor s j
  rw [prod_mul_distrib,prod_const,card_range,circular_two_power,prod_mul_distrib] at hp
  change (4:ℝ)^((N:ℝ)*s)*printedCauchyMatrixNormalizer s N=_ at hp
  have h0 : (∏ j ∈ range N,Real.pi^(j+1)*Real.Gamma ((j+1:ℕ):ℝ)/
      ((2:ℝ)^(2*((j+1:ℕ):ℝ)-2)*Real.Gamma ((j+1:ℕ):ℝ)^2))=printedCauchyMatrixNormalizer 0 N := by
    simp only [printedCauchyMatrixNormalizer,mul_zero,zero_add]
  rw [h0,←printedCircularNormalizer_eq_prod] at hp
  rw [hp,mul_div_cancel_left₀ _ (printedCauchyMatrixNormalizer_zero_pos N).ne']

theorem printedCircularNormalizer_zero (N : ℕ) : printedCircularNormalizer 0 N=1 := by
  rw [printedCircularNormalizer_eq_matrix_ratio]
  simp only [mul_zero,Real.rpow_zero,one_mul]
  exact div_self (printedCauchyMatrixNormalizer_zero_pos N).ne'

end CauchyMoments
end
