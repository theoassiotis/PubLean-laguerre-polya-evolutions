module
public import CauchyMoments.JacobiBesselSeries
public import CauchyMoments.PseudoJacobiPolynomial
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Literal complex reverse polynomials of the actual adjacent pseudo-Jacobi polynomials. -/

public section
noncomputable section
open Polynomial
namespace CauchyMoments

@[expose] def scaledJacobiReverse (r : ℝ) (N d : ℕ) : ℂ[X] :=
  ∑ j ∈ Finset.range ((N+d)/2+1),
    C ((jacobiFallingRatio N d (2*j)*jacobiBesselCoefficient r j:ℝ):ℂ)*X^(2*j)

theorem scaledJacobiReverse_eval (r : ℝ) (N d : ℕ) (z : ℂ) :
    (scaledJacobiReverse r N d).eval z=
      ∑ j ∈ Finset.range ((N+d)/2+1),
        (jacobiFallingRatio N d (2*j):ℂ)*(jacobiBesselCoefficient r j:ℂ)*z^(2*j) := by
  simp only [scaledJacobiReverse,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,Complex.ofReal_mul]

theorem scaledJacobiReverse_eval_eq_tsum (r : ℝ) (N d : ℕ) (z : ℂ) :
    (scaledJacobiReverse r N d).eval z=
      ∑' j : ℕ,(jacobiFallingRatio N d (2*j):ℂ)*(jacobiBesselCoefficient r j:ℂ)*z^(2*j) := by
  rw [scaledJacobiReverse_eval]
  apply (tsum_eq_sum (s := Finset.range ((N+d)/2+1)) _).symm
  intro j hj
  have hj' : (N+d)/2+1≤j := Nat.le_of_not_gt (by simpa only [Finset.mem_range] using hj)
  rw [jacobiFallingRatio_eq_zero N d (2*j) (by omega),Complex.ofReal_zero,zero_mul,zero_mul]

theorem pseudoJacobiCoefficient_eq_reverse (r : ℝ) (n j : ℕ) (hr : 0<r) :
    pseudoJacobiCoefficient (r+(n:ℝ)) n j (by linarith)=
      ((n.descFactorial (2*j):ℝ))*jacobiBesselCoefficient r j := by
  unfold pseudoJacobiCoefficient jacobiBesselCoefficient
  rw [show r+(n:ℝ)-(n:ℝ)+1/2=r+1/2 by ring]
  ring

/-- Exact algebraic reversal of the actual pseudo-Jacobi polynomial.
No square-integrability premise is imposed on this polynomial identity. -/
theorem scaledJacobiReverse_eq_pseudoJacobi (r : ℝ) (N d : ℕ) (hr : 0<r)
    (z : ℂ) (hz : z≠0) :
    (scaledJacobiReverse r N d).eval z=
      (z/((N+1:ℕ):ℂ))^(N+d)*
        ((pseudoJacobiPolynomial (r+((N+d:ℕ):ℝ)) (N+d) (by linarith)).map Complex.ofRealHom).eval
          (((N+1:ℕ):ℂ)/z) := by
  rw [scaledJacobiReverse_eval,pseudoJacobiPolynomial,Polynomial.map_sum,eval_finsetSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : 2*j≤N+d := by have := Finset.mem_range.mp hj; omega
  simp only [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
    eval_mul,eval_C,eval_pow,eval_X,Complex.ofRealHom_eq_coe]
  rw [pseudoJacobiCoefficient_eq_reverse r (N+d) j hr]
  have hM : ((N+1:ℕ):ℂ)≠0 := by exact_mod_cast Nat.succ_ne_zero N
  have hu : z/((N+1:ℕ):ℂ)≠0 := div_ne_zero hz hM
  have he : (z/((N+1:ℕ):ℂ))^(N+d)*(((N+1:ℕ):ℂ)/z)^(N+d-2*j)=
      (z/((N+1:ℕ):ℂ))^(2*j) := by
    rw [show ((N+1:ℕ):ℂ)/z=(z/((N+1:ℕ):ℂ))⁻¹ by rw [inv_div],inv_pow,
      ←pow_sub₀ (z/((N+1:ℕ):ℂ)) hu (Nat.sub_le (N+d) (2*j)),Nat.sub_sub_self hjn]
  rw [show (z/((N+1:ℕ):ℂ))^(N+d)*
      ((((((N+d).descFactorial (2*j):ℝ)*jacobiBesselCoefficient r j):ℝ):ℂ)*(((N+1:ℕ):ℂ)/z)^(N+d-2*j))=
      (((((N+d).descFactorial (2*j):ℝ)*jacobiBesselCoefficient r j):ℝ):ℂ)*
        ((z/((N+1:ℕ):ℂ))^(N+d)*(((N+1:ℕ):ℂ)/z)^(N+d-2*j)) by ring,he]
  rw [jacobiFallingRatio]
  push_cast
  rw [div_pow]
  ring

end CauchyMoments
end
