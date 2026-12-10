/- Positive scaling of the actual normalized Cauchy moment polynomial. -/
module
public import CauchyMoments.RealMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Positive scaling and cancellation of the beta Gamma denominator

For positive size `N=n+1`, the scale is the actual degree-zero squared norm
at `A=s+N` multiplied by `Gamma (s+N-1)`. It is strictly positive for every
`s>0`. The scaled moment polynomial is the finite real Gamma-shift transform
of the kernel multiplied by that same actual norm.

The regular continuous-Hahn coefficient times this scale is the displayed
rational function. Only positive-argument Gamma shifts are used, including
when `0<s≤1/2`. No analytic continuation is assumed in these identities.
-/

public section
noncomputable section
open Polynomial
namespace CauchyMoments

/-- A positive normalization which clears the beta-transform Gamma denominator.
Here the positive matrix size is `N=n+1`. -/
@[expose] def pseudoJacobiMomentScale (s : ℝ) (n : ℕ) (hs : 0<s) : ℝ :=
  pseudoJacobiNorm (s+((n+1:ℕ):ℝ)) 0 (by
    push_cast
    have hn0 : (0:ℝ)≤n := Nat.cast_nonneg n
    linarith) * Real.Gamma (s+(n:ℝ))

theorem pseudoJacobiMomentScale_pos (s : ℝ) (n : ℕ) (hs : 0<s) :
    0<pseudoJacobiMomentScale s n hs := by
  unfold pseudoJacobiMomentScale
  exact mul_pos (pseudoJacobiNorm_pos _ _ _) (Real.Gamma_pos_of_pos (by positivity))

theorem pseudoJacobiMomentScale_ne_zero (s : ℝ) (n : ℕ) (hs : 0<s) :
    pseudoJacobiMomentScale s n hs ≠ 0 := (pseudoJacobiMomentScale_pos s n hs).ne'

theorem pseudoJacobiMomentScale_eq_gamma (s : ℝ) (n : ℕ) (hs : 0<s) :
    pseudoJacobiMomentScale s n hs =
      (Real.sqrt Real.pi*Real.Gamma (s+((n+1:ℕ):ℝ)-1/2) /
        Real.Gamma (s+((n+1:ℕ):ℝ)))*Real.Gamma (s+(n:ℝ)) := by
  unfold pseudoJacobiMomentScale
  rw [pseudoJacobiNorm_zero]

/-- Multiplying the actual finite kernel by its degree-zero norm replaces
all reciprocal norms by their ratios to that actual norm. -/
theorem groundNorm_mul_pseudoJacobiKernel_eq_sum (s : ℝ) (n : ℕ) (hs : 0<s) :
    let A := s+((n+1:ℕ):ℝ)
    let h0 := pseudoJacobiNorm A 0 (by
      dsimp [A]
      push_cast
      have _hn0 : (0:ℝ)≤n := Nat.cast_nonneg n
      linarith)
    C h0*pseudoJacobiKernelPolynomial s (n+1) hs =
      ∑ j : Fin (n+1), C (h0/pseudoJacobiFiniteNorm s (n+1) hs j)*
        (pseudoJacobiFinitePolynomial s (n+1) hs j)^2 := by
  dsimp only
  unfold pseudoJacobiKernelPolynomial
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [←mul_assoc,←map_mul]
  rfl

/-- The positive scale cancels the beta-transform Gamma denominator exactly.
The resulting finite formula uses only the scaled actual kernel coefficients. -/
theorem scaled_pseudoJacobiRealMomentPolynomial_eq_sum (s : ℝ) (n : ℕ) (hs : 0<s) :
    let A := s+((n+1:ℕ):ℝ)
    let h0 := pseudoJacobiNorm A 0 (by
      dsimp [A]
      push_cast
      have _hn0 : (0:ℝ)≤n := Nat.cast_nonneg n
      linarith)
    C (pseudoJacobiMomentScale s n hs)*pseudoJacobiRealMomentPolynomial s (n+1) hs =
      ∑ j ∈ Finset.range (n+1),
        C (((C h0*pseudoJacobiKernelPolynomial s (n+1) hs).contract 2).coeff j)*
          realGammaMomentBasis s j (n-j) := by
  dsimp only
  unfold pseudoJacobiMomentScale pseudoJacobiRealMomentPolynomial
  simp only [Nat.add_sub_cancel]
  rw [←mul_assoc,←map_mul]
  have hg : Real.Gamma (s+(n:ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [mul_inv_cancel_right₀ hg]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [←mul_assoc,←map_mul]
  congr 1
  simp only [pseudoJacobiQuadraticKernelPolynomial,coeff_contract (by omega : 2≠0),coeff_C_mul]

/-- The Gamma-normalized source coefficient becomes a rational function after
multiplication by the positive scale, without requiring `s > 1/2`. -/
theorem pseudoJacobiMomentScale_regularHahn_coefficient (s : ℝ) (n : ℕ) (hs : 0<s) :
    pseudoJacobiMomentScale s n hs *
      (s*(2*s+((n+1:ℕ):ℝ)) /
        (2*Real.sqrt Real.pi*Real.Gamma (s+((n+1:ℕ):ℝ)+1/2))) =
      s*(2*s+((n+1:ℕ):ℝ)) /
        ((s+((n+1:ℕ):ℝ)-1)*(2*s+2*((n+1:ℕ):ℝ)-1)) := by
  let A := s+((n+1:ℕ):ℝ)
  have hA : 1<A := by
    dsimp [A]
    push_cast
    have hn0 : (0:ℝ)≤n := Nat.cast_nonneg n
    linarith
  have hAm : A-1≠0 := by linarith
  have hAh : A-1/2≠0 := by linarith
  have hg1 := Real.Gamma_add_one hAm
  rw [show A-1+1=A by ring] at hg1
  have hg2 : Real.Gamma (A+1/2)=(A-1/2)*Real.Gamma (A-1/2) := by
    rw [show A+1/2=(A-1/2)+1 by ring,Real.Gamma_add_one hAh]
  rw [pseudoJacobiMomentScale_eq_gamma]
  change (Real.sqrt Real.pi*Real.Gamma (A-1/2)/Real.Gamma A)*Real.Gamma (s+(n:ℝ))*
      (s*(2*s+((n+1:ℕ):ℝ))/(2*Real.sqrt Real.pi*Real.Gamma (A+1/2))) = _
  have he : s+(n:ℝ)=A-1 := by dsimp [A]; push_cast; ring
  rw [he,hg1,hg2]
  have hgA : Real.Gamma (A-1)≠0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hgAh : Real.Gamma (A-1/2)≠0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hpi : Real.sqrt Real.pi≠0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hA2 : 2*A-1≠0 := by linarith
  have hden : (s+((n+1:ℕ):ℝ)-1)*(2*s+2*((n+1:ℕ):ℝ)-1)=(A-1)*(2*A-1) := by dsimp [A]; ring
  rw [hden]
  rw [show 2*Real.sqrt Real.pi*((A-1/2)*Real.Gamma (A-1/2)) =
    Real.sqrt Real.pi*((2*A-1)*Real.Gamma (A-1/2)) by ring]
  have hG : Real.Gamma ((A*2-1)/2)≠0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hD : A*2-1≠0 := by linarith
  field_simp [hAm,hgA,hgAh,hpi,hA2,hG,hD]

end CauchyMoments
end
