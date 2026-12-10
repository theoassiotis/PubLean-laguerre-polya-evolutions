module
public import CauchyMoments.GeneralizedCauchyRational
public import CauchyMoments.PseudoJacobiNorm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The actual adjacent squared-norm ratio on the full square-integrable range.
Rational continuation discharges the boundary range without assuming the ratio. -/

public section
noncomputable section
open Polynomial
namespace CauchyMoments

private theorem norm_ratio_positive_parameter (n : ℕ) (hn : 1≤n) (t : PositiveParameter) :
    let A := t.val-1/2+((n+1:ℕ):ℝ)
    pseudoJacobiNorm A n (by dsimp [A];push_cast;linarith [t.property]) /
      pseudoJacobiNorm A (n-1) (by dsimp [A];have h := Nat.cast_le (α := ℝ).mpr (Nat.sub_le n 1);push_cast;linarith [t.property])=
      (n:ℝ)*(2*t.val+(n:ℝ)+1)/(4*t.val*(t.val+1)) := by
  let j : Fin (n+1) := ⟨n,Nat.lt_succ_self n⟩
  let k : Fin (n+1) := ⟨n-1,by omega⟩
  have htop := rationalOnPositive_generalizedCauchyNormRatio_inv (n+1) (by omega) j
  have hprev := rationalOnPositive_generalizedCauchyNormRatio_inv (n+1) (by omega) k
  have hratio := htop.div hprev (fun u => (div_pos (generalizedCauchyFiniteNorm_pos _ _ _ _)
    (generalizedCauchyReferenceNorm_pos _ _ _ _)).ne')
  have hexp : RationalOnPositive (fun u : PositiveParameter =>
      (n:ℝ)*(2*u.val+(n:ℝ)+1)/(4*u.val*(u.val+1))) := by
    apply ((RationalOnPositive.const (n:ℝ)).mul
      (((RationalOnPositive.parameter.const_mul 2).add (RationalOnPositive.const (n:ℝ))).add (RationalOnPositive.const 1))).div
      ((RationalOnPositive.parameter.const_mul 4).mul (RationalOnPositive.parameter.add (RationalOnPositive.const 1)))
    intro u
    exact (mul_pos (mul_pos (by norm_num) u.property) (by linarith [u.property])).ne'
  have hall := hratio.eq_of_eq_above_three hexp (fun u hu => by
    let A := u.val-1/2+((n+1:ℕ):ℝ)
    change (pseudoJacobiNorm A n _/generalizedCauchyReferenceNorm _ _ _ _)/
      (pseudoJacobiNorm A (n-1) _/generalizedCauchyReferenceNorm _ _ _ _)=_
    have hprevL : ((n-1:ℕ):ℝ)<A-1/2 := by
      have hle : ((n-1:ℕ):ℝ)≤n := by exact_mod_cast Nat.sub_le n 1
      dsimp [A];push_cast;linarith
    rw [pseudoJacobiNorm_recurrence A n _ hprevL (by dsimp [A];push_cast;linarith) hn]
    have hp : pseudoJacobiNorm A (n-1) hprevL≠0 := pseudoJacobiNorm_ne_zero _ _ _
    have h0 : generalizedCauchyReferenceNorm (u.val-1/2) (n+1) (by linarith [u.property]) (by omega)≠0 := (generalizedCauchyReferenceNorm_pos _ _ _ _).ne'
    rw [div_div_div_cancel_right₀ h0, mul_div_cancel_right₀ _ hp]
    unfold pseudoJacobiBeta
    dsimp [A]
    push_cast
    congr 1 <;> ring)
  have h := hall t
  change (pseudoJacobiNorm _ n _/generalizedCauchyReferenceNorm _ _ _ _)/
    (pseudoJacobiNorm _ (n-1) _/generalizedCauchyReferenceNorm _ _ _ _)=_ at h
  rw [div_div_div_cancel_right₀ (generalizedCauchyReferenceNorm_pos _ _ _ _).ne'] at h
  exact h

/-- The actual top/previous squared-norm ratio remains valid on s>1/2,
where the top polynomial is square integrable even if its successor is not. -/
theorem cauchy_topNorm_ratio (s : ℝ) (N : ℕ) (hs : 1/2<s) :
    pseudoJacobiNorm (s+((N+1:ℕ):ℝ)) (N+1) (by linarith)/
      pseudoJacobiNorm (s+((N+1:ℕ):ℝ)) N (by push_cast;linarith)=
      ((N+1:ℕ):ℝ)*(((N+1:ℕ):ℝ)+2*s)/(4*s^2-1) := by
  have h := norm_ratio_positive_parameter (N+1) (by omega) ⟨s-1/2,by linarith⟩
  dsimp only at h
  have hA : s-1/2-1/2+((N+1+1:ℕ):ℝ)=s+((N+1:ℕ):ℝ) := by push_cast;ring
  have hn : N+1-1=N := by omega
  simpa only [hA,hn,show 2*(s-1/2)+((N+1:ℕ):ℝ)+1=((N+1:ℕ):ℝ)+2*s by ring,
    show 4*(s-1/2)*(s-1/2+1)=4*s^2-1 by ring] using h

end CauchyMoments
end
