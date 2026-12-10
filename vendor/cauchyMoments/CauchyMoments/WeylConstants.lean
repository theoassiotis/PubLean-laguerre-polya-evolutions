module
public import CauchyMoments.CauchyEnsembleNormalization
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Angular constants in entry-coordinate spectral integration

The ordered angular constant is a literal finite product. Its recursion
matches one complex border, and its equality with N! times the labeled
constant reconciles increasing chambers with the full-space density. These
are scalar identities; the measure identity is proved separately.
-/

public section
noncomputable section
open Finset
namespace CauchyMoments

/-- Angular constant for one increasing spectral chamber in entry volume. -/
@[expose] def cauchyOrderedAngularConstant (N : ℕ) : ℝ :=
  ∏ j ∈ range N, Real.pi^j/(j.factorial:ℝ)

theorem cauchyOrderedAngularConstant_zero : cauchyOrderedAngularConstant 0=1 := by
  simp [cauchyOrderedAngularConstant]

theorem cauchyOrderedAngularConstant_pos (N : ℕ) : 0<cauchyOrderedAngularConstant N := by
  apply Finset.prod_pos
  intro j _
  exact div_pos (pow_pos Real.pi_pos j) (by exact_mod_cast Nat.factorial_pos j)

theorem cauchyOrderedAngularConstant_succ (n : ℕ) :
    cauchyOrderedAngularConstant (n+1)=
      cauchyOrderedAngularConstant n*Real.pi^n*(1/(n.factorial:ℝ)) := by
  rw [cauchyOrderedAngularConstant,prod_range_succ]
  change cauchyOrderedAngularConstant n*(Real.pi^n/(n.factorial:ℝ))=_
  ring

theorem cauchyOrderedAngularConstant_eq_factorial_mul_labeled (N : ℕ) :
    cauchyOrderedAngularConstant N=cauchyWeylAngularConstant N*(N.factorial:ℝ) := by
  have hfact : (∏ j ∈ range N, ((j+1).factorial:ℝ))=
      (N.factorial:ℝ)*(∏ j ∈ range N,(j.factorial:ℝ)) := by
    have he := prod_range_succ' (fun j => (j.factorial:ℝ)) N
    rw [prod_range_succ] at he
    simpa only [Nat.factorial_zero,Nat.cast_one,mul_one,one_mul,mul_comm] using he.symm
  have hfp : (∏ j ∈ range N,(j.factorial:ℝ))≠0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    exact_mod_cast Nat.factorial_ne_zero j
  have hf : (N.factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero N
  unfold cauchyOrderedAngularConstant cauchyWeylAngularConstant
  rw [prod_div_distrib,Finset.prod_pow_eq_pow_sum,sum_range_id,hfact]
  field_simp [hfp,hf]

end CauchyMoments
end
