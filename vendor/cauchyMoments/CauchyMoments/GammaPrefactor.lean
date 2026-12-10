module
public import CauchyMoments.MomentBasis
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
/-!
# The printed and regular Gamma prefactors

Equation (37) contains negative-argument Gamma factors. On the explicit
nonpole domain, Gamma recurrence and a finite Pochhammer product turn that
quotient into the regular coefficient with positive Gamma argument used in
the actual moment identity. The equality of quotients is not asserted at
positive half-integers, where its negative-argument Gamma factors have poles.
-/

public section
noncomputable section
open Polynomial
namespace CauchyMoments

/-- Gamma recurrence assembled as a finite Pochhammer product. Division into
a quotient is made only under a separate nonpole hypothesis. -/
theorem Gamma_negative_shift_mul_ascPochhammer (s : ℝ) (hs : 0<s) (n : ℕ) :
    Complex.Gamma (-(s:ℂ)-1/2-(n:ℂ)) *
      (ascPochhammer ℂ n).eval ((s:ℂ)+3/2) =
      (-1:ℂ)^n*Complex.Gamma (-(s:ℂ)-1/2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hz : -(s:ℂ)-1/2-((n:ℂ)+1) ≠ 0 := by
      intro he
      have hr := congrArg Complex.re he
      norm_num at hr
      have hn : (0:ℝ)≤n := Nat.cast_nonneg n
      linarith
    have hg := Complex.Gamma_add_one (-(s:ℂ)-1/2-((n:ℂ)+1)) hz
    have hstep : Complex.Gamma (-(s:ℂ)-1/2-((n:ℂ)+1))*((s:ℂ)+3/2+(n:ℂ)) =
        -Complex.Gamma (-(s:ℂ)-1/2-(n:ℂ)) := by
      rw [show -(s:ℂ)-1/2-((n:ℂ)+1)+1=-(s:ℂ)-1/2-(n:ℂ) by ring] at hg
      linear_combination hg
    simp only [Nat.cast_succ, ascPochhammer_succ_eval, pow_succ]
    calc
      _ = (Complex.Gamma (-(s:ℂ)-1/2-((n:ℂ)+1))*((s:ℂ)+3/2+(n:ℂ)))*
        (ascPochhammer ℂ n).eval ((s:ℂ)+3/2) := by ring
      _ = _ := by rw [hstep]; linear_combination -ih

theorem Gamma_source_negative_ne_zero (s : ℝ)
    (hnonpole : ∀ m : ℕ, (s:ℂ)+1/2 ≠ (m:ℂ)) :
    Complex.Gamma (-(s:ℂ)-1/2) ≠ 0 := by
  apply Complex.Gamma_ne_zero
  intro m hm
  apply hnonpole m
  linear_combination -hm

/-- Both Gamma factors displayed in the denominator of equation (37) are
nonzero on its stated nonpole domain. -/
theorem printedEq37_gamma_denominator_ne_zero (s : ℝ) (hs : 0<s)
    (hnonpole : ∀ m : ℕ, (s:ℂ)+1/2 ≠ (m:ℂ)) :
    Complex.Gamma ((s:ℂ)+3/2)*Complex.Gamma (-(s:ℂ)-1/2) ≠ 0 := by
  apply mul_ne_zero
  · exact Complex.Gamma_ne_zero_of_re_pos (by norm_num; linarith)
  · exact Gamma_source_negative_ne_zero s hnonpole

/-- The negative-argument Gamma quotient used in the printed formula,
restricted to its actual nonpole domain. -/
theorem Gamma_source_negative_shift_ratio (s : ℝ) (hs : 0<s) (n : ℕ)
    (hnonpole : ∀ m : ℕ, (s:ℂ)+1/2 ≠ (m:ℂ)) :
    Complex.Gamma (-(s:ℂ)-1/2-(n:ℂ)) / Complex.Gamma (-(s:ℂ)-1/2) =
      (-1:ℂ)^n / (ascPochhammer ℂ n).eval ((s:ℂ)+3/2) := by
  have hg := Gamma_source_negative_ne_zero s hnonpole
  have hp : (ascPochhammer ℂ n).eval ((s:ℂ)+3/2) ≠ 0 := by
    intro he
    obtain ⟨m, hm, heq⟩ := (ascPochhammer_eval_eq_zero_iff n _).mp he
    have hr := congrArg Complex.re heq
    norm_num at hr
    have hm0 : (0:ℝ)≤m := Nat.cast_nonneg m
    linarith
  apply (div_eq_div_iff hg hp).mpr
  exact Gamma_negative_shift_mul_ascPochhammer s hs n

theorem I_neg_nat_mul_neg_one_pow (n : ℕ) :
    Complex.I^(-(n:ℤ))*(-1:ℂ)^n = Complex.I^n := by
  have hp : (-1:ℂ)^n = Complex.I^n*Complex.I^n := by
    rw [←Complex.I_sq, ←pow_mul, Nat.mul_comm 2 n, pow_mul, pow_two]
  rw [zpow_neg, zpow_natCast, hp, ←mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero n Complex.I_ne_zero), one_mul]

/-- The Gamma quotient in the source's printed equation (37) equals the
regular positive-argument coefficient, away from the displayed poles. -/
theorem printedEq37_prefactor_eq_regular_complex (s : ℝ) (hs : 0<s) (n : ℕ)
    (hnonpole : ∀ m : ℕ, (s:ℂ)+1/2 ≠ (m:ℂ)) :
    Complex.I^(-(n:ℤ))*Complex.Gamma (1/2-(s:ℂ)-((n+1:ℕ):ℂ)) /
      (Complex.Gamma ((s:ℂ)+3/2)*Complex.Gamma (-(s:ℂ)-1/2)) *
      ((s:ℂ)*(2*(s:ℂ)+((n+1:ℕ):ℂ)))/(2*(Real.sqrt Real.pi:ℂ)) =
      Complex.I^n*((s:ℂ)*(2*(s:ℂ)+((n+1:ℕ):ℂ))) /
        (2*(Real.sqrt Real.pi:ℂ)*Complex.Gamma ((s:ℂ)+((n+1:ℕ):ℂ)+1/2)) := by
  have hshift := Gamma_source_negative_shift_ratio s hs n hnonpole
  have hpositive : Complex.Gamma ((s:ℂ)+((n+1:ℕ):ℂ)+1/2) =
      (ascPochhammer ℂ n).eval ((s:ℂ)+3/2)*Complex.Gamma ((s:ℂ)+3/2) := by
    rw [show (s:ℂ)+((n+1:ℕ):ℂ)+1/2=((s:ℂ)+3/2)+(n:ℂ) by push_cast; ring]
    exact Gamma_add_nat_of_re_pos _ (by norm_num; linarith) n
  rw [show (1/2:ℂ)-(s:ℂ)-((n+1:ℕ):ℂ)=-(s:ℂ)-1/2-(n:ℂ) by push_cast; ring]
  calc
    _ = (Complex.I^(-(n:ℤ)) *
        (Complex.Gamma (-(s:ℂ)-1/2-(n:ℂ))/Complex.Gamma (-(s:ℂ)-1/2))) *
      (((s:ℂ)*(2*(s:ℂ)+((n+1:ℕ):ℂ)))/
        (2*(Real.sqrt Real.pi:ℂ)*Complex.Gamma ((s:ℂ)+3/2))) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = (Complex.I^(-(n:ℤ))*(-1:ℂ)^n)*
      ((s:ℂ)*(2*(s:ℂ)+((n+1:ℕ):ℂ))) /
      (2*(Real.sqrt Real.pi:ℂ)*
        ((ascPochhammer ℂ n).eval ((s:ℂ)+3/2)*Complex.Gamma ((s:ℂ)+3/2))) := by
      rw [hshift]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by rw [I_neg_nat_mul_neg_one_pow, hpositive]

/-- The printed prefactor is exactly the regular coefficient used in the
actual moment identity. No equality of the totalized quotients at poles is
asserted. -/
theorem printedEq37_prefactor_eq_regular (s : ℝ) (hs : 0<s) (n : ℕ)
    (hnonpole : ∀ m : ℕ, (s:ℂ)+1/2 ≠ (m:ℂ)) :
    Complex.I^(-(n:ℤ))*Complex.Gamma (1/2-(s:ℂ)-((n+1:ℕ):ℂ)) /
      (Complex.Gamma ((s:ℂ)+3/2)*Complex.Gamma (-(s:ℂ)-1/2)) *
      ((s:ℂ)*(2*(s:ℂ)+((n+1:ℕ):ℂ)))/(2*(Real.sqrt Real.pi:ℂ)) =
      Complex.I^n*Complex.ofReal (s*(2*s+((n:ℝ)+1)) /
        (2*Real.sqrt Real.pi*Real.Gamma (s+((n:ℝ)+1)+1/2))) := by
  rw [printedEq37_prefactor_eq_regular_complex s hs n hnonpole]
  have hg : (Real.Gamma (s+((n:ℝ)+1)+1/2):ℂ) =
      Complex.Gamma ((s:ℂ)+((n+1:ℕ):ℂ)+1/2) := by
    rw [←Complex.Gamma_ofReal]
    congr 1
    push_cast
    ring
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_one, Complex.ofReal_natCast, Complex.ofReal_ofNat]
  rw [hg]
  push_cast
  ring

end CauchyMoments
end
