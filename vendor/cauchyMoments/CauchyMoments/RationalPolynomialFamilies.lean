/- Rational positive-parameter dependence of the explicit polynomial families. -/
module
public import CauchyMoments.PositiveRational
public import CauchyMoments.PseudoJacobiPolynomial
public import CauchyMoments.HahnDefinitions
public import CauchyMoments.RealMoment
import Mathlib.Tactic.Linarith

/-!
# Rational dependence of the actual finite polynomial families

All parameter families live on the strictly positive subtype. The literal
pseudo-Jacobi coefficients are rational functions there for every fixed
`n ≤ N` at `A = s + N`; their denominators are positive on this whole domain.
The same holds for the finite Hahn coefficients and their source prefactor.
Finite polynomial operations give coefficientwise rationality of the actual
pseudo-Jacobi, Gamma-shift basis, and real Hahn polynomial families.
No norm identity or assumed family-membership premise is used here.
-/

public section
noncomputable section
open Polynomial
namespace CauchyMoments

theorem pseudoJacobiPositive_admissible (N n : ℕ) (hn : n≤N) (s : PositiveParameter) :
    (n:ℝ)<s.val+(N:ℝ) := by
  have h : (n:ℝ)≤N := by exact_mod_cast hn
  linarith [s.property]

theorem rationalOnPositive_pseudoJacobiCoefficient (N n j : ℕ) (hn : n≤N) :
    RationalOnPositive (fun s : PositiveParameter =>
      pseudoJacobiCoefficient (s.val+(N:ℝ)) n j (pseudoJacobiPositive_admissible N n hn s)) := by
  have hb : RationalOnPositive (fun s : PositiveParameter => s.val+(N:ℝ)-(n:ℝ)+1/2) :=
    ((RationalOnPositive.parameter.add (RationalOnPositive.const (N:ℝ))).sub
      (RationalOnPositive.const (n:ℝ))).add (RationalOnPositive.const (1/2))
  have hd : RationalOnPositive (fun s : PositiveParameter =>
      (4:ℝ)^j*(j.factorial:ℝ)*(ascPochhammer ℝ j).eval (s.val+(N:ℝ)-(n:ℝ)+1/2)) :=
    ((RationalOnPositive.const ((4:ℝ)^j)).mul (RationalOnPositive.const (j.factorial:ℝ))).mul
      (RationalOnPositive.polynomial_eval (ascPochhammer ℝ j) hb)
  have hne (s : PositiveParameter) :
      (4:ℝ)^j*(j.factorial:ℝ)*(ascPochhammer ℝ j).eval (s.val+(N:ℝ)-(n:ℝ)+1/2)≠0 :=
    (pseudoJacobiCoefficient_denominator_pos _ _ _ (pseudoJacobiPositive_admissible N n hn s)).ne'
  simpa only [pseudoJacobiCoefficient] using
    (RationalOnPositive.const ((-1:ℝ)^j*(n.descFactorial (2*j):ℝ))).div hd hne

theorem rationalPolynomialOnPositive_pseudoJacobiPolynomial (N n : ℕ) (hn : n≤N) :
    RationalPolynomialOnPositive (fun s : PositiveParameter =>
      pseudoJacobiPolynomial (s.val+(N:ℝ)) n (pseudoJacobiPositive_admissible N n hn s)) := by
  unfold pseudoJacobiPolynomial
  apply RationalPolynomialOnPositive.finset_sum
  intro j _
  exact (RationalPolynomialOnPositive.C (rationalOnPositive_pseudoJacobiCoefficient N n j hn)).mul
    (RationalPolynomialOnPositive.const (X^(n-2*j)))

theorem rationalPolynomialOnPositive_realGammaMomentBasis (j r : ℕ) :
    RationalPolynomialOnPositive (fun s : PositiveParameter => realGammaMomentBasis s.val j r) := by
  unfold realGammaMomentBasis
  apply RationalPolynomialOnPositive.mul
  · exact RationalPolynomialOnPositive.const _
  · apply RationalPolynomialOnPositive.comp_left
    exact (RationalPolynomialOnPositive.C
      (RationalOnPositive.parameter.sub (RationalOnPositive.const (1/2)))).sub
        RationalPolynomialOnPositive.X

theorem rationalOnPositive_hahnCoefficient (n j : ℕ) :
    RationalOnPositive (fun s : PositiveParameter => hahnCoefficient s.val s.property n j) := by
  have hb : RationalOnPositive (fun s : PositiveParameter => (n:ℝ)+2*s.val+2) :=
    ((RationalOnPositive.const (n:ℝ)).add
      ((RationalOnPositive.const 2).mul RationalOnPositive.parameter)).add (RationalOnPositive.const 2)
  have hnumer : RationalOnPositive (fun s : PositiveParameter =>
      (ascPochhammer ℝ j).eval (-(n:ℝ))*(ascPochhammer ℝ j).eval ((n:ℝ)+2*s.val+2)) :=
    (RationalOnPositive.const _).mul (RationalOnPositive.polynomial_eval (ascPochhammer ℝ j) hb)
  have hd : RationalOnPositive (fun s : PositiveParameter =>
      (ascPochhammer ℝ j).eval 2*(ascPochhammer ℝ j).eval (s.val+3/2)*(j.factorial:ℝ)) :=
    ((RationalOnPositive.const _).mul (RationalOnPositive.polynomial_eval (ascPochhammer ℝ j)
      (RationalOnPositive.parameter.add (RationalOnPositive.const (3/2))))).mul
        (RationalOnPositive.const (j.factorial:ℝ))
  simpa only [hahnCoefficient] using hnumer.div hd (fun s => hahnCoefficient_denominator_ne_zero s.val s.property j)

theorem rationalOnPositive_hahnScale (n : ℕ) :
    RationalOnPositive (fun s : PositiveParameter => hahnScale s.val s.property n) := by
  have hnum : RationalOnPositive (fun s : PositiveParameter =>
      (ascPochhammer ℝ n).eval 2*(ascPochhammer ℝ n).eval (s.val+3/2)) :=
    (RationalOnPositive.const _).mul (RationalOnPositive.polynomial_eval (ascPochhammer ℝ n)
      (RationalOnPositive.parameter.add (RationalOnPositive.const (3/2))))
  simpa only [hahnScale] using hnum.div (RationalOnPositive.const (n.factorial:ℝ))
    (fun _ => by exact_mod_cast Nat.factorial_ne_zero n)

theorem rationalPolynomialOnPositive_hahnSeries (n : ℕ) :
    RationalPolynomialOnPositive (fun s : PositiveParameter => hahnSeries s.val s.property n) := by
  unfold hahnSeries
  apply RationalPolynomialOnPositive.finset_sum
  intro j _
  exact (RationalPolynomialOnPositive.C (rationalOnPositive_hahnCoefficient n j)).mul
    (RationalPolynomialOnPositive.const (risingBasis j))

theorem rationalPolynomialOnPositive_realHahnPolynomial (n : ℕ) :
    RationalPolynomialOnPositive (fun s : PositiveParameter => realHahnPolynomial s.val s.property n) := by
  unfold realHahnPolynomial
  exact (RationalPolynomialOnPositive.C (rationalOnPositive_hahnScale n)).mul
    (rationalPolynomialOnPositive_hahnSeries n)

end CauchyMoments
end
