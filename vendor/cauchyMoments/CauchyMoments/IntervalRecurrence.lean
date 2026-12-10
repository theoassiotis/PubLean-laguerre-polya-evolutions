/-
Private formalisation of Assiotis--Bedert--Gunes--Soor, arXiv:2009.04752v2.
-/
module

public import CauchyMoments.DifferenceOperator
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Linarith

/-!
# From a recurrence on an interval to a polynomial identity

The polynomial is evaluated at real arguments. The source's interval argument
requires an infinite set; every positive-length open real interval supplies one.
No degree assumption is needed for this bridge.
-/

public section

open Polynomial

namespace CauchyMoments

/-- Equation (35) on an infinite set implies the global polynomial identity. -/
theorem differenceOperator_eq_zero_of_recurrence_on_infinite_set
    (s : ℝ) (N : ℕ) (p : ℝ[X]) {S : Set ℝ} (hS : S.Infinite)
    (hrec : ∀ x ∈ S,
      (2 * x + 4) * (2 * s + 2 * x + 3) * p.eval (x + 1) +
        2 * x * (2 * x + 1 - 2 * s) * p.eval (x - 1) =
      2 * (2 * (N : ℝ) * ((N : ℝ) + 2 * s) + (2 * x + 2) ^ 2) * p.eval x) :
    differenceOperator s N p = 0 := by
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply hS.mono
  intro x hx
  change (differenceOperator s N p).eval x = 0
  rw [differenceOperator_eval]
  exact sub_eq_zero.mpr (hrec x hx)

/-- A positive-length open interval is enough to identify the residual polynomial. -/
theorem differenceOperator_eq_zero_of_recurrence_on_Ioo
    (s : ℝ) (N : ℕ) (p : ℝ[X]) {a b : ℝ} (hab : a < b)
    (hrec : ∀ x ∈ Set.Ioo a b,
      (2 * x + 4) * (2 * s + 2 * x + 3) * p.eval (x + 1) +
        2 * x * (2 * x + 1 - 2 * s) * p.eval (x - 1) =
      2 * (2 * (N : ℝ) * ((N : ℝ) + 2 * s) + (2 * x + 2) ^ 2) * p.eval x) :
    differenceOperator s N p = 0 := by
  exact differenceOperator_eq_zero_of_recurrence_on_infinite_set s N p
    (Set.Ioo_infinite hab) hrec

/-- The source only requires the function to be represented by a polynomial on
the outer interval. The shifted inner interval keeps all three arguments there. -/
theorem differenceOperator_eq_zero_of_recurrence_eqOn_Ioo
    (s : ℝ) (N : ℕ) (p : ℝ[X]) (f : ℝ → ℝ)
    {r₁ r₂ a b : ℝ} (hab : a < b)
    (hinner : Set.Ioo a b ⊆ Set.Ioo (r₁ + 1) (r₂ - 1))
    (hpoly : Set.EqOn f p.eval (Set.Ioo r₁ r₂))
    (hrec : ∀ x ∈ Set.Ioo a b,
      (2 * x + 4) * (2 * s + 2 * x + 3) * f (x + 1) +
        2 * x * (2 * x + 1 - 2 * s) * f (x - 1) =
      2 * (2 * (N : ℝ) * ((N : ℝ) + 2 * s) + (2 * x + 2) ^ 2) * f x) :
    differenceOperator s N p = 0 := by
  apply differenceOperator_eq_zero_of_recurrence_on_Ioo s N p hab
  intro x hx
  obtain ⟨hx₁, hx₂⟩ := hinner hx
  have h₀ : x ∈ Set.Ioo r₁ r₂ := ⟨by linarith, by linarith⟩
  have hplus : x + 1 ∈ Set.Ioo r₁ r₂ := ⟨by linarith, by linarith⟩
  have hminus : x - 1 ∈ Set.Ioo r₁ r₂ := ⟨by linarith, by linarith⟩
  simpa only [hpoly hplus, hpoly hminus, hpoly h₀] using hrec x hx

end CauchyMoments

end
