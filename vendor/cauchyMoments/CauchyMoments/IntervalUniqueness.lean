/-
Private formalisation of Assiotis--Bedert--Gunes--Soor, arXiv:2009.04752v2.
-/
module

public import CauchyMoments.PolynomialUniqueness
public import CauchyMoments.IntervalRecurrence

/-!
# Polynomial uniqueness on intervals

These are strengthened real-polynomial forms of the uniqueness assertion in
Lemma 4.2. The recurrence is assumed on a positive-length open interval. Exact
degree assumptions are unnecessary: degree rigidity is proved internally.
Existence of a nonzero solution is not asserted here.
-/

public section

open Polynomial

namespace CauchyMoments

/-- Two polynomial solutions of equation (35) on a nonempty open interval are
proportional, provided the reference solution is nonzero. -/
theorem exists_eq_smul_of_recurrence_on_Ioo
    (s : ℝ) (N : ℕ) (p q : ℝ[X]) (hs : 0 < s) (hN : 0 < N)
    {a b : ℝ} (hab : a < b) (hq0 : q ≠ 0)
    (hp : ∀ x ∈ Set.Ioo a b,
      (2 * x + 4) * (2 * s + 2 * x + 3) * p.eval (x + 1) +
        2 * x * (2 * x + 1 - 2 * s) * p.eval (x - 1) =
      2 * (2 * (N : ℝ) * ((N : ℝ) + 2 * s) + (2 * x + 2) ^ 2) * p.eval x)
    (hq : ∀ x ∈ Set.Ioo a b,
      (2 * x + 4) * (2 * s + 2 * x + 3) * q.eval (x + 1) +
        2 * x * (2 * x + 1 - 2 * s) * q.eval (x - 1) =
      2 * (2 * (N : ℝ) * ((N : ℝ) + 2 * s) + (2 * x + 2) ^ 2) * q.eval x) :
    ∃ c : ℝ, p = c • q := by
  exact exists_eq_smul_of_differenceOperator_eq_zero s N p q hs hN
    (differenceOperator_eq_zero_of_recurrence_on_Ioo s N p hab hp)
    (differenceOperator_eq_zero_of_recurrence_on_Ioo s N q hab hq) hq0

/-- The local-function form: polynomial representations on the outer interval
and the recurrence on a shifted inner interval imply proportionality on the
whole outer interval. No assertion is made outside that interval. -/
theorem exists_eqOn_smul_of_recurrence_eqOn_Ioo
    (s : ℝ) (N : ℕ) (p q : ℝ[X]) (f g : ℝ → ℝ)
    (hs : 0 < s) (hN : 0 < N) (hq0 : q ≠ 0)
    {r₁ r₂ a b : ℝ} (hab : a < b)
    (hinner : Set.Ioo a b ⊆ Set.Ioo (r₁ + 1) (r₂ - 1))
    (hfpoly : Set.EqOn f p.eval (Set.Ioo r₁ r₂))
    (hgpoly : Set.EqOn g q.eval (Set.Ioo r₁ r₂))
    (hfrec : ∀ x ∈ Set.Ioo a b,
      (2 * x + 4) * (2 * s + 2 * x + 3) * f (x + 1) +
        2 * x * (2 * x + 1 - 2 * s) * f (x - 1) =
      2 * (2 * (N : ℝ) * ((N : ℝ) + 2 * s) + (2 * x + 2) ^ 2) * f x)
    (hgrec : ∀ x ∈ Set.Ioo a b,
      (2 * x + 4) * (2 * s + 2 * x + 3) * g (x + 1) +
        2 * x * (2 * x + 1 - 2 * s) * g (x - 1) =
      2 * (2 * (N : ℝ) * ((N : ℝ) + 2 * s) + (2 * x + 2) ^ 2) * g x) :
    ∃ c : ℝ, Set.EqOn f (fun x => c * g x) (Set.Ioo r₁ r₂) := by
  obtain ⟨c, hc⟩ := exists_eq_smul_of_differenceOperator_eq_zero s N p q hs hN
    (differenceOperator_eq_zero_of_recurrence_eqOn_Ioo s N p f hab hinner hfpoly hfrec)
    (differenceOperator_eq_zero_of_recurrence_eqOn_Ioo s N q g hab hinner hgpoly hgrec) hq0
  refine ⟨c, ?_⟩
  intro x hx
  change f x = c * g x
  calc
    f x = p.eval x := hfpoly hx
    _ = (c • q).eval x := congrArg (fun r : ℝ[X] => r.eval x) hc
    _ = c * q.eval x := by simp only [Polynomial.smul_eq_C_mul,
      Polynomial.eval_mul, Polynomial.eval_C]
    _ = c * g x := congrArg (fun y : ℝ => c * y) (hgpoly hx).symm

end CauchyMoments

end
