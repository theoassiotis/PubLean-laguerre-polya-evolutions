module

public import InverseWishart.Kernels
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! The weighted backward-shift differential operator in the proof of Proposition 2.1. -/

@[expose] public section

open scoped Polynomial

namespace InverseWishart

/-- The polynomial produced by moving the derivative from the rank-(N) weighted polynomial
to the rank-(N+1) weight. -/
noncomputable def besselBackwardShift (ν : ℝ) (N : ℕ) (p : ℝ[X]) : ℝ[X] :=
  Polynomial.X ^ 2 * p.derivative +
    (Polynomial.C (-ν - 2 * (N : ℝ)) * Polynomial.X + Polynomial.C 2) * p

theorem inverseLaguerreWeight_eq_sq_mul_succ (ν : ℝ) (N : ℕ) {x : ℝ} (hx : 0 < x) :
    inverseLaguerreWeight ν N x = x ^ 2 * inverseLaguerreWeight ν (N + 1) x := by
  unfold inverseLaguerreWeight
  change x ^ (-ν - 2 * (N : ℝ)) * Real.exp (-2 / x) =
    x ^ (2 : ℕ) * (x ^ (-ν - 2 * ((N + 1 : ℕ) : ℝ)) * Real.exp (-2 / x))
  rw [← mul_assoc, ← Real.rpow_natCast x 2, ← Real.rpow_add hx]
  congr 2
  push_cast
  ring

theorem hasDerivAt_inverseLaguerreWeight (ν : ℝ) (N : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (inverseLaguerreWeight ν N)
      (inverseLaguerreWeight ν (N + 1) x * ((-ν - 2 * (N : ℝ)) * x + 2)) x := by
  let a := -ν - 2 * (N : ℝ)
  let w := inverseLaguerreWeight ν (N + 1) x
  have hpow := Real.hasDerivAt_rpow_const (p := a) (Or.inl hx.ne')
  have hexp : HasDerivAt (fun t : ℝ => -(2 : ℝ) / t) (2 / x ^ 2) x := by
    convert (hasDerivAt_inv (𝕜 := ℝ) hx.ne').const_mul (-2 : ℝ) using 1
    · funext t
      exact div_eq_mul_inv _ _
    · simp only [div_eq_mul_inv]
      ring
  have hpw : x ^ (a - 1) * Real.exp (-2 / x) = x * w := by
    change x ^ (a - 1) * Real.exp (-2 / x) = x *
      (x ^ (-ν - 2 * ((N + 1 : ℕ) : ℝ)) * Real.exp (-2 / x))
    have hpower : x * x ^ (-ν - 2 * ((N + 1 : ℕ) : ℝ)) = x ^ (a - 1) := by
      calc
        _ = x ^ (1 : ℝ) * x ^ (-ν - 2 * ((N + 1 : ℕ) : ℝ)) := by rw [Real.rpow_one]
        _ = _ := by
          rw [← Real.rpow_add hx]
          congr 1
          dsimp [a]
          push_cast
          ring
    rw [← mul_assoc, hpower]
  have hd := hpow.mul hexp.exp
  convert hd using 1
  · rfl
  · change w * (a * x + 2) =
      a * x ^ (a - 1) * Real.exp (-2 / x) +
        x ^ a * (Real.exp (-2 / x) * (2 / x ^ 2))
    have hw2 : x ^ a * Real.exp (-2 / x) = x ^ 2 * w :=
      inverseLaguerreWeight_eq_sq_mul_succ ν N hx
    calc
      _ = a * (x * w) + 2 * w := by ring
      _ = _ := by
        rw [← hpw]
        calc
          _ = a * x ^ (a - 1) * Real.exp (-2 / x) + (x ^ 2 * w) * (2 / x ^ 2) := by
            field_simp [hx.ne']
          _ = _ := by rw [← hw2]; ring

/-- Proposition 2.1's weighted backward shift, before identifying the monic normalization. -/
theorem hasDerivAt_besselBackwardShift (ν : ℝ) (N : ℕ) (p : ℝ[X]) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => inverseLaguerreWeight ν N t * p.eval t)
      (inverseLaguerreWeight ν (N + 1) x * (besselBackwardShift ν N p).eval x) x := by
  have h := (hasDerivAt_inverseLaguerreWeight ν N hx).mul (p.hasDerivAt x)
  convert h using 1
  simp only [besselBackwardShift, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]
  rw [inverseLaguerreWeight_eq_sq_mul_succ ν N hx]
  ring

end InverseWishart
