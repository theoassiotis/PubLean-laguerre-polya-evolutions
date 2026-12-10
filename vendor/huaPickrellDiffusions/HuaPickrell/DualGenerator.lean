module

public import HuaPickrell.Statements
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The scalar eigenfunction and generator transform in the proof of Theorem 5.1. -/

public section

namespace HuaPickrell

theorem a_pos (x : ℝ) : 0 < a x := by
  unfold a
  positivity

theorem dualEigenfunction_eq_speed (s : ℂ) (n : ℕ) (x : ℝ) :
    dualEigenfunction s n x = speed s n x := by
  unfold dualEigenfunction dualSpeed speed
  push_cast
  change ((a x) ^ (s.re + ((n : ℝ) + 1) - 1) * Real.exp (-2 * s.im * Real.arctan x))⁻¹ =
    (a x) ^ (-s.re - (n : ℝ)) * Real.exp (2 * s.im * Real.arctan x)
  rw [mul_inv, ← Real.rpow_neg (a_pos x).le, ← Real.exp_neg]
  congr 2 <;> ring

theorem dualEigenfunction_pos (s : ℂ) (n : ℕ) (x : ℝ) :
    0 < dualEigenfunction s n x := by
  rw [dualEigenfunction_eq_speed]
  exact mul_pos (Real.rpow_pos_of_pos (a_pos x) _) (Real.exp_pos _)

private noncomputable def logSlope (s : ℂ) (n : ℕ) (x : ℝ) : ℝ :=
  (dualEigenvalue s n * x + 2 * s.im) / a x

private theorem hasDerivAt_a (x : ℝ) : HasDerivAt a (2 * x) x := by
  change HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * x) x
  simpa using ((hasDerivAt_id x).pow 2).const_add 1

private theorem hasDerivAt_eigenfunction (s : ℂ) (n : ℕ) (x : ℝ) :
    HasDerivAt (dualEigenfunction s n) (dualEigenfunction s n x * logSlope s n x) x := by
  have hexp :
      ∀ y : ℝ, dualEigenfunction s n y =
        Real.exp ((-s.re - (n : ℝ)) * Real.log (a y) + 2 * s.im * Real.arctan y) := by
    intro y
    rw [dualEigenfunction_eq_speed, speed]
    change (a y) ^ (-s.re - (n : ℝ)) * Real.exp _ = _
    rw [Real.rpow_def_of_pos (a_pos y), Real.exp_add]
    congr 2
    ring
  rw [funext hexp]
  have hlog := ((hasDerivAt_a x).log (a_pos x).ne').const_mul (-s.re - (n : ℝ))
  have hatan := (Real.hasDerivAt_arctan x).const_mul (2 * s.im)
  have hslope :
      logSlope s n x =
        (-s.re - (n : ℝ)) * (2 * x / a x) + 2 * s.im * (1 / a x) := by
    unfold logSlope dualEigenvalue
    field_simp [(a_pos x).ne']
    ring
  rw [hslope]
  exact (hlog.add hatan).exp

private theorem hasDerivAt_logSlope (s : ℂ) (n : ℕ) (x : ℝ) :
    HasDerivAt (logSlope s n) ((dualEigenvalue s n - 2 * x * logSlope s n x) / a x) x := by
  have hnum := ((hasDerivAt_id x).const_mul (dualEigenvalue s n)).add_const (2 * s.im)
  convert hnum.div (hasDerivAt_a x) (a_pos x).ne' using 1
  · rfl
  · simp only [id_eq, mul_one, logSlope]
    field_simp [(a_pos x).ne']

private theorem dualDrift_logSlope (s : ℂ) (n : ℕ) (x : ℝ) :
    dualDrift s (n + 1) x = 2 * x - a x * logSlope s n x := by
  unfold logSlope dualDrift dualEigenvalue
  rw [mul_div_cancel₀ _ (a_pos x).ne']
  push_cast
  ring

private theorem drift_logSlope (s : ℂ) (n : ℕ) (x : ℝ) :
    drift s n x = 2 * x + a x * logSlope s n x := by
  unfold logSlope drift dualEigenvalue
  rw [mul_div_cancel₀ _ (a_pos x).ne']
  ring

theorem dualGenerator_eigenfunction (s : ℂ) (n : ℕ) (x : ℝ) :
    dualGenerator s (n + 1) (dualEigenfunction s n) x =
      dualEigenvalue s n * dualEigenfunction s n x := by
  unfold dualGenerator
  rw [show deriv (dualEigenfunction s n) = fun y =>
      dualEigenfunction s n y * logSlope s n y from
        funext fun y => (hasDerivAt_eigenfunction s n y).deriv]
  have hsecond : deriv (fun y => dualEigenfunction s n y * logSlope s n y) x = _ :=
    ((hasDerivAt_eigenfunction s n x).mul (hasDerivAt_logSlope s n x)).deriv
  rw [hsecond, dualDrift_logSlope]
  field_simp [(a_pos x).ne']
  ring

theorem dualGenerator_doobTransform (s : ℂ) (n : ℕ) (x : ℝ)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) :
    dualGenerator s (n + 1) (fun y => dualEigenfunction s n y * f y) x /
      dualEigenfunction s n x - dualEigenvalue s n * f x = generator s n f x := by
  let h := dualEigenfunction s n
  have hh (y : ℝ) : HasDerivAt h (h y * logSlope s n y) y :=
    hasDerivAt_eigenfunction s n y
  have hf' (y : ℝ) : HasDerivAt f (deriv f y) y :=
    (hf.differentiable (by decide) y).hasDerivAt
  have hf'' : HasDerivAt (deriv f) (deriv (deriv f) x) x := by
    have hd : ContDiff ℝ 1 (deriv f) := hf.deriv'
    exact (hd.differentiable (by decide) x).hasDerivAt
  change dualGenerator s (n + 1) (fun y => h y * f y) x / h x -
    dualEigenvalue s n * f x = generator s n f x
  have heq : deriv (fun y => h y * f y) =
      fun y => (h y * logSlope s n y) * f y + h y * deriv f y :=
    funext fun y => ((hh y).mul (hf' y)).deriv
  have hsecond : deriv (fun y => (h y * logSlope s n y) * f y + h y * deriv f y) x = _ :=
    ((((hh x).mul (hasDerivAt_logSlope s n x)).mul (hf' x)).add
    ((hh x).mul hf'')).deriv
  unfold dualGenerator generator
  rw [heq, hsecond, dualDrift_logSlope, drift_logSlope]
  simp only [Pi.mul_apply]
  have hne : h x ≠ 0 := (dualEigenfunction_pos s n x).ne'
  field_simp [hne, (a_pos x).ne']
  ring

theorem dualGeneratorMilestone : DualGeneratorMilestone :=
  fun s n x => ⟨dualEigenfunction_pos s n x, dualGenerator_eigenfunction s n x,
    dualGenerator_doobTransform s n x⟩

/-- The eigenvalue shift that matches the two sides of the transformed kernel identity. -/
theorem eigenvalue_succ (s : ℂ) (n : ℕ) :
    eigenvalue s (n + 1) = eigenvalue s n + (n : ℝ) * dualEigenvalue s n := by
  unfold eigenvalue dualEigenvalue
  push_cast
  ring

end HuaPickrell
