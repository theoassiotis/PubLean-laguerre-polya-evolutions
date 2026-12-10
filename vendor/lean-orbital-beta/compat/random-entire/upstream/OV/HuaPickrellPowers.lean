module

public import OV.EnsembleDensities
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # Hua–Pickrell conjugate powers in the principal branch

The positive real density used in the application is proved equal to the
source's product of complex powers, including the sign of Im(s).
-/

@[expose] public section

open scoped ComplexConjugate

namespace OV.Ensembles

theorem arg_one_add_I_mul (x : ℝ) :
    Complex.arg (1 + Complex.I * (x : ℂ)) = Real.arctan x := by
  symm
  apply Real.arctan_eq_of_tan_eq
  · simp [Complex.tan_arg]
  · exact abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by norm_num)))

theorem log_norm_one_add_I_mul (x : ℝ) :
    Real.log ‖1 + Complex.I * (x : ℂ)‖ = Real.log (1 + x ^ 2) / 2 := by
  have hn : ‖1 + Complex.I * (x : ℂ)‖ ^ 2 = 1 + x ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [sq]
  have hl := Real.log_pow ‖1 + Complex.I * (x : ℂ)‖ 2
  rw [hn] at hl
  norm_num at hl
  linarith

/-- Equality to the literal conjugate principal-complex-power density of
Section 4.2; in particular the real exponential has sign +2 Im(s) arctan(x). -/
theorem hpOneBody_eq_complexPowers (β : ℝ) (s : ℂ) (N : ℕ) (x : ℝ) :
    (hpOneBody β s N x : ℂ) =
      (1 + Complex.I * (x : ℂ)) ^ (-s - (hpShift β N : ℂ)) *
      (1 - Complex.I * (x : ℂ)) ^ (-conj s - (hpShift β N : ℂ)) := by
  have hz : (1 + Complex.I * (x : ℂ)) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have hz' : (1 - Complex.I * (x : ℂ)) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have hconj : (1 - Complex.I * (x : ℂ)) = conj (1 + Complex.I * (x : ℂ)) := by
    simp [sub_eq_add_neg]
  have harg : Complex.arg (1 + Complex.I * (x : ℂ)) ≠ Real.pi := by
    have h := (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr
      (Or.inl (by norm_num : 0 < (1 + Complex.I * (x : ℂ)).re)))).2
    linarith [Real.pi_pos]
  have he : Complex.log (1 + Complex.I * (x : ℂ)) * (-s - (hpShift β N : ℂ)) +
      Complex.log (1 - Complex.I * (x : ℂ)) * (-conj s - (hpShift β N : ℂ)) =
      ((Real.log (1 + x ^ 2) * (-(s.re + hpShift β N)) +
        2 * s.im * Real.arctan x : ℝ) : ℂ) := by
    rw [hconj, Complex.log_conj _ harg]
    apply Complex.ext <;>
      simp [Complex.mul_re, Complex.mul_im, Complex.log_re, Complex.log_im,
        arg_one_add_I_mul, log_norm_one_add_I_mul] <;> ring
  rw [Complex.cpow_def_of_ne_zero hz, Complex.cpow_def_of_ne_zero hz',
    ← Complex.exp_add, he]
  unfold hpOneBody
  rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add, Complex.ofReal_exp]

end OV.Ensembles
