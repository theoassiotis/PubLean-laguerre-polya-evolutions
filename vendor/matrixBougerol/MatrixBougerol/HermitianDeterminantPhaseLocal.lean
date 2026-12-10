module

public import MatrixBougerol.HermitianDeterminantPhase

/-! A genuine local principal-log chart for the CONTINUOUS unwrapped
Hermitian determinant phase. The principal logarithm is used only for the
ratio to a fixed base determinant, equal to1 at that base point. -/

@[expose] public section

open Matrix Filter Set
open scoped BigOperators Topology Matrix.Norms.L2Operator
open CauchyMoments

namespace MatrixBougerol.HermitianDeterminantPhase

lemma normalized_div (z w : ℂ) (hz : z ≠ 0) (hw : w ≠ 0) :
    (z / (‖z‖ : ℂ)) / (w / (‖w‖ : ℂ)) =
      (z/w) / (‖z/w‖ : ℂ) := by
  have hzn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have hwn : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
  rw [norm_div, Complex.ofReal_div]
  field_simp

lemma exp_phase_sub_eq_normalized_ratio (N : ℕ) (H H₀ : HermitianMatrix N) :
    Complex.exp (((phase N H - phase N H₀ : ℝ) : ℂ) * Complex.I) =
      (determinant N H / determinant N H₀) / (‖determinant N H / determinant N H₀‖ : ℂ) := by
  rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub,
    exp_phase_eq_normalized_determinant, exp_phase_eq_normalized_determinant]
  exact normalized_div _ _ (determinant_ne_zero N H) (determinant_ne_zero N H₀)

lemma imag_log_of_normalized_exp {z : ℂ} {a : ℝ} (hz : z ≠ 0)
    (ha : -Real.pi < a) (ha' : a ≤ Real.pi)
    (hp : Complex.exp ((a : ℂ)*Complex.I) = z / (‖z‖ : ℂ)) : (Complex.log z).im = a := by
  have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have he : z = (‖z‖ : ℂ) * Complex.exp ((a : ℂ)*Complex.I) := by
    rw [hp, mul_div_cancel₀ _ hn]
  rw [he, Complex.log_ofReal_mul (norm_pos_iff.mpr hz) (Complex.exp_ne_zero _),
    Complex.log_exp (by simpa using ha) (by simpa using ha')]
  simp

/-- A genuine local branch identity. It remains valid at base points where
the whole determinant lies on the principal logarithm's branch cut. -/
theorem phase_sub_eq_imag_log_ratio_eventually (N : ℕ) (H₀ : HermitianMatrix N) :
    (fun H : HermitianMatrix N => phase N H - phase N H₀) =ᶠ[𝓝 H₀]
      (fun H => (Complex.log (determinant N H / determinant N H₀)).im) := by
  have hc : ContinuousAt (fun H : HermitianMatrix N => phase N H - phase N H₀) H₀ :=
    (continuous_phase N).continuousAt.sub continuousAt_const
  have hnear : ∀ᶠ H : HermitianMatrix N in 𝓝 H₀,
      -Real.pi < phase N H - phase N H₀ ∧ phase N H - phase N H₀ < Real.pi := by
    have hi : Ioo (-Real.pi) Real.pi ∈ 𝓝 (phase N H₀ - phase N H₀) := by
      rw [sub_self]
      exact Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos
    exact hc.eventually hi
  filter_upwards [hnear] with H hH
  exact (imag_log_of_normalized_exp
    (div_ne_zero (determinant_ne_zero N H) (determinant_ne_zero N H₀)) hH.1 hH.2.le
    (exp_phase_sub_eq_normalized_ratio N H H₀)).symm

end MatrixBougerol.HermitianDeterminantPhase
