module

public import MatrixBougerol.HermitianDeterminantPhaseDerivative

/-! Exact branch-correct logarithmic potential of the ACTUAL independently
defined finite Hua–Pickrell matrix weight. The spectral phase stays unwrapped. -/

@[expose] public section

open Matrix Filter Set
open scoped BigOperators Topology Matrix.Norms.L2Operator
open CauchyMoments

namespace MatrixBougerol.HermitianDeterminantPhase

lemma log_norm_determinant_eq_spectral_sum (N : ℕ) (H : HermitianMatrix N) :
    Real.log ‖determinant N H‖ =
      (1/2 : ℝ) * ∑ i : Fin N, Real.log (1 + (H.isHermitian.eigenvalues i)^2) := by
  rw [determinant_eq_spectral_prod, norm_prod]
  rw [Real.log_prod (fun i _ => by
    have hp : (0 : ℝ) < ‖1 + (H.isHermitian.eigenvalues i : ℂ)*Complex.I‖ := by
      rw [HuaPickrellMatrix.norm_one_add_mul_I]
      positivity
    exact hp.ne')]
  have hs (x : ℝ) : Real.log (Real.sqrt (1+x^2)) = Real.log (1+x^2)/2 :=
    Real.log_sqrt (by positivity)
  simp_rw [HuaPickrellMatrix.norm_one_add_mul_I, hs]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The actual positive matrix weight's logarithm is expressed through
log-modulus of the determinant and the CONTINUOUS unwrapped spectral phase.
This never substitutes a principal power or global principal Logdet. -/
theorem log_matrixWeight_eq_potential (s : ℂ) (N : ℕ) (H : HermitianMatrix N) :
    Real.log (HuaPickrellMatrix.matrixWeight s N H) =
      (-2 * (s.re + (N : ℝ))) * Real.log ‖determinant N H‖ + 2*s.im*phase N H := by
  rw [HuaPickrellMatrix.matrixWeight_eq_prod]
  rw [Real.log_prod (fun i _ => (scalarWeight_pos s N (H.isHermitian.eigenvalues i)).ne')]
  simp_rw [scalarWeight_eq_exp, Real.log_exp]
  rw [log_norm_determinant_eq_spectral_sum, phase_eq_spectral_sum]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

end MatrixBougerol.HermitianDeterminantPhase
