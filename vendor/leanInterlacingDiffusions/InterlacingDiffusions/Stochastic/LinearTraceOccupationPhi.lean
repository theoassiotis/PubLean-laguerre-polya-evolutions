module

public import InterlacingDiffusions.Stochastic.LinearTraceOccupationAnalytic

/-! Literal φε(z)=sqrt(z²+ε²) and all derivative bounds used by the occupation
argument. The stochastic proof uses its constant-shifted version. -/

@[expose] public section
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic
namespace LinearTraceOccupation

lemma deriv_phi (ε z : ℝ) (hε : 0 < ε) :
    deriv (phi ε) z = softAbsoluteSlope ε z :=
  (hasDerivAt_phi ε z hε).deriv

lemma iteratedDeriv_two_phi (ε z : ℝ) (hε : 0 < ε) :
    iteratedDeriv 2 (phi ε) z = softAbsoluteCurvature ε z := by
  have he : deriv (phi ε) = softAbsoluteSlope ε := funext fun z => deriv_phi ε z hε
  rw [show (2 : ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one,he]
  exact (hasDerivAt_softAbsoluteSlope ε z hε).deriv

lemma deriv_phi_abs_le_one (ε z : ℝ) (hε : 0 < ε) : |deriv (phi ε) z| ≤ 1 := by
  rw [deriv_phi ε z hε]
  exact softAbsoluteSlope_abs_le_one ε z hε

lemma iteratedDeriv_two_phi_nonneg (ε z : ℝ) (hε : 0 < ε) :
    0 ≤ iteratedDeriv 2 (phi ε) z := by
  rw [iteratedDeriv_two_phi ε z hε]
  exact softAbsoluteCurvature_nonneg ε z

lemma iteratedDeriv_two_phi_zero (ε : ℝ) (hε : 0 < ε) :
    iteratedDeriv 2 (phi ε) 0 = 1 / ε := by
  rw [iteratedDeriv_two_phi ε 0 hε,curvature_zero ε hε]

lemma iteratedDeriv_two_phi_le (ε z : ℝ) (hε : 0 < ε) :
    iteratedDeriv 2 (phi ε) z ≤ 1 / ε := by
  rw [iteratedDeriv_two_phi ε z hε]
  exact softAbsoluteCurvature_le ε z hε

end LinearTraceOccupation
end InterlacingDiffusions.Stochastic
