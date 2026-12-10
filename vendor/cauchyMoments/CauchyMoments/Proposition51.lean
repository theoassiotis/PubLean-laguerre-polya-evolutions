module
public import CauchyMoments.GeneralizedCauchyEnsemble
public import CauchyMoments.GeneralizedCauchyKernelODE
public import CauchyMoments.CauchyDensityDerivatives

/-! Proposition 5.1: the actual one-point density satisfies the literal source
third-order differential equation on the full real parameter range s > -1/2. -/

public section
noncomputable section
open Polynomial
namespace CauchyMoments

theorem contDiff_generalizedCauchyOnePointDensity (s : ℝ) (N : ℕ) (hs : -1/2<s)
    (n : WithTop ℕ∞) : ContDiff ℝ n (generalizedCauchyOnePointDensity s N hs) :=
  contDiff_cauchyPolynomial _ _ n

theorem generalizedCauchyOnePointDensity_ode (s : ℝ) (N : ℕ) (hs : -1/2<s) (x : ℝ) :
    cauchyDensityDifferentialOperator s N (generalizedCauchyOnePointDensity s N hs) x=0 := by
  change cauchyDensityDifferentialOperator s N
    (fun t : ℝ => (generalizedCauchyKernelPolynomial s N hs).eval t*cauchyWeight (s+(N:ℝ)) t) x=0
  rw [cauchyDensityDifferentialOperator_conjugation,generalizedCauchyKernelPolynomial_ode,
    eval_zero,mul_zero]

/-- Proposition 5.1, equation (44), with actual analytic derivatives of the
actual one-point intensity, every real x, and the full source parameter range. -/
theorem proposition5_1 (s : ℝ) (N : ℕ) (hs : -1/2<s) (x : ℝ) :
    (1+x^2)^3*iteratedDeriv 3 (generalizedCauchyOnePointDensity s N hs) x+
      8*x*(1+x^2)^2*iteratedDeriv 2 (generalizedCauchyOnePointDensity s N hs) x+
      2*(1+x^2)*(3+2*(N:ℝ)*((N:ℝ)+2*s)+(7-2*s^2)*x^2)*
        iteratedDeriv 1 (generalizedCauchyOnePointDensity s N hs) x+
      4*x*(1+s^2+2*(N:ℝ)*((N:ℝ)+2*s)+(1-s^2)*x^2)*
        generalizedCauchyOnePointDensity s N hs x=0 :=
  generalizedCauchyOnePointDensity_ode s N hs x

theorem pseudoJacobiKernelDensity_ode (s : ℝ) (N : ℕ) (hs : 0<s) (x : ℝ) :
    cauchyDensityDifferentialOperator s N (pseudoJacobiKernelDensity s N hs) x=0 := by
  rw [←generalizedCauchyOnePointDensity_eq_positive s N hs]
  exact generalizedCauchyOnePointDensity_ode s N (by linarith) x

end CauchyMoments
end
