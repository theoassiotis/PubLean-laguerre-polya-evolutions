module

public import OrbitalBeta.Foundations.FiniteBottomLaw
public import OrbitalBeta.Foundations.DirichletPolynomialMoments
public import Mathlib.Topology.Algebra.MvPolynomial

/-! An exact finite polynomial adapter for the actual Dixon–Anderson law.
Arbitrary polynomial observables of the lower row coefficients become ordinary
polynomials in the actual normalized Gamma weights. No branching identity is
assumed or asserted. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace OrbitalBeta.Foundations
open Draft

/-- A coefficient of the weighted deletion polynomial, as a weight polynomial. -/
def deletionCoefficientPolynomial {N : ℕ} (b : Row N) (k : ℕ) :
    MvPolynomial (Fin N) ℝ :=
  ∑ j, MvPolynomial.C
    ((∏ l ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (b.val l))).coeff k) *
      MvPolynomial.X j

lemma eval_deletionCoefficientPolynomial {N : ℕ} (b : Row N) (k : ℕ)
    (w : Fin N → ℝ) :
    MvPolynomial.eval w (deletionCoefficientPolynomial b k) = deletionCoefficients b w k := by
  simp only [deletionCoefficientPolynomial, map_sum, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X, deletionCoefficients, deletionPolynomial,
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Substitute the actual deletion coefficients into a lower coefficient observable. -/
def deletionObservablePolynomial {N : ℕ} (b : Row N) :
    MvPolynomial ℕ ℝ →ₐ[ℝ] MvPolynomial (Fin N) ℝ :=
  MvPolynomial.aeval (deletionCoefficientPolynomial b)

lemma eval_deletionObservablePolynomial {N : ℕ} (b : Row N)
    (p : MvPolynomial ℕ ℝ) (w : Fin N → ℝ) :
    MvPolynomial.eval w (deletionObservablePolynomial b p) =
      MvPolynomial.eval (deletionCoefficients b w) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [deletionObservablePolynomial]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp =>
    simp only [map_mul, deletionObservablePolynomial, MvPolynomial.aeval_X,
      MvPolynomial.eval_X, eval_deletionCoefficientPolynomial] at *
    rw [hp]

lemma integrable_eval_deletionCoefficients {N : ℕ} (hN : 0 < N)
    (t : PositiveTheta) (b : Row N) (p : MvPolynomial ℕ ℝ) :
    Integrable (fun w => MvPolynomial.eval (deletionCoefficients b w) p)
      (dirichletWeights N t) := by
  simpa only [eval_deletionObservablePolynomial] using
    integrable_eval_dirichletWeights hN t (deletionObservablePolynomial b p)

lemma integrable_eval_rowCoefficients_dixonAnderson (t : PositiveTheta) (n : ℕ)
    (b : Row (n+2)) (p : MvPolynomial ℕ ℝ) :
    Integrable (fun a => MvPolynomial.eval (rowCoefficients a) p)
      (OrbitalBeta.dixonAnderson (.finite t) n b) := by
  have hmap := ((OrbitalBeta.dixonAnderson_spec (.finite t)).2 n b).2
  have hm : Integrable (fun c : ℕ → ℝ => MvPolynomial.eval c p)
      (Measure.map rowCoefficients (OrbitalBeta.dixonAnderson (.finite t) n b)) := by
    rw [hmap]
    exact (integrable_map_measure p.continuous_eval.aestronglyMeasurable
      (measurable_deletionCoefficients b).aemeasurable).mpr
        (integrable_eval_deletionCoefficients (by omega) t b p)
  exact (integrable_map_measure p.continuous_eval.aestronglyMeasurable
    (measurable_rowCoefficients (n+1)).aemeasurable).mp hm

/-- Every polynomial lower coefficient observable under the actual link is exactly
its deletion-polynomial substitution under the actual normalized Gamma law.
The upper row is weakly ordered and may contain arbitrary signed entries or ties. -/
theorem integral_eval_rowCoefficients_dixonAnderson (t : PositiveTheta) (n : ℕ)
    (b : Row (n+2)) (p : MvPolynomial ℕ ℝ) :
    (∫ a, MvPolynomial.eval (rowCoefficients a) p
      ∂OrbitalBeta.dixonAnderson (.finite t) n b) =
      ∫ w, MvPolynomial.eval w (deletionObservablePolynomial b p)
        ∂dirichletWeights (n+2) t := by
  have hmap := ((OrbitalBeta.dixonAnderson_spec (.finite t)).2 n b).2
  have h := congrArg (fun μ : Measure (ℕ → ℝ) => ∫ c, MvPolynomial.eval c p ∂μ) hmap
  rw [integral_map (measurable_rowCoefficients (n+1)).aemeasurable
    p.continuous_eval.aestronglyMeasurable,
    integral_map (measurable_deletionCoefficients b).aemeasurable
    p.continuous_eval.aestronglyMeasurable] at h
  simpa only [eval_deletionObservablePolynomial, weightLaw] using h

/-- Explicit finite coefficient evaluation of every polynomial weight integral. -/
theorem integral_eval_dirichletWeights {N : ℕ} (hN : 0 < N) (t : PositiveTheta)
    (p : MvPolynomial (Fin N) ℝ) :
    (∫ w, MvPolynomial.eval w p ∂dirichletWeights N t) =
      ∑ d ∈ p.support, p.coeff d *
        (Real.Gamma ((N:ℝ)*t.val) /
          Real.Gamma ((N:ℝ)*t.val + (∑ i, d i : ℕ)) *
          ∏ i, Real.Gamma (t.val+d i) / Real.Gamma t.val) := by
  classical
  simp_rw [eval_eq_sum_monomials]
  rw [integral_finsetSum p.support (fun d _ =>
    (integrable_monomial_dirichletWeights hN t d).const_mul (p.coeff d))]
  simp only [integral_const_mul, integral_monomial_dirichletWeights hN t]

/-- A finite Gamma-sum formula for every polynomial coefficient observable under
one actual link. This is a proved algebraic reduction, not the missing Jack identity. -/
theorem integral_eval_rowCoefficients_dixonAnderson_eq_sum (t : PositiveTheta) (n : ℕ)
    (b : Row (n+2)) (p : MvPolynomial ℕ ℝ) :
    (∫ a, MvPolynomial.eval (rowCoefficients a) p
      ∂OrbitalBeta.dixonAnderson (.finite t) n b) =
      ∑ d ∈ (deletionObservablePolynomial b p).support,
        (deletionObservablePolynomial b p).coeff d *
          (Real.Gamma (((n+2:ℕ):ℝ)*t.val) /
            Real.Gamma (((n+2:ℕ):ℝ)*t.val + (∑ i, d i : ℕ)) *
            ∏ i, Real.Gamma (t.val+d i) / Real.Gamma t.val) := by
  rw [integral_eval_rowCoefficients_dixonAnderson,
    integral_eval_dirichletWeights (by omega)]

end OrbitalBeta.Foundations
