module

public import OrbitalBeta.Foundations.OrbitalPolynomialMomentDuality
public import OrbitalBeta.Foundations.CoherentPolynomialIntegrability

/-! Actual coherent row-moment recovery under a specified whole iid diagonal
law. Genuine polynomial integrability supplies unbounded kernel Fubini. No
moment determinacy or principal classification is assumed in this module. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory MvPolynomial
namespace OrbitalBeta.Foundations
open Draft

/-- Equal whole diagonal laws give equal finite diagonal-polynomial integrals.
This pushforward identity does not assert polynomial integrability on its own. -/
theorem integral_eval_diagonal_eq_of_diagonalLaw_eq (P Q : Draft.Law)
    (hd : diagonalLaw P = diagonalLaw Q) (k : ℕ) (p : MvPolynomial (Fin (k+1)) ℝ) :
    (∫ a : Draft.Array, eval (fun i : Fin (k+1) => diagonal a i.val) p ∂(P : Measure Draft.Array)) =
      ∫ a : Draft.Array, eval (fun i : Fin (k+1) => diagonal a i.val) p ∂(Q : Measure Draft.Array) := by
  have h := congrArg (Measure.map (initialCoordinates k)) hd
  rw [map_initialCoordinates_diagonalLaw, map_initialCoordinates_diagonalLaw] at h
  have he := congrArg (fun ρ : Measure (Fin (k+1) → ℝ) => ∫ x, eval x p ∂ρ) h
  have hm : Measurable (fun a : Draft.Array => fun i : Fin (k+1) => diagonal a i.val) :=
    Measurable.of_eval fun i => measurable_diagonal i.val
  rw [integral_map hm.aemeasurable (MvPolynomial.continuous_eval p).aestronglyMeasurable,
    integral_map hm.aemeasurable (MvPolynomial.continuous_eval p).aestronglyMeasurable] at he
  exact he

/-- The actual coherent row polynomial integral is recovered from the explicit
finite diagonal polynomial, with the actual iid law supplying every unbounded
integrability premise of the coherent-prefix disintegration. -/
theorem coherent_integral_eval_row_eq_diagonal_moment (t : PositiveTheta)
    (M : Draft.Law) (hc : Coherent (OrbitalBeta.dixonAnderson (.finite t)) M)
    (ω : Omega) (hd : diagonalLaw M = iidDiagonalLaw t ω) (k n : ℕ)
    (p : MvPolynomial (Fin (k+1)) ℝ) (hp : p.IsHomogeneous n) (hps : p.IsSymmetric) :
    (∫ b : Row (k+1), eval b.val p ∂(lawRowMarginals M k : Measure (Row (k+1)))) =
      ∫ a : Draft.Array, eval (fun i : Fin (k+1) => diagonal a i.val)
        (orbitalMomentDualPolynomial t.val p n) ∂(M : Measure Draft.Array) := by
  let R := orbitalMomentDualPolynomial t.val p n
  have hi := coherent_integrable_eval_prefixDiagonal_of_iid_diagonalLaw t M hc ω hd k R
  have hi' := hi
  rw [Measure.comp_eq_comp_const_apply] at hi'
  have hF := Kernel.integral_comp hi'
  simp only [Kernel.const_apply] at hF
  change (∫ a, eval (prefixDiagonalVector k a) R ∂(orbitalBetaPrefix (.finite t) k ∘ₘ
    (lawRowMarginals M k : Measure (Row (k+1))))) =
      ∫ b : Row (k+1), (∫ a, eval (prefixDiagonalVector k a) R
        ∂orbitalBetaPrefix (.finite t) k b) ∂(lawRowMarginals M k : Measure (Row (k+1))) at hF
  have hinner (b : Row (k+1)) :
      (∫ a, eval (prefixDiagonalVector k a) R ∂orbitalBetaPrefix (.finite t) k b) = eval b.val p :=
    integral_orbitalMomentDualPolynomial t k b n p hp hps
  simp_rw [hinner] at hF
  have hprefix : orbitalBetaPrefix (.finite t) k ∘ₘ
      (lawRowMarginals M k : Measure (Row (k+1))) =
      Measure.map (arrayPrefix k) (M : Measure Draft.Array) :=
    (coherent_prefix_marginal (OrbitalBeta.dixonAnderson (.finite t)) M hc k).symm
  rw [hprefix, integral_map (f := fun a => eval (prefixDiagonalVector k a) R)
    (measurable_arrayPrefix k).aemeasurable
    (((MvPolynomial.continuous_eval R).comp (continuous_prefixDiagonalVector k)).aestronglyMeasurable)] at hF
  simpa only [prefixDiagonalVector_arrayPrefix] using hF.symm

/-- Actual coherent laws with the SAME whole iid diagonal law have equal
ALL real homogeneous symmetric row-polynomial moments, at every rank.
There is no moment-recovery, Fubini or integrability provider hypothesis. -/
theorem coherent_integral_eval_row_eq_of_iid_diagonalLaw (t : PositiveTheta)
    (P Q : Draft.Law)
    (hP : Coherent (OrbitalBeta.dixonAnderson (.finite t)) P)
    (hQ : Coherent (OrbitalBeta.dixonAnderson (.finite t)) Q)
    (ω : Omega) (hdP : diagonalLaw P = iidDiagonalLaw t ω)
    (hdQ : diagonalLaw Q = iidDiagonalLaw t ω) (k n : ℕ)
    (p : MvPolynomial (Fin (k+1)) ℝ) (hp : p.IsHomogeneous n) (hps : p.IsSymmetric) :
    (∫ b : Row (k+1), eval b.val p ∂(lawRowMarginals P k : Measure (Row (k+1)))) =
      ∫ b : Row (k+1), eval b.val p ∂(lawRowMarginals Q k : Measure (Row (k+1))) := by
  rw [coherent_integral_eval_row_eq_diagonal_moment t P hP ω hdP k n p hp hps,
    coherent_integral_eval_row_eq_diagonal_moment t Q hQ ω hdQ k n p hp hps]
  exact integral_eval_diagonal_eq_of_diagonalLaw_eq P Q (hdP.trans hdQ.symm) k _

end OrbitalBeta.Foundations
