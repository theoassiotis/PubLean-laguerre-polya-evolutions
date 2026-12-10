module

public import LaguerreGeneral.Internal.GeneratorDegreeBounds
import Mathlib.Tactic

public section

open MvPolynomial

namespace LaguerreGeneral.Internal

lemma exists_unique_laguerre_polynomial (n : ℕ) (d θ : ℝ)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) :
    ∃! q : MvPolynomial (Fin n) ℝ, q.IsSymmetric ∧ q.totalDegree ≤ p.totalDegree - 1 ∧
      ∀ x : Fin n → ℝ, Function.Injective x →
        laguerreGeneratorExpr n d θ (fun y => MvPolynomial.eval y p) x = MvPolynomial.eval x q := by
  obtain ⟨L, _, hLs, _, hLd, _, hrep⟩ := exists_symmetric_generator_polynomials_degree n d θ 0 0 p hp
  refine ⟨L, ⟨hLs, hLd, fun x hx => (hrep x hx).1⟩, ?_⟩
  intro q hq
  exact polynomial_eq_of_eq_on_strictChamber n q L
    (fun x hx => (hq.2.2 x hx.injective).symm.trans (hrep x hx.injective).1)

lemma exists_unique_jacobi_polynomial (n : ℕ) (a b θ : ℝ)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) :
    ∃! q : MvPolynomial (Fin n) ℝ, q.IsSymmetric ∧ q.totalDegree ≤ p.totalDegree ∧
      ∀ x : Fin n → ℝ, Function.Injective x →
        jacobiGeneratorExpr n a b θ (fun y => MvPolynomial.eval y p) x = MvPolynomial.eval x q := by
  obtain ⟨_, J, _, hJs, _, hJd, hrep⟩ := exists_symmetric_generator_polynomials_degree n 0 θ a b p hp
  refine ⟨J, ⟨hJs, hJd, fun x hx => (hrep x hx).2⟩, ?_⟩
  intro q hq
  exact polynomial_eq_of_eq_on_strictChamber n q J
    (fun x hx => (hq.2.2 x hx.injective).symm.trans (hrep x hx.injective).2)

lemma exists_unique_link_polynomial (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) :
    ∃! q : MvPolynomial (Fin (n + 1)) ℝ, q.IsSymmetric ∧ q.totalDegree ≤ p.totalDegree ∧
      ∀ x : Fin (n + 1) → ℝ, StrictMono x →
        dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y p) x = MvPolynomial.eval x q := by
  obtain ⟨q, hqs, hqd, hq⟩ := dixonAnderson_symmetricPolynomial_image_of_pos n θ hθ p hp
  refine ⟨q, ⟨hqs, hqd, hq⟩, ?_⟩
  intro r hr
  exact polynomial_eq_of_eq_on_strictChamber (n + 1) r q
    (fun x hx => (hr.2.2 x hx).symm.trans (hq x hx))

end LaguerreGeneral.Internal
