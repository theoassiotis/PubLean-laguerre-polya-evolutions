module

public import LaguerreGeneral.Internal.SymmetricGenerators
public import LaguerreGeneral.Internal.GeneratorIntegrability
import Mathlib.Tactic

public section

open scoped BigOperators
open MeasureTheory MvPolynomial

namespace LaguerreGeneral.Internal

/-- The actual links of both lower-dimensional generator integrands have
symmetric polynomial representatives on every signed strict chamber. -/
lemma exists_link_of_generator_polynomials (n : ℕ) (θ : ℝ) (hθ : 0 < θ) (d a b : ℝ)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) :
    ∃ R S : MvPolynomial (Fin (n + 1)) ℝ, R.IsSymmetric ∧ S.IsSymmetric ∧
      ∀ x : Fin (n + 1) → ℝ, StrictMono x →
        dixonAndersonLinkExpr n θ (laguerreGeneratorExpr n d θ (fun y => MvPolynomial.eval y p)) x =
            MvPolynomial.eval x R ∧
          dixonAndersonLinkExpr n θ (jacobiGeneratorExpr n a b θ (fun y => MvPolynomial.eval y p)) x =
            MvPolynomial.eval x S := by
  obtain ⟨L, J, hLs, hJs, hrep⟩ := exists_symmetric_generator_polynomials n d θ a b p hp
  obtain ⟨R, hRs, _, hR⟩ := dixonAnderson_symmetricPolynomial_image_of_pos n θ hθ L hLs
  obtain ⟨S, hSs, _, hS⟩ := dixonAnderson_symmetricPolynomial_image_of_pos n θ hθ J hJs
  refine ⟨R, S, hRs, hSs, ?_⟩
  intro x hx
  have hL : dixonAndersonLinkExpr n θ (laguerreGeneratorExpr n d θ (fun y => MvPolynomial.eval y p)) x =
      dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y L) x := by
    apply integral_congr_ae
    exact (dixonAndersonMeasureExpr_ae_injective n θ x hx).mono (fun y hy => (hrep y hy).1)
  have hJ : dixonAndersonLinkExpr n θ (jacobiGeneratorExpr n a b θ (fun y => MvPolynomial.eval y p)) x =
      dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y J) x := by
    apply integral_congr_ae
    exact (dixonAndersonMeasureExpr_ae_injective n θ x hx).mono (fun y hy => (hrep y hy).2)
  exact ⟨hL.trans (hR x hx), hJ.trans (hS x hx)⟩




lemma exists_intertwining_side_polynomials (n : ℕ) (θ : ℝ) (hθ : 0 < θ) (d a b : ℝ)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) :
    ∃ A B C D : MvPolynomial (Fin (n + 1)) ℝ,
      A.IsSymmetric ∧ B.IsSymmetric ∧ C.IsSymmetric ∧ D.IsSymmetric ∧
        ∀ x : Fin (n + 1) → ℝ, StrictMono x →
          laguerreGeneratorExpr (n + 1) (d - 2) θ
              (dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y p)) x = MvPolynomial.eval x A ∧
          dixonAndersonLinkExpr n θ (laguerreGeneratorExpr n d θ (fun y => MvPolynomial.eval y p)) x =
              MvPolynomial.eval x B ∧
          jacobiGeneratorExpr (n + 1) (a - 1) (b - 1) θ
              (dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y p)) x = MvPolynomial.eval x C ∧
          dixonAndersonLinkExpr n θ (jacobiGeneratorExpr n a b θ (fun y => MvPolynomial.eval y p)) x =
              MvPolynomial.eval x D := by
  obtain ⟨q, hqs, _, hq⟩ := dixonAnderson_symmetricPolynomial_image_of_pos n θ hθ p hp
  obtain ⟨A, C, hAs, hCs, hleft⟩ :=
    exists_symmetric_generator_polynomials (n + 1) (d - 2) θ (a - 1) (b - 1) q hqs
  obtain ⟨B, D, hBs, hDs, hright⟩ := exists_link_of_generator_polynomials n θ hθ d a b p hp
  refine ⟨A, B, C, D, hAs, hBs, hCs, hDs, ?_⟩
  intro x hx
  have hcongr := generators_congr_on_isOpen (n + 1) (d - 2) θ (a - 1) (b - 1) _
    (isOpen_strictChamber (n + 1)) (dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y p))
    (fun y => MvPolynomial.eval y q) (fun y hy => hq y hy) x hx
  exact ⟨hcongr.1.trans (hleft x hx.injective).1, (hright x hx).1,
    hcongr.2.trans (hleft x hx.injective).2, (hright x hx).2⟩

end LaguerreGeneral.Internal
