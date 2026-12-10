module

public import LaguerreGeneral.Internal.TranslationIntertwining
public import LaguerreGeneral.Internal.ComponentIntegrability
import Mathlib.Tactic

@[expose] public section

open MvPolynomial

namespace LaguerreGeneral.Internal

/-- The still-unproved shifted B2 commutation error; no vanishing property is assumed. -/
noncomputable def b2LinkError (n : ℕ) (θ : ℝ) (p : MvPolynomial (Fin n) ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  b2Expr (n + 1) θ (dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y p)) x -
    dixonAndersonLinkExpr n θ (b2Expr n θ (fun y => MvPolynomial.eval y p)) x -
    θ * b1Expr (n + 1) (dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y p)) x

/-- The still-unproved shifted Jack-differential commutation error. -/
noncomputable def jackLinkError (n : ℕ) (θ : ℝ) (p : MvPolynomial (Fin n) ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  jackDifferentialExpr (n + 1) θ (dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y p)) x -
    dixonAndersonLinkExpr n θ (jackDifferentialExpr n θ (fun y => MvPolynomial.eval y p)) x -
    2 * θ * b3Expr (n + 1) (dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y p)) x

/-- The full Laguerre residual is exactly twice the remaining B2 error. -/
lemma laguerre_intertwining_residual (n : ℕ) (θ : ℝ) (hθ : 0 < θ) (d : ℝ)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) (x : Fin (n + 1) → ℝ) (hx : StrictMono x) :
    laguerreGeneratorExpr (n + 1) (d - 2) θ (dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y p)) x -
      dixonAndersonLinkExpr n θ (laguerreGeneratorExpr n d θ (fun y => MvPolynomial.eval y p)) x =
        2 * b2LinkError n θ p x := by
  rw [LaguerreGeneral.laguerre_decomposition, link_laguerre_decomposition n θ hθ d p hp x hx,
    ← b1_intertwining_symmetricPolynomial n θ hθ p hp x hx]
  unfold b2LinkError
  ring

/-- The full Jacobi residual is twice B2 error minus twice Jack-differential error. -/
lemma jacobi_intertwining_residual (n : ℕ) (θ : ℝ) (hθ : 0 < θ) (a b : ℝ)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) (x : Fin (n + 1) → ℝ) (hx : StrictMono x) :
    jacobiGeneratorExpr (n + 1) (a - 1) (b - 1) θ
        (dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y p)) x -
      dixonAndersonLinkExpr n θ (jacobiGeneratorExpr n a b θ (fun y => MvPolynomial.eval y p)) x =
        2 * b2LinkError n θ p x - 2 * jackLinkError n θ p x := by
  rw [LaguerreGeneral.jacobi_decomposition, link_jacobi_decomposition n θ hθ a b p hp x hx,
    ← b1_intertwining_symmetricPolynomial n θ hθ p hp x hx,
    ← b3_intertwining_symmetricPolynomial n θ hθ p hp x hx]
  unfold b2LinkError jackLinkError
  ring

/-- An exact reduction of the two generator identities to vanishing of the two
second-order errors. Neither vanishing statement is proved or assumed here. -/
lemma generator_intertwinings_iff_secondOrder_errors (n : ℕ) (θ : ℝ) (hθ : 0 < θ) (d a b : ℝ)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) (x : Fin (n + 1) → ℝ) (hx : StrictMono x) :
    (laguerreGeneratorExpr (n + 1) (d - 2) θ (dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y p)) x =
        dixonAndersonLinkExpr n θ (laguerreGeneratorExpr n d θ (fun y => MvPolynomial.eval y p)) x ∧
      jacobiGeneratorExpr (n + 1) (a - 1) (b - 1) θ
          (dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y p)) x =
        dixonAndersonLinkExpr n θ (jacobiGeneratorExpr n a b θ (fun y => MvPolynomial.eval y p)) x) ↔
      b2LinkError n θ p x = 0 ∧ jackLinkError n θ p x = 0 := by
  have hL := laguerre_intertwining_residual n θ hθ d p hp x hx
  have hJ := jacobi_intertwining_residual n θ hθ a b p hp x hx
  constructor
  · rintro ⟨hLag, hJac⟩
    rw [hLag, sub_self] at hL
    rw [hJac, sub_self] at hJ
    constructor <;> linarith only [hL, hJ]
  · rintro ⟨hB, hD⟩
    rw [hB, mul_zero] at hL
    rw [hB, hD, mul_zero, sub_zero] at hJ
    exact ⟨sub_eq_zero.mp hL, sub_eq_zero.mp hJ⟩

end LaguerreGeneral.Internal
