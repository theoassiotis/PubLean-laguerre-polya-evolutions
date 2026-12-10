module

public import OrbitalBeta.Foundations.DunklRadialPolynomialOperators
public import OrbitalBeta.Foundations.DunklSymmetricCommutator
public import LaguerreGeneral.Internal.GeneralSecondOrderIntertwining

/-! Native strict-chamber first-order and radial link identities. The image
polynomial is supplied with its actual native integral representation. These
lemmas do not assume, or assert, the general orbital Bessel representation. -/
@[expose] public section
noncomputable section
open MvPolynomial MeasureTheory
open scoped BigOperators
namespace OrbitalBeta.Foundations
open LaguerreGeneral LaguerreGeneral.Internal

theorem laguerreGenerator_eq_twice_dunklRadial (N : ℕ) (κ : ℝ)
    (p : MvPolynomial (Fin N) ℝ) (hp : p.IsSymmetric)
    (x : Fin N → ℝ) (hx : Function.Injective x) :
    laguerreGeneratorExpr N (-2*((N : ℝ)-1)) κ (fun y => eval y p) x =
      2*eval x (dunklRadialOperator κ p) := by
  rw [LaguerreGeneral.laguerre_decomposition, dunklRadialOperator_apply,
    eval_dunklRadial_eq_b2Expr_sub_b1Expr N κ p hp x hx]
  ring

theorem nativeLink_firstPowerSum (N : ℕ) (κ : ℝ) (hκ : 0 < κ)
    (p : MvPolynomial (Fin N) ℝ) (hp : p.IsSymmetric)
    (q : MvPolynomial (Fin (N+1)) ℝ) (hq : q.IsSymmetric)
    (himage : ∀ x : Fin (N+1) → ℝ, StrictMono x →
      dixonAndersonLinkExpr N κ (fun y => eval y p) x = eval x q)
    (x : Fin (N+1) → ℝ) (hx : StrictMono x) :
    eval x (∑ i : Fin (N+1), dunklPolynomial κ i q) =
      dixonAndersonLinkExpr N κ (fun y => eval y (∑ i : Fin N, dunklPolynomial κ i p)) x := by
  rw [eval_sum_dunklPolynomial_eq_b1Expr (N+1) κ q hq]
  have hc : b1Expr (N+1) (fun y => eval y q) x =
      b1Expr (N+1) (dixonAndersonLinkExpr N κ (fun y => eval y p)) x := by
    unfold b1Expr
    apply Finset.sum_congr rfl
    intro i _
    exact partialExpr_congr_on_isOpen (N+1) i _ (isOpen_strictChamber (N+1)) _ _
      (fun z hz => (himage z hz).symm) x hx
  rw [hc, b1_intertwining_symmetricPolynomial N κ hκ p hp x hx]
  unfold dixonAndersonLinkExpr
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun y => (eval_sum_dunklPolynomial_eq_b1Expr N κ p hp y).symm)

theorem nativeLink_radial (N : ℕ) (κ : ℝ) (hκ : 0 < κ)
    (p : MvPolynomial (Fin N) ℝ) (hp : p.IsSymmetric)
    (q : MvPolynomial (Fin (N+1)) ℝ) (hq : q.IsSymmetric)
    (himage : ∀ x : Fin (N+1) → ℝ, StrictMono x →
      dixonAndersonLinkExpr N κ (fun y => eval y p) x = eval x q)
    (x : Fin (N+1) → ℝ) (hx : StrictMono x) :
    eval x (dunklRadialOperator κ q) =
      dixonAndersonLinkExpr N κ (fun y => eval y (dunklRadialOperator κ p)) x := by
  let d : ℝ := -2*((N : ℝ)-1)
  have hd : d-2 = -2*(((N+1 : ℕ) : ℝ)-1) := by dsimp [d]; push_cast; ring
  have hc := (generators_congr_on_isOpen (N+1) (d-2) κ 0 0 _
    (isOpen_strictChamber (N+1)) _ _ himage x hx).1
  have h := laguerre_intertwining_symmetricPolynomial_of_pos N κ hκ d p hp x hx
  rw [hc, hd, laguerreGenerator_eq_twice_dunklRadial (N+1) κ q hq x hx.injective] at h
  have hi : dixonAndersonLinkExpr N κ
      (laguerreGeneratorExpr N d κ (fun y => eval y p)) x =
      2*dixonAndersonLinkExpr N κ (fun y => eval y (dunklRadialOperator κ p)) x := by
    unfold dixonAndersonLinkExpr
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact (dixonAndersonMeasureExpr_ae_injective N κ x hx).mono
      (fun y hy => laguerreGenerator_eq_twice_dunklRadial N κ p hp y hy)
  rw [hi] at h
  linarith

end OrbitalBeta.Foundations
