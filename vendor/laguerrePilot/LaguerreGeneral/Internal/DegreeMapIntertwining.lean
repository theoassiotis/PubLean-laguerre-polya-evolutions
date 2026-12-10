module

public import LaguerreGeneral.Internal.DegreeLinearMaps
public import LaguerreGeneral.Internal.GeneralSecondOrderIntertwining
import Mathlib.Tactic

public section

open MvPolynomial

namespace LaguerreGeneral.Internal

/-- Restricting the proved source generator identity gives an actual finite-space
linear-map intertwiner, with all coordinate obligations discharged. -/
lemma laguerreDegreeLinearMap_intertwining (n k : ℕ) (θ : ℝ) (hθ : 0 < θ) (d : ℝ) :
    (laguerreDegreeLinearMap (n + 1) k (d - 2) θ).comp (linkDegreeLinearMap n k θ hθ) =
      (linkDegreeLinearMap n k θ hθ).comp (laguerreDegreeLinearMap n k d θ) := by
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  have hp := ((mem_symmetricDegreeSubmodule n k p.val).mp p.property).1
  let q := linkPolynomialRepresentative n θ hθ p.val hp
  let r := laguerrePolynomialRepresentative n d θ p.val hp
  have hq := linkPolynomialRepresentative_spec n θ hθ p.val hp
  have hr := laguerrePolynomialRepresentative_spec n d θ p.val hp
  change laguerrePolynomialRepresentative (n + 1) (d - 2) θ q hq.1 =
    linkPolynomialRepresentative n θ hθ r hr.1
  apply polynomial_eq_of_eq_on_strictChamber (n + 1)
  intro x hx
  rw [← (laguerrePolynomialRepresentative_spec (n + 1) (d - 2) θ q hq.1).2.2 x hx.injective,
    ← (linkPolynomialRepresentative_spec n θ hθ r hr.1).2.2 x hx]
  have hc := generators_congr_on_isOpen (n + 1) (d - 2) θ 0 0
    _ (isOpen_strictChamber (n + 1))
    (dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y p.val))
    (fun y => MvPolynomial.eval y q) (fun y hy => hq.2.2 y hy) x hx
  rw [← hc.1, laguerre_intertwining_symmetricPolynomial_of_pos n θ hθ d p.val hp x hx]
  apply MeasureTheory.integral_congr_ae
  exact (dixonAndersonMeasureExpr_ae_injective n θ x hx).mono
    (fun y hy => hr.2.2 y hy)

/-- Restricting the proved source generator identity gives an actual finite-space
linear-map intertwiner, with all coordinate obligations discharged. -/
lemma jacobiDegreeLinearMap_intertwining (n k : ℕ) (θ : ℝ) (hθ : 0 < θ) (a b : ℝ) :
    (jacobiDegreeLinearMap (n + 1) k (a - 1) (b - 1) θ).comp (linkDegreeLinearMap n k θ hθ) =
      (linkDegreeLinearMap n k θ hθ).comp (jacobiDegreeLinearMap n k a b θ) := by
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  have hp := ((mem_symmetricDegreeSubmodule n k p.val).mp p.property).1
  let q := linkPolynomialRepresentative n θ hθ p.val hp
  let r := jacobiPolynomialRepresentative n a b θ p.val hp
  have hq := linkPolynomialRepresentative_spec n θ hθ p.val hp
  have hr := jacobiPolynomialRepresentative_spec n a b θ p.val hp
  change jacobiPolynomialRepresentative (n + 1) (a - 1) (b - 1) θ q hq.1 =
    linkPolynomialRepresentative n θ hθ r hr.1
  apply polynomial_eq_of_eq_on_strictChamber (n + 1)
  intro x hx
  rw [← (jacobiPolynomialRepresentative_spec (n + 1) (a - 1) (b - 1) θ q hq.1).2.2 x hx.injective,
    ← (linkPolynomialRepresentative_spec n θ hθ r hr.1).2.2 x hx]
  have hc := generators_congr_on_isOpen (n + 1) 0 θ (a - 1) (b - 1)
    _ (isOpen_strictChamber (n + 1))
    (dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y p.val))
    (fun y => MvPolynomial.eval y q) (fun y hy => hq.2.2 y hy) x hx
  rw [← hc.2, jacobi_intertwining_symmetricPolynomial_of_pos n θ hθ a b p.val hp x hx]
  apply MeasureTheory.integral_congr_ae
  exact (dixonAndersonMeasureExpr_ae_injective n θ x hx).mono
    (fun y hy => hr.2.2 y hy)

end LaguerreGeneral.Internal
