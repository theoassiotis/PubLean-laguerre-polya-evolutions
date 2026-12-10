import GLNSpde.Entire.GLFiniteLogarithmicMartingales
import GLNSpde.Entire.ContourDerivativeMartingale

/-! Exact common-stop receiving statements for the nonreal logarithmic
tests of Proposition 2.19 on the actual entire path law. -/

noncomputable section

open MeasureTheory

namespace GLNSpde
open Draft

local notation "glμ[" θ "," v "]" =>
  (positiveCanonicalPathLaw (glBoundaryPathFamily θ v) : Measure (Path LPPlus))

set_option maxHeartbeats 600000 in
/-- Joint canonical measurability and Proposition 2.19 give a true
nonreal logarithmic martingale at any supplied bounded common stop. -/
theorem glNonrealStoppedLogResidual_martingale (θ : ℝ) (v : UpsilonPlus) (z : ℂ) (hz : z.im ≠ 0)
    {τ : Path LPPlus → WithTop Time} (hτ : IsStoppingTime pathFiltration τ) (B : ℝ)
    (hB : ∀ᵐ p ∂glμ[θ, v], ∀ t : Time, (t : WithTop Time) ≤ τ p → ‖glLogResidual θ z t p‖ ≤ B) :
    Martingale (stoppedProcess (glLogResidual θ z) τ) pathFiltration glμ[θ, v] := by
  have hA : StronglyAdapted pathFiltration (glLogResidual θ z) := fun t =>
    (measurable_glLogResidual θ z hz t).stronglyMeasurable
  have hC (p : Path LPPlus) : Continuous (fun t => glLogResidual θ z t p) := by
    let J (t : Time) : Path LPPlus × Time := (p,t)
    have hJ : Continuous J := continuous_const.prodMk continuous_id
    change Continuous ((fun q : Path LPPlus × Time => glLogResidual θ z q.2 q.1) ∘ J)
    exact (continuous_glLogResidual_joint θ z hz).comp hJ
  have hM : isComplexLocalMartingale glμ[θ, v] pathFiltration (glLogResidual θ z) :=
    (proposition219_proved θ v).1 z hz
  exact martingale_stoppedComplexLocal_of_ae_uniformBound hA hC hM hτ B hB

set_option maxHeartbeats 600000 in
/-- The same supplied common stop works for the literal bilinear
compensated product, including equal nonreal spectral arguments. -/
theorem glNonrealStoppedLogCompensatedBracket_martingale (θ : ℝ) (v : UpsilonPlus)
    (z w : ℂ) (hz : z.im ≠ 0) (hw : w.im ≠ 0)
    {τ : Path LPPlus → WithTop Time} (hτ : IsStoppingTime pathFiltration τ) (B : ℝ)
    (hB : ∀ᵐ p ∂glμ[θ, v], ∀ t : Time, (t : WithTop Time) ≤ τ p →
      ‖glLogCompensatedBracket θ z w t p‖ ≤ B) :
    Martingale (stoppedProcess (glLogCompensatedBracket θ z w) τ) pathFiltration glμ[θ, v] := by
  have hA : StronglyAdapted pathFiltration (glLogCompensatedBracket θ z w) := fun t =>
    (measurable_glLogCompensatedBracket θ z w hz hw t).stronglyMeasurable
  have hC (p : Path LPPlus) : Continuous (fun t => glLogCompensatedBracket θ z w t p) := by
    let J (t : Time) : Path LPPlus × Time := (p,t)
    have hJ : Continuous J := continuous_const.prodMk continuous_id
    change Continuous ((fun q : Path LPPlus × Time => glLogCompensatedBracket θ z w q.2 q.1) ∘ J)
    exact (continuous_glLogCompensatedBracket_joint θ z w hz hw).comp hJ
  have hM : isComplexLocalMartingale glμ[θ, v] pathFiltration (glLogCompensatedBracket θ z w) :=
    (proposition219_proved θ v).2 z w hz hw
  exact martingale_stoppedComplexLocal_of_ae_uniformBound hA hC hM hτ B hB

end GLNSpde
