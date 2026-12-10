module

public import LaguerreGeneral.Internal.KernelBasics
public import LaguerrePilot.Frozen.Probability
public import LaguerrePilot.Frozen.Density
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

@[expose] public section

open scoped BigOperators ENNReal
open MeasureTheory Set

namespace LaguerreGeneral.Internal

/-- The two adjacent endpoint powers in one coordinate of the source density. -/
noncomputable def endpointWeight (θ a b t : ℝ) : ℝ :=
  |t - a| ^ (θ - 1) * |t - b| ^ (θ - 1)

lemma endpointWeight_nonneg (θ a b t : ℝ) : 0 ≤ endpointWeight θ a b t :=
  mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)

lemma endpointWeight_integrable (β θ a b : ℝ) (hβ : 1 ≤ β)
    (hθ : θ = β / 2) (ha : 0 ≤ a) (hab : a < b) :
    IntegrableOn (endpointWeight θ a b) (Icc a b) := by
  have ht : 0 < θ := by linarith only [hβ, hθ]
  let C := (Real.Gamma (2 * θ) / Real.Gamma θ ^ (2 : ℕ)) * (b - a) ^ (1 - 2 * θ)
  have hC : 0 < C := by
    apply mul_pos
    · exact div_pos (Real.Gamma_pos_of_pos (by positivity))
        (pow_pos (Real.Gamma_pos_of_pos ht) _)
    · exact Real.rpow_pos_of_pos (sub_pos.mpr hab) _
  have hd (t : ℝ) : LaguerrePilot.dixonAnderson21DensityExpr θ a b t =
      C * endpointWeight θ a b t := by
    unfold LaguerrePilot.dixonAnderson21DensityExpr endpointWeight C
    ring
  have hn (t : ℝ) : 0 ≤ LaguerrePilot.dixonAnderson21DensityExpr θ a b t := by
    rw [hd]
    exact mul_nonneg hC.le (endpointWeight_nonneg _ _ _ _)
  have hp : IsProbabilityMeasure
      ((volume.restrict (Ioo a b)).withDensity
        (fun t => ENNReal.ofReal (LaguerrePilot.dixonAnderson21DensityExpr θ a b t))) := by
    rw [← LaguerrePilot.affineBetaMeasure_eq_dixonAnderson21 β θ a b hβ hθ ha hab]
    exact LaguerrePilot.affineBetaMeasure_isProbabilityMeasure β θ a b hβ hθ
  let := hp
  have hpdf : Measurable (fun t => ENNReal.ofReal
      (LaguerrePilot.dixonAnderson21DensityExpr θ a b t)) := by
    unfold LaguerrePilot.dixonAnderson21DensityExpr
    fun_prop
  have htop : ∀ᵐ t ∂(volume.restrict (Ioo a b)),
      ENNReal.ofReal (LaguerrePilot.dixonAnderson21DensityExpr θ a b t) < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hi := (integrable_withDensity_iff hpdf htop).mp (integrable_const (1 : ℝ))
  simp only [one_mul] at hi
  have hrewrite (t : ℝ) :
      (ENNReal.ofReal (LaguerrePilot.dixonAnderson21DensityExpr θ a b t)).toReal =
        C * endpointWeight θ a b t := by rw [ENNReal.toReal_ofReal (hn t), hd]
  simp_rw [hrewrite] at hi
  have hw : Integrable (endpointWeight θ a b) (volume.restrict (Ioo a b)) :=
    (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hC.ne') _).mp hi
  exact (integrableOn_Icc_iff_integrableOn_Ioo).2 hw

/-- The tensor product of the adjacent endpoint weights is integrable on the entire box. -/
lemma endpointProduct_integrable (n : ℕ) (β θ : ℝ) (hβ : 1 ≤ β)
    (hθ : θ = β / 2) (x : Fin (n + 1) → ℝ)
    (hx0 : ∀ i, 0 ≤ x i) (hxs : StrictMono x) :
    Integrable (fun y : Fin n → ℝ =>
      ∏ i : Fin n, endpointWeight θ (x i.castSucc) (x i.succ) (y i))
      ((volume : Measure (Fin n → ℝ)).restrict (interlacingRegion n x)) := by
  rw [interlacingRegion_eq_pi, volume_pi, Measure.restrict_pi_pi]
  apply Integrable.fin_nat_prod
  intro i
  apply endpointWeight_integrable β θ _ _ hβ hθ (hx0 _)
  apply hxs
  exact Fin.castSucc_lt_succ

end LaguerreGeneral.Internal
