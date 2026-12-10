module

public import LaguerreEvolution.Internal.JacobiItoCoefficients
public import LaguerreEvolution.Internal.DriftPrimitiveMesh
import Mathlib.Tactic

/-! Time-integrated polynomial generator identification uses distinct coordinates
only almost everywhere on positive time. It imposes no separation at time zero. -/

public section

open Set MeasureTheory
open scoped NNReal BigOperators

namespace LaguerreGeneral.Internal

lemma jacobi_polynomial_time_drift (n : ℕ) (a b θ : ℝ)
    (x : ℝ≥0 → Fin n → ℝ) (hc : Continuous x)
    (hx : ∀ t, x t ∈ Icc (0 : Fin n → ℝ) 1)
    (hsep : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Function.Injective (x r.toNNReal))
    (ha : ∀ i s t, IntervalIntegrable (fun r : ℝ => jacobiItoDrift n a b θ (x r.toNNReal) i) volume s t)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) (T : ℝ≥0) :
    (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ), vectorPartial (fun y => MvPolynomial.eval y p) i (x r.toNNReal) *
      jacobiItoDrift n a b θ (x r.toNNReal) i) +
    (1 / 2 : ℝ) * (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ),
      vectorSecondPartial (fun y => MvPolynomial.eval y p) i i (x r.toNNReal) *
        jacobiItoDiffusion (x r.toNNReal i) ^ 2) =
    ∫ r in Ioc (0 : ℝ) (T : ℝ), MvPolynomial.eval (x r.toNNReal) (jacobiPolynomialRepresentative n a b θ p hp) := by
  let f := fun y => MvPolynomial.eval y p
  have hf : ContDiff ℝ 2 f := polynomial_eval_contDiff n p 2
  let D := fun i (r : ℝ) => vectorPartial f i (x r.toNNReal) * jacobiItoDrift n a b θ (x r.toNNReal) i
  let Q := fun i (r : ℝ) => vectorSecondPartial f i i (x r.toNNReal) * jacobiItoDiffusion (x r.toNNReal i) ^ 2
  have hD (i) : IntegrableOn (D i) (Ioc (0 : ℝ) (T : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      ((ha i 0 T).continuousOn_mul ((((vectorPartial_continuous f hf i).comp hc).comp continuous_real_toNNReal).continuousOn))
  have hQ (i) : IntegrableOn (Q i) (Ioc (0 : ℝ) (T : ℝ)) := by
    have hcont := (((vectorSecondPartial_continuous f hf i i).comp hc).mul
      ((jacobiItoDiffusion_continuous.comp ((continuous_apply i).comp hc)).pow 2)).comp continuous_real_toNNReal
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp (hcont.intervalIntegrable 0 T)
  have hDs : IntegrableOn (fun r => ∑ i, D i r) (Ioc (0 : ℝ) (T : ℝ)) :=
    integrable_finsetSum _ (fun i _ => hD i)
  have hQs : IntegrableOn (fun r => ∑ i, Q i r) (Ioc (0 : ℝ) (T : ℝ)) :=
    integrable_finsetSum _ (fun i _ => hQ i)
  change (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ), D i r) +
    (1 / 2 : ℝ) * (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ), Q i r) = _
  calc
    _ = ∫ r in Ioc (0 : ℝ) (T : ℝ), (∑ i, D i r) + (1 / 2 : ℝ) * ∑ i, Q i r := by
      rw [integral_add hDs (hQs.const_mul _), integral_const_mul,
        integral_finsetSum _ (fun i _ => hD i), integral_finsetSum _ (fun i _ => hQ i)]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (show Ioc (0 : ℝ) (T : ℝ) ⊆ Ioi 0 from fun _ hr => hr.1) hsep] with r hr
      exact jacobi_polynomial_ito_representative n a b θ p hp (x r.toNNReal) (hx _) hr

end LaguerreGeneral.Internal
