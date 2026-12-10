module

public import LaguerreEvolution.Internal.LaguerreNoiseRegularization
public import LaguerreEvolution.Internal.RegularizedJacobiCorrection
public import LaguerreEvolution.Internal.DyadicAbsoluteSign
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-! Actual different-noise-scale dyadic Itô corrections. The curvature cap
depends on the absolute-value resolution; the two-scale limit keeps that order. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

lemma regularized_laguerre_absolute_correction_bound (R : ℝ) (m : ℕ) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η) (x y : ℝ) :
    0 ≤ dyadicAbsoluteCurvature m (x-y) *
      (laguerreNoiseRegularization R ε x-laguerreNoiseRegularization R η y)^2 ∧
    dyadicAbsoluteCurvature m (x-y) *
      (laguerreNoiseRegularization R ε x-laguerreNoiseRegularization R η y)^2 ≤
      24/(m+1 : ℝ)+12*(ε+η)*dyadicAbsoluteCurvatureCap m := by
  have hc := dyadicAbsoluteCurvature_nonneg m (x-y)
  refine ⟨mul_nonneg hc (sq_nonneg _),?_⟩
  calc
    _ ≤ dyadicAbsoluteCurvature m (x-y) * (12*|x-y|+12*(ε+η)) :=
      mul_le_mul_of_nonneg_left (laguerreNoiseRegularization_cross_sub_sq_le R ε η hε hη x y) hc
    _ = 12*(|x-y| * dyadicAbsoluteCurvature m (x-y))+
        12*(ε+η)*dyadicAbsoluteCurvature m (x-y) := by ring
    _ ≤ 12*(2/(m+1 : ℝ))+12*(ε+η)*dyadicAbsoluteCurvatureCap m :=
      add_le_add (mul_le_mul_of_nonneg_left (dyadicAbsolute_weighted_curvature_le m (x-y)) (by norm_num))
        (mul_le_mul_of_nonneg_left (dyadicAbsoluteCurvature_le_cap m (x-y)) (by positivity))
    _ = _ := by ring

lemma regularized_laguerre_absolute_correction_integral_bound (R : ℝ) (m : ℕ) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η) (x y : ℝ≥0 → ℝ)
    (hxc : Continuous x) (hyc : Continuous y) (T : ℝ≥0) :
    0 ≤ (1/2 : ℝ)*(∫ r in Ioc (0 : ℝ) (T : ℝ),
      dyadicAbsoluteCurvature m (x r.toNNReal-y r.toNNReal)*
        (laguerreNoiseRegularization R ε (x r.toNNReal)-laguerreNoiseRegularization R η (y r.toNNReal))^2) ∧
    (1/2 : ℝ)*(∫ r in Ioc (0 : ℝ) (T : ℝ),
      dyadicAbsoluteCurvature m (x r.toNNReal-y r.toNNReal)*
        (laguerreNoiseRegularization R ε (x r.toNNReal)-laguerreNoiseRegularization R η (y r.toNNReal))^2) ≤
      (12/(m+1 : ℝ)+6*(ε+η)*dyadicAbsoluteCurvatureCap m)*T := by
  let q := fun r : ℝ => dyadicAbsoluteCurvature m (x r.toNNReal-y r.toNNReal)*
    (laguerreNoiseRegularization R ε (x r.toNNReal)-laguerreNoiseRegularization R η (y r.toNNReal))^2
  have hcont : Continuous q := by
    have hc : Continuous (dyadicAbsoluteCurvature m) := by
      have hf : iteratedDeriv 2 (dyadicAbsolute m) = dyadicAbsoluteCurvature m :=
        funext fun z => iteratedDeriv_two_dyadicAbsolute m z
      rw [← hf]
      exact (contDiff_dyadicAbsolute m).continuous_iteratedDeriv' 2
    exact ((hc.comp (hxc.sub hyc)).mul
      ((((laguerreNoiseRegularization_continuous R ε).comp hxc).sub
        ((laguerreNoiseRegularization_continuous R η).comp hyc)).pow 2)).comp continuous_real_toNNReal
  have hi : IntegrableOn q (Ioc (0 : ℝ) (T : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp (hcont.intervalIntegrable 0 T)
  have hq (r : ℝ) := regularized_laguerre_absolute_correction_bound R m ε η hε hη
    (x r.toNNReal) (y r.toNNReal)
  have hn : 0 ≤ ∫ r in Ioc (0 : ℝ) (T : ℝ),q r := integral_nonneg fun r => (hq r).1
  have hb := integral_mono hi (integrable_const (24/(m+1 : ℝ)+12*(ε+η)*dyadicAbsoluteCurvatureCap m))
    (fun r => (hq r).2)
  rw [setIntegral_const,Real.volume_real_Ioc_of_le T.coe_nonneg,sub_zero,smul_eq_mul] at hb
  change 0 ≤ (1/2 : ℝ)*(∫ r in Ioc (0 : ℝ) (T : ℝ),q r) ∧ _
  refine ⟨by positivity,?_⟩
  have h := mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 1/2)
  convert h using 1
  ring

lemma regularized_laguerre_absolute_correction_integral_bound_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X Y : ℝ≥0 → Ω → ℝ)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) (R ε η : ℝ) (hε : 0 ≤ ε) (hη : 0 ≤ η) :
    ∀ᵐ ω ∂P, ∀ m (T : ℝ≥0),
      0 ≤ (1/2 : ℝ)*(∫ r in Ioc (0 : ℝ) (T : ℝ),
        dyadicAbsoluteCurvature m (X r.toNNReal ω-Y r.toNNReal ω)*
          (laguerreNoiseRegularization R ε (X r.toNNReal ω)-laguerreNoiseRegularization R η (Y r.toNNReal ω))^2) ∧
      (1/2 : ℝ)*(∫ r in Ioc (0 : ℝ) (T : ℝ),
        dyadicAbsoluteCurvature m (X r.toNNReal ω-Y r.toNNReal ω)*
          (laguerreNoiseRegularization R ε (X r.toNNReal ω)-laguerreNoiseRegularization R η (Y r.toNNReal ω))^2) ≤
        (12/(m+1 : ℝ)+6*(ε+η)*dyadicAbsoluteCurvatureCap m)*T := by
  filter_upwards [hXc,hYc] with ω hx hy m T
  exact regularized_laguerre_absolute_correction_integral_bound R m ε η hε hη _ _ hx hy T

end LaguerreGeneral.Internal
