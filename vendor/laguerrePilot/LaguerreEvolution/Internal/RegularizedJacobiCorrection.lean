module

public import LaguerreEvolution.Internal.JacobiNoiseRegularization
public import LaguerreEvolution.Internal.DyadicAbsoluteSign
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-! Actual different-noise-scale dyadic Itô corrections. The curvature cap
depends on the absolute-value resolution; the two-scale limit keeps that order. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

noncomputable def dyadicAbsoluteCurvatureCap (m : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (m + 1), 1 / absoluteScale (k + 1)) / (m + 1 : ℝ)

lemma dyadicAbsoluteCurvatureCap_nonneg (m : ℕ) : 0 ≤ dyadicAbsoluteCurvatureCap m := by
  exact div_nonneg (Finset.sum_nonneg fun k _ => (one_div_pos.mpr (absoluteScale_pos _)).le)
    (by positivity)

lemma dyadicAbsoluteCurvature_le_cap (m : ℕ) (z : ℝ) :
    dyadicAbsoluteCurvature m z ≤ dyadicAbsoluteCurvatureCap m := dyadicAbsoluteCurvature_le m z

lemma regularized_jacobi_absolute_correction_bound (m : ℕ) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η) (x y : ℝ) :
    0 ≤ dyadicAbsoluteCurvature m (x-y) *
      (jacobiNoiseRegularization ε x-jacobiNoiseRegularization η y)^2 ∧
    dyadicAbsoluteCurvature m (x-y) *
      (jacobiNoiseRegularization ε x-jacobiNoiseRegularization η y)^2 ≤
      24/(m+1 : ℝ)+12*(ε+η)*dyadicAbsoluteCurvatureCap m := by
  have hc := dyadicAbsoluteCurvature_nonneg m (x-y)
  refine ⟨mul_nonneg hc (sq_nonneg _),?_⟩
  calc
    _ ≤ dyadicAbsoluteCurvature m (x-y) * (12*|x-y|+12*(ε+η)) :=
      mul_le_mul_of_nonneg_left (jacobiNoiseRegularization_cross_sub_sq_le ε η hε hη x y) hc
    _ = 12*(|x-y| * dyadicAbsoluteCurvature m (x-y))+
        12*(ε+η)*dyadicAbsoluteCurvature m (x-y) := by ring
    _ ≤ 12*(2/(m+1 : ℝ))+12*(ε+η)*dyadicAbsoluteCurvatureCap m :=
      add_le_add (mul_le_mul_of_nonneg_left (dyadicAbsolute_weighted_curvature_le m (x-y)) (by norm_num))
        (mul_le_mul_of_nonneg_left (dyadicAbsoluteCurvature_le_cap m (x-y)) (by positivity))
    _ = _ := by ring

lemma regularized_jacobi_absolute_correction_integral_bound (m : ℕ) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η) (x y : ℝ≥0 → ℝ)
    (hxc : Continuous x) (hyc : Continuous y) (T : ℝ≥0) :
    0 ≤ (1/2 : ℝ)*(∫ r in Ioc (0 : ℝ) (T : ℝ),
      dyadicAbsoluteCurvature m (x r.toNNReal-y r.toNNReal)*
        (jacobiNoiseRegularization ε (x r.toNNReal)-jacobiNoiseRegularization η (y r.toNNReal))^2) ∧
    (1/2 : ℝ)*(∫ r in Ioc (0 : ℝ) (T : ℝ),
      dyadicAbsoluteCurvature m (x r.toNNReal-y r.toNNReal)*
        (jacobiNoiseRegularization ε (x r.toNNReal)-jacobiNoiseRegularization η (y r.toNNReal))^2) ≤
      (12/(m+1 : ℝ)+6*(ε+η)*dyadicAbsoluteCurvatureCap m)*T := by
  let q := fun r : ℝ => dyadicAbsoluteCurvature m (x r.toNNReal-y r.toNNReal)*
    (jacobiNoiseRegularization ε (x r.toNNReal)-jacobiNoiseRegularization η (y r.toNNReal))^2
  have hcont : Continuous q := by
    have hc : Continuous (dyadicAbsoluteCurvature m) := by
      have hf : iteratedDeriv 2 (dyadicAbsolute m) = dyadicAbsoluteCurvature m :=
        funext fun z => iteratedDeriv_two_dyadicAbsolute m z
      rw [← hf]
      exact (contDiff_dyadicAbsolute m).continuous_iteratedDeriv' 2
    exact ((hc.comp (hxc.sub hyc)).mul
      ((((jacobiNoiseRegularization_continuous ε).comp hxc).sub
        ((jacobiNoiseRegularization_continuous η).comp hyc)).pow 2)).comp continuous_real_toNNReal
  have hi : IntegrableOn q (Ioc (0 : ℝ) (T : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp (hcont.intervalIntegrable 0 T)
  have hq (r : ℝ) := regularized_jacobi_absolute_correction_bound m ε η hε hη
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

lemma regularized_jacobi_absolute_correction_integral_bound_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X Y : ℝ≥0 → Ω → ℝ)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) (ε η : ℝ) (hε : 0 ≤ ε) (hη : 0 ≤ η) :
    ∀ᵐ ω ∂P, ∀ m (T : ℝ≥0),
      0 ≤ (1/2 : ℝ)*(∫ r in Ioc (0 : ℝ) (T : ℝ),
        dyadicAbsoluteCurvature m (X r.toNNReal ω-Y r.toNNReal ω)*
          (jacobiNoiseRegularization ε (X r.toNNReal ω)-jacobiNoiseRegularization η (Y r.toNNReal ω))^2) ∧
      (1/2 : ℝ)*(∫ r in Ioc (0 : ℝ) (T : ℝ),
        dyadicAbsoluteCurvature m (X r.toNNReal ω-Y r.toNNReal ω)*
          (jacobiNoiseRegularization ε (X r.toNNReal ω)-jacobiNoiseRegularization η (Y r.toNNReal ω))^2) ≤
        (12/(m+1 : ℝ)+6*(ε+η)*dyadicAbsoluteCurvatureCap m)*T := by
  filter_upwards [hXc,hYc] with ω hx hy m T
  exact regularized_jacobi_absolute_correction_integral_bound m ε η hε hη _ _ hx hy T

lemma regularized_jacobi_correction_two_scale_small (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ m : ℕ, ∃ τ : ℝ, 0 < τ ∧ ∀ ε η : ℝ, 0 ≤ ε → 0 ≤ η → ε ≤ τ → η ≤ τ →
      24/(m+1 : ℝ)+12*(ε+η)*dyadicAbsoluteCurvatureCap m < ρ := by
  have hlim : Tendsto (fun m : ℕ => 24/(m+1 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero,mul_one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul 24
  obtain ⟨m,hm⟩ := (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < ρ/2 by positivity))).exists
  let C := dyadicAbsoluteCurvatureCap m
  have hC : 0 ≤ C := dyadicAbsoluteCurvatureCap_nonneg m
  let τ := ρ/(48*(C+1))
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  refine ⟨m,τ,hτ,?_⟩
  intro ε η _hε _hη he hh
  have hsum : ε+η ≤ 2*τ := by linarith only [he,hh]
  have heq : 48*(C+1)*τ=ρ := by dsimp only [τ]; field_simp
  have hterm : 12*(ε+η)*C < ρ/2 := by
    have hle := mul_le_mul_of_nonneg_right hsum hC
    nlinarith only [hle,heq,hτ]
  change 24/(m+1 : ℝ)+12*(ε+η)*C < ρ
  linarith only [hm,hterm]

end LaguerreGeneral.Internal
