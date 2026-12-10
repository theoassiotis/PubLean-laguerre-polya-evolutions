module

public import LaguerreEvolution.Internal.JacobiGapSensor
public import LaguerreEvolution.Internal.JacobiLogVandermondeGenerator
import Mathlib.Tactic

/-! Actual cutoff log-test Itô-rate lower bounds before the raw closed exit and for its actual time integral. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

lemma jacobi_cutoff_log_ito_rate_lower_before_exit {Ω : Type*}
    (n : ℕ) (a b θ δ ℓ η : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : (1/2 : ℝ) ≤ θ)
    (hδ : 0 < δ) (hℓ : 0 < ℓ) (hδη : δ ≤ η) (hℓη : ℓ ≤ η)
    (X : ℝ≥0 → Ω → Fin n → ℝ) (T : ℝ≥0) (ω : Ω) (s : ℝ≥0)
    (hX : X s ω ∈ Icc (0 : Fin n → ℝ) 1)
    (hs : s < boundedClosedExitTime (fun t ω => jacobiGapSensor n η (X t ω)) T ω) :
    -(2*θ*(a+b)*(n : ℝ)^2+4*θ*(n : ℝ)^3) ≤
      (∑ i,vectorPartial (jacobiSmoothLogVandermonde n ℓ) i (X s ω)*
        jacobiDriftRegularization n a b θ δ (X s ω) i)+
      (1/2 : ℝ)*(∑ i,vectorSecondPartial (jacobiSmoothLogVandermonde n ℓ) i i (X s ω)*
        jacobiItoDiffusion (X s ω i)^2) := by
  have hg := (jacobiGapSensor_pos_iff n η (X s ω)).mp
    (boundedClosedExitTime_before (fun t ω => jacobiGapSensor n η (X t ω)) T ω s hs)
  have he (i : Fin n) : jacobiDriftRegularization n a b θ δ (X s ω) i=jacobiItoDrift n a b θ (X s ω) i :=
    jacobiDriftRegularization_eq_source n a b θ δ hδ (X s ω) hX (fun i j hij => hδη.trans (hg i j hij).le) i
  simp only [he]
  exact jacobiSmoothLogVandermonde_source_ito_lower n a b θ ℓ ha hb hθ hℓ (X s ω) hX
    (fun i j hij => hℓη.trans (hg i j hij).le)
lemma jacobi_cutoff_log_prefix_rate_integral_lower {Ω : Type*}
    (n : ℕ) (a b θ δ ℓ η : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : (1/2 : ℝ) ≤ θ)
    (hδ : 0 < δ) (hℓ : 0 < ℓ) (hδη : δ ≤ η) (hℓη : ℓ ≤ η)
    (X : ℝ≥0 → Ω → Fin n → ℝ) (T : ℝ≥0) (ω : Ω)
    (hc : Continuous (fun s => X s ω)) (hX : ∀ s,X s ω ∈ Icc (0 : Fin n → ℝ) 1) :
    -(2*θ*(a+b)*(n : ℝ)^2+4*θ*(n : ℝ)^3)*(T : ℝ) ≤
      ∫ r in Ioc (0 : ℝ)
        ((boundedClosedExitTime (fun t ω => jacobiGapSensor n η (X t ω)) T ω : ℝ≥0) : ℝ),
        (∑ i,vectorPartial (jacobiSmoothLogVandermonde n ℓ) i (X r.toNNReal ω)*
          jacobiDriftRegularization n a b θ δ (X r.toNNReal ω) i)+
        (1/2 : ℝ)*(∑ i,vectorSecondPartial (jacobiSmoothLogVandermonde n ℓ) i i (X r.toNNReal ω)*
          jacobiItoDiffusion (X r.toNNReal ω i)^2) := by
  let C := 2*θ*(a+b)*(n : ℝ)^2+4*θ*(n : ℝ)^3
  let ρ := boundedClosedExitTime (fun t ω => jacobiGapSensor n η (X t ω)) T ω
  let F := jacobiSmoothLogVandermonde n ℓ
  let R := fun s => (∑ i,vectorPartial F i (X s ω)*jacobiDriftRegularization n a b θ δ (X s ω) i)+
    (1/2 : ℝ)*(∑ i,vectorSecondPartial F i i (X s ω)*jacobiItoDiffusion (X s ω i)^2)
  have hf : ContDiff ℝ 2 F := jacobiSmoothLogVandermonde_contDiff n ℓ hℓ
  have hRc : Continuous R := by
    apply Continuous.add
    · apply continuous_finsetSum
      intro i _hi
      exact ((vectorPartial_continuous F hf i).comp hc).mul
        ((jacobiDriftRegularization_lipschitz n a b θ δ hδ i).continuous.comp hc)
    · apply continuous_const.mul
      apply continuous_finsetSum
      intro i _hi
      exact ((vectorSecondPartial_continuous F hf i i).comp hc).mul
        ((jacobiItoDiffusion_continuous.comp ((continuous_apply i).comp hc)).pow 2)
  have hRi : IntegrableOn (fun r : ℝ => R r.toNNReal) (Ioc (0 : ℝ) (ρ : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ρ.coe_nonneg).mp
      ((hRc.comp continuous_real_toNNReal).intervalIntegrable 0 ρ)
  have hC : 0 ≤ C := by
    have hθ0 : 0 ≤ θ := by linarith only [hθ]
    dsimp only [C]
    positivity
  change -C*(T : ℝ) ≤ ∫ r in Ioc (0 : ℝ) (ρ : ℝ),R r.toNNReal
  calc
    _ ≤ -C*(ρ : ℝ) := mul_le_mul_of_nonpos_left
      (NNReal.coe_le_coe.mpr (boundedClosedExitTime_le _ T ω)) (neg_nonpos.mpr hC)
    _ = ∫ _r in Ioc (0 : ℝ) (ρ : ℝ),(-C) := by
      rw [setIntegral_const,Real.volume_real_Ioc_of_le ρ.coe_nonneg,sub_zero,smul_eq_mul,mul_comm]
    _ ≤ _ := by
      apply integral_mono_ae (integrable_const _) hRi
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (volume.ae_ne (ρ : ℝ))] with r hr hne
      have hrNN : r.toNNReal ≤ ρ := Real.toNNReal_le_iff_le_coe.mpr hr.2
      have hrρ : r.toNNReal < ρ := by
        apply lt_of_le_of_ne hrNN
        intro he
        apply hne
        exact (Real.coe_toNNReal r hr.1.le).symm.trans (congrArg (fun q : ℝ≥0 => (q : ℝ)) he)
      exact jacobi_cutoff_log_ito_rate_lower_before_exit n a b θ δ ℓ η ha hb hθ hδ hℓ hδη hℓη X T ω r.toNNReal (hX _) hrρ
end LaguerreGeneral.Internal
