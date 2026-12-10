module

public import LaguerreEvolution.Internal.LaguerreStoppedSmoothDifference
import Mathlib.Tactic

/-! Actual scalar stopped difference control for two spatially clipped
square-root noises, using their source modulus only before the common exit. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

lemma laguerre_clipped_prefix_correction_bound {Ω : Type*}
    (R Q : ℝ) (m : ℕ) (X Y : ℝ≥0 → Ω → ℝ) (f : ℝ≥0 → Ω → ℝ)
    (T t : ℝ≥0) (ht : t ≤ T) (ω : Ω)
    (hXc : Continuous (fun s => X s ω)) (hYc : Continuous (fun s => Y s ω))
    (hnoise : ∀ s < boundedClosedExitTime f T ω,
      (laguerreItoDiffusion (laguerreClip R (X s ω))-laguerreItoDiffusion (laguerreClip Q (Y s ω)))^2 ≤
        4*|X s ω-Y s ω|) :
    (1/2 : ℝ)*(∫ r in Ioc (0 : ℝ) ((min t (boundedClosedExitTime f T ω) : ℝ≥0) : ℝ),
      dyadicAbsoluteCurvature m (X r.toNNReal ω-Y r.toNNReal ω)*
        (laguerreItoDiffusion (laguerreClip R (X r.toNNReal ω))-
          laguerreItoDiffusion (laguerreClip Q (Y r.toNNReal ω)))^2) ≤ (12/(m+1 : ℝ))*(T : ℝ) := by
  let ρ := boundedClosedExitTime f T ω
  let τ := min t ρ
  let q := fun r : ℝ => dyadicAbsoluteCurvature m (X r.toNNReal ω-Y r.toNNReal ω)*
    (laguerreItoDiffusion (laguerreClip R (X r.toNNReal ω))-
      laguerreItoDiffusion (laguerreClip Q (Y r.toNNReal ω)))^2
  have hc : Continuous (dyadicAbsoluteCurvature m) := by
    have hf : iteratedDeriv 2 (dyadicAbsolute m)=dyadicAbsoluteCurvature m :=
      funext fun z => iteratedDeriv_two_dyadicAbsolute m z
    rw [← hf]
    exact (contDiff_dyadicAbsolute m).continuous_iteratedDeriv' 2
  have hq : Continuous q :=
    ((hc.comp (hXc.sub hYc)).mul
      ((((laguerreItoDiffusion_continuous.comp (laguerreClip_lipschitz R).continuous).comp hXc).sub
        ((laguerreItoDiffusion_continuous.comp (laguerreClip_lipschitz Q).continuous).comp hYc)).pow 2)).comp continuous_real_toNNReal
  have hi : IntegrableOn q (Ioc (0 : ℝ) (τ : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le τ.coe_nonneg).mp (hq.intervalIntegrable 0 τ)
  have hb : (∫ r in Ioc (0 : ℝ) (τ : ℝ),q r) ≤
      ∫ _r in Ioc (0 : ℝ) (τ : ℝ),(24/(m+1 : ℝ)) := by
    apply integral_mono_ae hi (integrable_const _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae (volume.ae_ne (ρ : ℝ))] with r hr hne
    have hrNN : r.toNNReal ≤ τ := Real.toNNReal_le_iff_le_coe.mpr hr.2
    have hrρ : r.toNNReal < ρ := by
      apply lt_of_le_of_ne (hrNN.trans (min_le_right t ρ))
      intro he
      exact hne ((Real.coe_toNNReal r hr.1.le).symm.trans (congrArg (fun s : ℝ≥0 => (s : ℝ)) he))
    calc
      q r ≤ dyadicAbsoluteCurvature m (X r.toNNReal ω-Y r.toNNReal ω)*
          (4*|X r.toNNReal ω-Y r.toNNReal ω|) :=
        mul_le_mul_of_nonneg_left (hnoise _ hrρ) (dyadicAbsoluteCurvature_nonneg _ _)
      _ = 4*(|X r.toNNReal ω-Y r.toNNReal ω| *dyadicAbsoluteCurvature m (X r.toNNReal ω-Y r.toNNReal ω)) := by ring
      _ ≤ 4*(2/(m+1 : ℝ)) := mul_le_mul_of_nonneg_left (dyadicAbsolute_weighted_curvature_le _ _) (by norm_num)
      _ ≤ 24/(m+1 : ℝ) := by
        calc
          _ = 8/(m+1 : ℝ) := by ring
          _ ≤ 24/(m+1 : ℝ) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  rw [setIntegral_const,Real.volume_real_Ioc_of_le τ.coe_nonneg,sub_zero,smul_eq_mul] at hb
  have hh := mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 1/2)
  have hτ : (τ : ℝ) ≤ T := NNReal.coe_le_coe.mpr ((min_le_left t ρ).trans ht)
  have htime := mul_le_mul_of_nonneg_left hτ (show (0 : ℝ) ≤ 12/(m+1 : ℝ) by positivity)
  change (1/2 : ℝ)*(∫ r in Ioc (0 : ℝ) (τ : ℝ),q r) ≤ _
  have hh' : (1/2 : ℝ)*(∫ r in Ioc (0 : ℝ) (τ : ℝ),q r) ≤ (12/(m+1 : ℝ))*(τ : ℝ) := by
    convert hh using 1; ring
  exact hh'.trans htime

set_option backward.isDefEq.respectTransparency false in
lemma laguerre_cutoff_stopped_absolute_difference_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (R Q : ℝ) (hR : 0 ≤ R) (hQ : 0 ≤ Q)
    (X Y a b : ℝ≥0 → Ω → ℝ)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (ha : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => a r.toNNReal ω) volume s t)
    (hb : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => b r.toNNReal ω) volume s t)
    (hXI : ∀ S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => laguerreItoDiffusion (laguerreClip R (X t ω))) S ∧
        (fun ω => X S ω - X 0 ω - ∫ r in Ioc (0 : ℝ) (S : ℝ), a r.toNNReal ω) =ᵐ[P]
          itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H)
    (hYI : ∀ S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => laguerreItoDiffusion (laguerreClip Q (Y t ω))) S ∧
        (fun ω => Y S ω - Y 0 ω - ∫ r in Ioc (0 : ℝ) (S : ℝ), b r.toNNReal ω) =ᵐ[P]
          itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H)
    (f : ℝ≥0 → Ω → ℝ)
    (hnoise : ∀ᵐ ω ∂P,∀ T s,s < boundedClosedExitTime f T ω →
      (laguerreItoDiffusion (laguerreClip R (X s ω))-laguerreItoDiffusion (laguerreClip Q (Y s ω)))^2 ≤
        4*|X s ω-Y s ω|) (m : ℕ) :
    ∃ I : ℝ≥0 → Ω → ℝ, StronglyAdapted ℱ I ∧ Martingale I ℱ P ∧
      (∀ᵐ ω ∂P,Continuous (fun t => I t ω)) ∧ (∀ t,MemLp (I t) 2 P) ∧
      (∀ T,(∫ ω,I T ω ∂P)=0) ∧
      ∀ᵐ ω ∂P,∀ T t,t ≤ T →
        let τ := min t (boundedClosedExitTime f T ω)
        |X τ ω-Y τ ω| ≤ |X 0 ω-Y 0 ω|+I τ ω+
          (∫ r in Ioc (0 : ℝ) (τ : ℝ),|a r.toNNReal ω-b r.toNNReal ω|)+
          (12/(m+1 : ℝ))*(T : ℝ)+1/(m+1 : ℝ) := by
  obtain ⟨I,hIa,hIm,hIc,hI2,_hIH,hmean,hIto⟩ := laguerre_cutoff_smooth_difference_ito
    hB ℱ hBa hind R Q hR hQ X Y a b hXa hYa hXc hYc ha hb hXI hYI m
  refine ⟨I,hIa,hIm,hIc,hI2,hmean,?_⟩
  filter_upwards [hIto,hXc,hYc,ha,hb,hnoise] with ω hi hx hy haω hbω hn
  intro T t ht
  dsimp only
  let τ := min t (boundedClosedExitTime f T ω)
  have hd := (haω 0 τ).sub (hbω 0 τ)
  have hc : Continuous (dyadicAbsoluteSlope m) := by
    have hf : deriv (dyadicAbsolute m)=dyadicAbsoluteSlope m := funext fun z => deriv_dyadicAbsolute m z
    rw [← hf]
    exact (contDiff_dyadicAbsolute m).continuous_deriv (by norm_num)
  have hs := hd.continuousOn_mul ((hc.comp (hx.sub hy)).comp continuous_real_toNNReal).continuousOn
  have hsi := (intervalIntegrable_iff_integrableOn_Ioc_of_le τ.coe_nonneg).mp hs
  have hdi := (intervalIntegrable_iff_integrableOn_Ioc_of_le τ.coe_nonneg).mp hd.abs
  have hle : (∫ r in Ioc (0 : ℝ) (τ : ℝ),
      dyadicAbsoluteSlope m (X r.toNNReal ω-Y r.toNNReal ω)*(a r.toNNReal ω-b r.toNNReal ω)) ≤
      ∫ r in Ioc (0 : ℝ) (τ : ℝ),|a r.toNNReal ω-b r.toNNReal ω| := by
    apply integral_mono hsi hdi
    intro r
    calc
      _ ≤ |dyadicAbsoluteSlope m (X r.toNNReal ω-Y r.toNNReal ω)*(a r.toNNReal ω-b r.toNNReal ω)| := le_abs_self _
      _ = |dyadicAbsoluteSlope m (X r.toNNReal ω-Y r.toNNReal ω)| *|a r.toNNReal ω-b r.toNNReal ω| := abs_mul _ _
      _ ≤ 1*|a r.toNNReal ω-b r.toNNReal ω| :=
        mul_le_mul_of_nonneg_right (dyadicAbsoluteSlope_abs_le_one m _) (abs_nonneg _)
      _ = _ := one_mul _
  have hnow := (dyadicAbsolute_bounds m (X τ ω-Y τ ω)).2.2
  have hstart := (dyadicAbsolute_bounds m (X 0 ω-Y 0 ω)).2.1
  have heq := hi τ
  have hcorr := laguerre_clipped_prefix_correction_bound R Q m X Y f T t ht ω hx hy (hn T)
  change |X τ ω-Y τ ω| ≤ _
  linarith only [hnow,hstart,heq,hcorr,hle]

end LaguerreGeneral.Internal
