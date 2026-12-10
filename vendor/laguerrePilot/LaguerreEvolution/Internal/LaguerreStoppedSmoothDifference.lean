module

public import LaguerreEvolution.Internal.SynchronousItoDifference
public import LaguerreEvolution.Internal.RegularizedLaguerreCorrection
public import LaguerreEvolution.Internal.LaguerreTraceGapExit
import Mathlib.Tactic

/-! Actual common-time dyadic Itô identities for different spatially clipped
Laguerre square-root noises. Centered true martingales and their own terminal
classes are produced, with path-local L¹ drift inputs. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma laguerre_cutoff_smooth_difference_ito {Ω : Type*} {mΩ : MeasurableSpace Ω}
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
          itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H) (n : ℕ) :
    ∃ I : ℝ≥0 → Ω → ℝ, StronglyAdapted ℱ I ∧ Martingale I ℱ P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => I t ω)) ∧ (∀ t, MemLp (I t) 2 P) ∧
        (∀ T, ∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
            horizonIntegrand (fun t ω => dyadicAbsoluteSlope n (X t ω - Y t ω) *
              (laguerreItoDiffusion (laguerreClip R (X t ω)) - laguerreItoDiffusion (laguerreClip Q (Y t ω)))) T ∧
              I T =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H) ∧
        (∀ T, (∫ ω, I T ω ∂P) = 0) ∧
        ∀ᵐ ω ∂P, ∀ T,
          dyadicAbsolute n (X T ω - Y T ω) - dyadicAbsolute n (X 0 ω - Y 0 ω) = I T ω +
            (∫ r in Ioc (0 : ℝ) (T : ℝ), dyadicAbsoluteSlope n (X r.toNNReal ω - Y r.toNNReal ω) *
              (a r.toNNReal ω - b r.toNNReal ω)) +
            (1 / 2 : ℝ) * (∫ r in Ioc (0 : ℝ) (T : ℝ),
              dyadicAbsoluteCurvature n (X r.toNNReal ω - Y r.toNNReal ω) *
                (laguerreItoDiffusion (laguerreClip R (X r.toNNReal ω)) - laguerreItoDiffusion (laguerreClip Q (Y r.toNNReal ω))) ^ 2) := by
  let Z := fun t ω => X t ω - Y t ω
  let K := fun t ω => laguerreItoDiffusion (laguerreClip R (X t ω)) - laguerreItoDiffusion (laguerreClip Q (Y t ω))
  have hZa : StronglyAdapted ℱ Z := fun t => (hXa t).sub (hYa t)
  have hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω) := by
    filter_upwards [hXc, hYc] with ω hx hy
    exact hx.sub hy
  have hab : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => a r.toNNReal ω - b r.toNNReal ω) volume s t := by
    filter_upwards [ha, hb] with ω haω hbω
    exact fun s t => (haω s t).sub (hbω s t)
  have hKa : StronglyAdapted ℱ K := fun t =>
    ((laguerreItoDiffusion_continuous.comp (laguerreClip_lipschitz R).continuous).comp_stronglyMeasurable (hXa t)).sub
      ((laguerreItoDiffusion_continuous.comp (laguerreClip_lipschitz Q).continuous).comp_stronglyMeasurable (hYa t))
  have hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω) := by
    filter_upwards [hXc, hYc] with ω hx hy
    exact ((laguerreItoDiffusion_continuous.comp (laguerreClip_lipschitz R).continuous).comp hx).sub ((laguerreItoDiffusion_continuous.comp (laguerreClip_lipschitz Q).continuous).comp hy)
  let C : ℝ≥0 := ⟨2*Real.sqrt R+2*Real.sqrt Q,by positivity⟩
  have hKb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ) := by
    apply Eventually.of_forall
    intro ω t
    exact (norm_sub_le _ _).trans (add_le_add
      (laguerreItoDiffusion_bound R _ (laguerreClip_range R _ hR).1 (laguerreClip_range R _ hR).2)
      (laguerreItoDiffusion_bound Q _ (laguerreClip_range Q _ hQ).1 (laguerreClip_range Q _ hQ).2))
  have hZI := scalar_ito_representation_sub hB.toIsPreBrownianReal ℱ hBa hind X Y a b
    (fun t ω => laguerreItoDiffusion (laguerreClip R (X t ω))) (fun t ω => laguerreItoDiffusion (laguerreClip Q (Y t ω))) ha hb hXI hYI
  let C₂ : ℝ≥0 := ⟨(∑ k ∈ Finset.range (n + 1), 1 / absoluteScale (k + 1)) / (n + 1 : ℝ), by
    exact div_nonneg (Finset.sum_nonneg fun k _ => (one_div_pos.mpr (absoluteScale_pos _)).le) (by positivity)⟩
  have h₁ : ∀ᵐ ω ∂P, ∀ t, ‖deriv (dyadicAbsolute n) (Z t ω)‖ ≤ ((1 : ℝ≥0) : ℝ) := by
    exact Eventually.of_forall fun ω t => by
      simpa only [deriv_dyadicAbsolute, Real.norm_eq_abs, NNReal.coe_one] using dyadicAbsoluteSlope_abs_le_one n (Z t ω)
  have h₂ : ∀ᵐ ω ∂P, ∀ t, ‖iteratedDeriv 2 (dyadicAbsolute n) (Z t ω)‖ ≤ (C₂ : ℝ) := by
    exact Eventually.of_forall fun ω t => by
      rw [iteratedDeriv_two_dyadicAbsolute, Real.norm_eq_abs,
        abs_of_nonneg (dyadicAbsoluteCurvature_nonneg n (Z t ω))]
      exact dyadicAbsoluteCurvature_le n (Z t ω)
  obtain ⟨I, hIa, hIm, hIc, hI2, hIH, hIto⟩ := scalar_ito_C2_bounded_continuous
    hB ℱ hBa hind Z (fun t ω => a t ω - b t ω) K hZa hZc hab hKa hKc C hKb hZI
    (dyadicAbsolute n) (contDiff_dyadicAbsolute n) 1 C₂ h₁ h₂
  have hmean (T : ℝ≥0) : (∫ ω, I T ω ∂P) = 0 := by
    obtain ⟨H,hH,hI⟩ := hIH 0
    have hzero := hI.trans (ito_terminal_cutoff_zero hB.toIsPreBrownianReal ℱ hBa hind
      (fun t ω => deriv (dyadicAbsolute n) (Z t ω) * K t ω) H hH)
    have hm := hIm.setIntegral_eq (show (0 : ℝ≥0) ≤ T from bot_le)
      (s:=univ) MeasurableSet.univ
    simp only [setIntegral_univ] at hm
    exact hm.symm.trans ((integral_congr_ae hzero).trans (integral_zero Ω ℝ))
  refine ⟨I, hIa, hIm, hIc, hI2, ?_, hmean, ?_⟩
  · simpa only [deriv_dyadicAbsolute, Z, K] using hIH
  · filter_upwards [hIto] with ω hItoω T
    simpa only [Z,K,deriv_dyadicAbsolute,iteratedDeriv_two_dyadicAbsolute] using hItoω T

end LaguerreGeneral.Internal
