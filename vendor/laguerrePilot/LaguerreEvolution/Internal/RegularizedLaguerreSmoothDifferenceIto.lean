module

public import LaguerreEvolution.Internal.SynchronousItoDifference
public import LaguerreEvolution.Internal.RegularizedLaguerreCorrection
import Mathlib.Tactic

/-! Actual common-time dyadic Itô identities for different regularized Laguerre
noise scales. Corrections and centered true martingales are produced, with only
path-local L¹ drift inputs and no state moment or cube gate. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma regularized_laguerre_smooth_difference_ito {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (R : ℝ) (hR : 0 ≤ R) (ε η : ℝ) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (X Y a b : ℝ≥0 → Ω → ℝ)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (ha : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => a r.toNNReal ω) volume s t)
    (hb : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => b r.toNNReal ω) volume s t)
    (hXI : ∀ S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => laguerreNoiseRegularization R ε (X t ω)) S ∧
        (fun ω => X S ω - X 0 ω - ∫ r in Ioc (0 : ℝ) (S : ℝ), a r.toNNReal ω) =ᵐ[P]
          itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H)
    (hYI : ∀ S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => laguerreNoiseRegularization R η (Y t ω)) S ∧
        (fun ω => Y S ω - Y 0 ω - ∫ r in Ioc (0 : ℝ) (S : ℝ), b r.toNNReal ω) =ᵐ[P]
          itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H) (n : ℕ) :
    ∃ I : ℝ≥0 → Ω → ℝ, StronglyAdapted ℱ I ∧ Martingale I ℱ P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => I t ω)) ∧ (∀ t, MemLp (I t) 2 P) ∧
        (∀ T, ∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
            horizonIntegrand (fun t ω => dyadicAbsoluteSlope n (X t ω - Y t ω) *
              (laguerreNoiseRegularization R ε (X t ω) - laguerreNoiseRegularization R η (Y t ω))) T ∧
              I T =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H) ∧
        (∀ T, (∫ ω, I T ω ∂P) = 0) ∧
        ∀ᵐ ω ∂P, ∀ T,
          dyadicAbsolute n (X T ω - Y T ω) - dyadicAbsolute n (X 0 ω - Y 0 ω) = I T ω +
            (∫ r in Ioc (0 : ℝ) (T : ℝ), dyadicAbsoluteSlope n (X r.toNNReal ω - Y r.toNNReal ω) *
              (a r.toNNReal ω - b r.toNNReal ω)) +
            (1 / 2 : ℝ) * (∫ r in Ioc (0 : ℝ) (T : ℝ),
              dyadicAbsoluteCurvature n (X r.toNNReal ω - Y r.toNNReal ω) *
                (laguerreNoiseRegularization R ε (X r.toNNReal ω) - laguerreNoiseRegularization R η (Y r.toNNReal ω)) ^ 2) ∧
          0 ≤ (1 / 2 : ℝ) * (∫ r in Ioc (0 : ℝ) (T : ℝ),
            dyadicAbsoluteCurvature n (X r.toNNReal ω - Y r.toNNReal ω) *
              (laguerreNoiseRegularization R ε (X r.toNNReal ω) - laguerreNoiseRegularization R η (Y r.toNNReal ω)) ^ 2) ∧
          (1 / 2 : ℝ) * (∫ r in Ioc (0 : ℝ) (T : ℝ),
            dyadicAbsoluteCurvature n (X r.toNNReal ω - Y r.toNNReal ω) *
              (laguerreNoiseRegularization R ε (X r.toNNReal ω) - laguerreNoiseRegularization R η (Y r.toNNReal ω)) ^ 2) ≤
            (12 / (n + 1 : ℝ) + 6 * (ε + η) * dyadicAbsoluteCurvatureCap n) * T := by
  let Z := fun t ω => X t ω - Y t ω
  let K := fun t ω => laguerreNoiseRegularization R ε (X t ω) - laguerreNoiseRegularization R η (Y t ω)
  have hZa : StronglyAdapted ℱ Z := fun t => (hXa t).sub (hYa t)
  have hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω) := by
    filter_upwards [hXc, hYc] with ω hx hy
    exact hx.sub hy
  have hab : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => a r.toNNReal ω - b r.toNNReal ω) volume s t := by
    filter_upwards [ha, hb] with ω haω hbω
    exact fun s t => (haω s t).sub (hbω s t)
  have hKa : StronglyAdapted ℱ K := fun t =>
    ((laguerreNoiseRegularization_continuous R ε).comp_stronglyMeasurable (hXa t)).sub
      ((laguerreNoiseRegularization_continuous R η).comp_stronglyMeasurable (hYa t))
  have hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω) := by
    filter_upwards [hXc, hYc] with ω hx hy
    exact ((laguerreNoiseRegularization_continuous R ε).comp hx).sub ((laguerreNoiseRegularization_continuous R η).comp hy)
  have hKb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ ((⟨4 * Real.sqrt R, by positivity⟩ : ℝ≥0) : ℝ) := by
    apply Eventually.of_forall
    intro ω t
    change ‖laguerreNoiseRegularization R ε (X t ω) - laguerreNoiseRegularization R η (Y t ω)‖ ≤ (4 * Real.sqrt R : ℝ)
    exact (norm_sub_le _ _).trans (by
      linarith only [laguerreNoiseRegularization_bound R ε hR hε (X t ω),
        laguerreNoiseRegularization_bound R η hR hη (Y t ω)])
  have hZI := scalar_ito_representation_sub hB.toIsPreBrownianReal ℱ hBa hind X Y a b
    (fun t ω => laguerreNoiseRegularization R ε (X t ω)) (fun t ω => laguerreNoiseRegularization R η (Y t ω)) ha hb hXI hYI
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
    hB ℱ hBa hind Z (fun t ω => a t ω - b t ω) K hZa hZc hab hKa hKc (⟨4 * Real.sqrt R, by positivity⟩ : ℝ≥0) hKb hZI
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
  · have hbound := regularized_laguerre_absolute_correction_integral_bound_ae P X Y hXc hYc R ε η hε hη
    filter_upwards [hIto, hbound] with ω hItoω hbω
    intro T
    simpa only [Z, K, deriv_dyadicAbsolute, iteratedDeriv_two_dyadicAbsolute] using
      And.intro (hItoω T) (hbω n T)

set_option backward.isDefEq.respectTransparency false in
lemma regularized_laguerre_absolute_difference_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (R : ℝ) (hR : 0 ≤ R) (ε η : ℝ) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (X Y a b : ℝ≥0 → Ω → ℝ)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (ha : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => a r.toNNReal ω) volume s t)
    (hb : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => b r.toNNReal ω) volume s t)
    (hXI : ∀ S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => laguerreNoiseRegularization R ε (X t ω)) S ∧
        (fun ω => X S ω - X 0 ω - ∫ r in Ioc (0 : ℝ) (S : ℝ), a r.toNNReal ω) =ᵐ[P]
          itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H)
    (hYI : ∀ S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => laguerreNoiseRegularization R η (Y t ω)) S ∧
        (fun ω => Y S ω - Y 0 ω - ∫ r in Ioc (0 : ℝ) (S : ℝ), b r.toNNReal ω) =ᵐ[P]
          itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H) (n : ℕ) :
    ∃ I : ℝ≥0 → Ω → ℝ, StronglyAdapted ℱ I ∧ Martingale I ℱ P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => I t ω)) ∧ (∀ t, MemLp (I t) 2 P) ∧
        (∀ T, ∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
            horizonIntegrand (fun t ω => dyadicAbsoluteSlope n (X t ω - Y t ω) *
              (laguerreNoiseRegularization R ε (X t ω) - laguerreNoiseRegularization R η (Y t ω))) T ∧
              I T =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H) ∧
        (∀ T, (∫ ω, I T ω ∂P) = 0) ∧
        ∀ᵐ ω ∂P, ∀ T,
          |X T ω-Y T ω| ≤ |X 0 ω-Y 0 ω|+I T ω+
            (∫ r in Ioc (0 : ℝ) (T : ℝ), |a r.toNNReal ω-b r.toNNReal ω|)+
            (12/(n+1 : ℝ)+6*(ε+η)*dyadicAbsoluteCurvatureCap n)*T+1/(n+1 : ℝ) := by
  obtain ⟨I,hIa,hIm,hIc,hI2,hIH,hmean,hIto⟩ := regularized_laguerre_smooth_difference_ito
    hB ℱ hBa hind R hR ε η hε hη X Y a b hXa hYa hXc hYc ha hb hXI hYI n
  refine ⟨I,hIa,hIm,hIc,hI2,hIH,hmean,?_⟩
  filter_upwards [hIto,hXc,hYc,ha,hb] with ω hi hx hy haω hbω T
  have hd := (haω 0 T).sub (hbω 0 T)
  have hc : Continuous (dyadicAbsoluteSlope n) := by
    have hf : deriv (dyadicAbsolute n)=dyadicAbsoluteSlope n := funext fun z => deriv_dyadicAbsolute n z
    rw [← hf]
    exact (contDiff_dyadicAbsolute n).continuous_deriv (by norm_num)
  have hs := hd.continuousOn_mul ((hc.comp (hx.sub hy)).comp continuous_real_toNNReal).continuousOn
  have hsi := (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp hs
  have hdi := (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp hd.abs
  have hle : (∫ r in Ioc (0 : ℝ) (T : ℝ),
      dyadicAbsoluteSlope n (X r.toNNReal ω-Y r.toNNReal ω)*(a r.toNNReal ω-b r.toNNReal ω)) ≤
      ∫ r in Ioc (0 : ℝ) (T : ℝ), |a r.toNNReal ω-b r.toNNReal ω| := by
    apply integral_mono hsi hdi
    intro r
    calc
      _ ≤ |dyadicAbsoluteSlope n (X r.toNNReal ω-Y r.toNNReal ω)*(a r.toNNReal ω-b r.toNNReal ω)| :=
        le_abs_self _
      _ = |dyadicAbsoluteSlope n (X r.toNNReal ω-Y r.toNNReal ω)| * |a r.toNNReal ω-b r.toNNReal ω| := abs_mul _ _
      _ ≤ 1*|a r.toNNReal ω-b r.toNNReal ω| :=
        mul_le_mul_of_nonneg_right (dyadicAbsoluteSlope_abs_le_one n _) (abs_nonneg _)
      _ = _ := one_mul _
  have hnow := (dyadicAbsolute_bounds n (X T ω-Y T ω)).2.2
  have hstart := (dyadicAbsolute_bounds n (X 0 ω-Y 0 ω)).2.1
  have heq := (hi T).1
  have hcorr := (hi T).2.2
  linarith only [hnow,hstart,heq,hcorr,hle]

end LaguerreGeneral.Internal
