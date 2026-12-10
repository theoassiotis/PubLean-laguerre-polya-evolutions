module

public import InterlacingDiffusions.Stochastic.LinearTraceOccupationBounds
import Mathlib.Tactic

/-! Zero Lebesgue occupation of a nondegenerate affine face, from the actual
continuous diagonal semimartingale and its signed Stieltjes finite variation.
Only the supplied stopped prefix is bounded. No fixed-time boundary-mass
conclusion is inferred from the occupation statement. -/

set_option maxSynthPendingDepth 4
set_option maxHeartbeats 800000
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic
namespace LinearTraceOccupation

/-- Actual diagonal semimartingale data, with canonical local integral
characterizations at every horizon. No Itô formula or occupation property is
stored in this structure. -/
structure Data {Ω ι : Type*} (mΩ : MeasurableSpace Ω) [Fintype ι]
    (P : Measure Ω) [IsProbabilityMeasure P] where
  B : ι → ℝ≥0 → Ω → ℝ
  hB : ∀ i, IsBrownianReal (B i) P
  filtration : Filtration ℝ≥0 mΩ
  hBa : ∀ i, StronglyAdapted filtration (B i)
  hind : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (filtration s) P
  hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P
  hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (filtration s) P
  X : ℝ≥0 → Ω → ι → ℝ
  a : ℝ≥0 → Ω → ι → ℝ
  K : ℝ≥0 → Ω → ι → ℝ
  hXa : StronglyAdapted filtration X
  hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)
  ha : ∀ i, ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => a r.toNNReal ω i) volume s t
  hKa : ∀ i, StronglyAdapted filtration (fun t ω => K t ω i)
  hKc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => K t ω i)
  kL : ι → Ω → StieltjesFunction ℝ≥0
  kU : ι → Ω → StieltjesFunction ℝ≥0
  hkL : ∀ i, ∀ᵐ ω ∂P, Continuous (kL i ω)
  hkU : ∀ i, ∀ᵐ ω ∂P, Continuous (kU i ω)
  hkL0 : ∀ i, ∀ᵐ ω ∂P, kL i ω 0 = 0
  hkU0 : ∀ i, ∀ᵐ ω ∂P, kU i ω 0 = 0
  hRa : ∀ i, StronglyAdapted filtration (fun t ω => kL i ω t - kU i ω t)
  hXI : ∀ i T, (fun ω => X T ω i - X 0 ω i -
      (∫ r in Ioc (0 : ℝ) (T : ℝ), a r.toNNReal ω i) - (kL i ω T - kU i ω T)) =ᵐ[P]
    continuousLocalIto (hB i) filtration (hBa i) (hind i) (fun t ω => K t ω i) (hKa i) (hKc i) T

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
  {P : Measure Ω} [IsProbabilityMeasure P]

set_option backward.isDefEq.respectTransparency false in
/-- Uniform expected curvature from actual stopped Itô and actual variation
bounds. This is the substantive stochastic input to zero occupation. -/
theorem curvatureIntegral_expectation_bound (S : Data (ι := ι) mΩ P)
    (c : ι → ℝ) (d : ℝ) (ρ : Ω → ℝ≥0)
    (hρ : IsStoppingTime S.filtration (fun ω => (ρ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hT : ∀ ω, ρ ω ≤ T) (C : ι → ℝ≥0) (R D V : ℝ≥0)
    (hK : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, ∀ i, ‖S.K t ω i‖ ≤ (C i : ℝ))
    (hR : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, |trace c d (S.X t ω)| ≤ (R : ℝ))
    (hD : ∀ᵐ ω ∂P, (∑ i, ∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), |c i * S.a r.toNNReal ω i|) ≤ (D : ℝ))
    (hV : ∀ᵐ ω ∂P, (∑ i, |c i| * ((S.kL i ω (ρ ω) - S.kL i ω 0) +
      (S.kU i ω (ρ ω) - S.kU i ω 0))) ≤ (V : ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    Integrable (curvatureIntegral (fun t ω => trace c d (S.X t ω))
      (fun t ω => quadratic c (S.K t ω)) ρ ε) P ∧
    (∫ ω, curvatureIntegral (fun t ω => trace c d (S.X t ω))
      (fun t ω => quadratic c (S.K t ω)) ρ ε ω ∂P) ≤ 2 * (2*(R : ℝ) + D + V) := by
  obtain ⟨J,hJs,hIto⟩ := vector_ito_C2_finiteVariation_continuous
    S.B S.hB S.filtration S.hBa S.hind S.hcross S.hjoint S.X S.a S.K S.hXa S.hXc S.ha S.hKa S.hKc
    S.kL S.kU S.hkL S.hkU S.hkL0 S.hkU0 S.hRa S.hXI (test c d ε) (contDiff_test c d ε hε)
  let W := fun i t ω => vectorPartial (test c d ε) i (S.X t ω) * S.K t ω i
  have hWa (i) : StronglyAdapted S.filtration (W i) := fun t =>
    ((vectorPartial_continuous (test c d ε) (contDiff_test c d ε hε) i).comp_stronglyMeasurable (S.hXa t)).mul (S.hKa i t)
  have hWc (i) : ∀ᵐ ω ∂P, Continuous (fun t => W i t ω) := by
    filter_upwards [S.hXc,S.hKc i] with ω hX hK
    exact ((vectorPartial_continuous (test c d ε) (contDiff_test c d ε hε) i).comp hX).mul hK
  have hWb (i) : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω,
      ‖W i t ω‖ ≤ ((‖c i‖₊ * C i : ℝ≥0) : ℝ) := by
    filter_upwards [hK] with ω hKω t ht
    rw [show W i t ω = vectorPartial (test c d ε) i (S.X t ω) * S.K t ω i from rfl,
      norm_mul]
    change ‖vectorPartial (test c d ε) i (S.X t ω)‖ * ‖S.K t ω i‖ ≤ |c i| * (C i : ℝ)
    exact mul_le_mul (by simpa only [Real.norm_eq_abs] using partial_test_abs_le c d ε hε (S.X t ω) i)
      (hKω t ht i) (norm_nonneg _) (abs_nonneg _)
  have hMean (i) := canonicalLocalItoSpec_bounded_stopping_mean
    (S.hB i) S.filtration (S.hBa i) (S.hind i) (W i) (hWa i) (hWc i) (J i) (hJs i)
      ρ hρ T hT (‖c i‖₊ * C i) (hWb i)
  let M := fun ω => ∑ i, J i (ρ ω) ω
  have hMi : Integrable M P := integrable_finsetSum _ fun i _ => (hMean i).1
  have hMe : (∫ ω, M ω ∂P) = 0 := by
    rw [show (∫ ω, M ω ∂P) = ∑ i, ∫ ω, J i (ρ ω) ω ∂P from
      integral_finsetSum _ fun i _ => (hMean i).1]
    simp only [(hMean _).2, Finset.sum_const_zero]
  let Z := fun t ω => trace c d (S.X t ω)
  let Q := fun t ω => quadratic c (S.K t ω)
  let A := curvatureIntegral Z Q ρ ε
  have hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω) :=
    S.hXc.mono fun ω hω => ((traceCLM c).continuous.comp hω).sub continuous_const
  have hQc : ∀ᵐ ω ∂P, Continuous (fun t => Q t ω) := by
    filter_upwards [ae_all_iff.mpr S.hKc] with ω hω
    exact continuous_finsetSum _ fun i _ => continuous_const.mul ((hω i).pow 2)
  have hYm (t) : AEStronglyMeasurable (fun ω => softAbsoluteCurvature ε (Z t ω) * Q t ω) P := by
    apply StronglyMeasurable.aestronglyMeasurable
    apply StronglyMeasurable.mul
    · exact (continuous_curvature ε hε).comp_stronglyMeasurable
        (((traceCLM c).continuous.comp_stronglyMeasurable ((S.hXa t).mono (S.filtration.le t))).sub stronglyMeasurable_const)
    · exact Finset.stronglyMeasurable_fun_sum _ fun i _ => stronglyMeasurable_const.mul
        (((S.hKa i t).mono (S.filtration.le t)).pow 2)
  have hYc : ∀ᵐ ω ∂P, Continuous (fun t => softAbsoluteCurvature ε (Z t ω) * Q t ω) := by
    filter_upwards [hZc,hQc] with ω hZω hQω
    exact ((continuous_curvature ε hε).comp hZω).mul hQω
  have hAm : AEStronglyMeasurable A P :=
    stopped_timeIntegral_aestronglyMeasurable S.filtration _ hYm hYc ρ hρ
  let H : ℝ := 2 * (2*(R : ℝ) + D + V)
  have hAn : ∀ᵐ ω ∂P, 0 ≤ A ω := by
    apply Eventually.of_forall
    intro ω
    exact setIntegral_nonneg measurableSet_Ioc fun r _ =>
      mul_nonneg (softAbsoluteCurvature_nonneg _ _) (quadratic_nonneg _ _)
  have hAb : ∀ᵐ ω ∂P, A ω ≤ H - 2*M ω := by
    filter_upwards [hIto,S.hXc,ae_all_iff.mpr S.hKc,ae_all_iff.mpr S.ha,hR,hD,hV]
      with ω hItoω hXω hKω haω hRω hDω hVω
    have hKvec : Continuous (fun t => S.K t ω) := continuous_pi hKω
    have he := hItoω (ρ ω)
    rw [quadratic_integral_eq c d ε hε S.X S.K ρ ω hXω hKvec] at he
    have hEnd := (test_abs_le c d ε hε (S.X (ρ ω) ω)).trans (hRω _ le_rfl)
    have hStart := (test_abs_le c d ε hε (S.X 0 ω)).trans (hRω _ bot_le)
    have hf : test c d ε (S.X (ρ ω) ω) - test c d ε (S.X 0 ω) ≤ 2*(R : ℝ) := by
      linarith [(le_abs_self (test c d ε (S.X (ρ ω) ω))), neg_le_abs (test c d ε (S.X 0 ω))]
    have hd : ‖∑ i, ∫ r in Ioc (0 : ℝ) (ρ ω : ℝ),
        vectorPartial (test c d ε) i (S.X r.toNNReal ω) * S.a r.toNNReal ω i‖ ≤ (D : ℝ) := by
      apply (norm_sum_le ..).trans
      exact (Finset.sum_le_sum fun i _ => drift_integral_bound c d ε hε
        (fun t => S.X t ω) (fun t => S.a t ω) (ρ ω) i (haω i 0 (ρ ω))).trans hDω
    have hv : ‖∑ i, ((∫ t in Icc (0 : ℝ≥0) (ρ ω), vectorPartial (test c d ε) i (S.X t ω) ∂(S.kL i ω).measure) -
        (∫ t in Icc (0 : ℝ≥0) (ρ ω), vectorPartial (test c d ε) i (S.X t ω) ∂(S.kU i ω).measure))‖ ≤ (V : ℝ) := by
      apply (norm_sum_le ..).trans
      apply le_trans (Finset.sum_le_sum fun i _ => (norm_sub_le _ _).trans
        (add_le_add (stieltjes_integral_bound c d ε hε (fun t => S.X t ω) hXω (S.kL i ω) (ρ ω) i)
          (stieltjes_integral_bound c d ε hε (fun t => S.X t ω) hXω (S.kU i ω) (ρ ω) i)))
      simpa only [mul_add] using hVω
    have hdl := (abs_le.mp (show |∑ i, ∫ r in Ioc (0 : ℝ) (ρ ω : ℝ),
      vectorPartial (test c d ε) i (S.X r.toNNReal ω) * S.a r.toNNReal ω i| ≤ D from hd)).1
    have hvl := (abs_le.mp (show |∑ i, ((∫ t in Icc (0 : ℝ≥0) (ρ ω), vectorPartial (test c d ε) i (S.X t ω) ∂(S.kL i ω).measure) -
      (∫ t in Icc (0 : ℝ≥0) (ρ ω), vectorPartial (test c d ε) i (S.X t ω) ∂(S.kU i ω).measure))| ≤ V from hv)).1
    change _ = M ω + _ + _ + (1/2:ℝ)*A ω at he
    dsimp only [H]
    linarith only [he,hf,hdl,hvl]
  have hdom : Integrable (fun ω => H + 2*|M ω|) P :=
    (integrable_const H).add (hMi.abs.const_mul 2)
  have hAi : Integrable A P := hdom.mono' hAm (by
    filter_upwards [hAn,hAb] with ω hn hb
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    linarith [neg_le_abs (M ω)])
  refine ⟨hAi, ?_⟩
  calc
    (∫ ω, A ω ∂P) ≤ ∫ ω, H - 2*M ω ∂P :=
      integral_mono_ae hAi ((integrable_const H).sub (hMi.const_mul 2)) hAb
    _ = H := by
      rw [integral_sub (integrable_const H) (hMi.const_mul 2)]
      simp only [integral_const_mul, hMe, mul_zero, sub_zero, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]

theorem weighted_face_occupation_zero (S : Data (ι := ι) mΩ P)
    (c : ι → ℝ) (d : ℝ) (ρ : Ω → ℝ≥0)
    (hρ : IsStoppingTime S.filtration (fun ω => (ρ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hT : ∀ ω, ρ ω ≤ T) (C : ι → ℝ≥0) (R D V : ℝ≥0)
    (hK : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, ∀ i, ‖S.K t ω i‖ ≤ (C i : ℝ))
    (hR : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, |trace c d (S.X t ω)| ≤ (R : ℝ))
    (hD : ∀ᵐ ω ∂P, (∑ i, ∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), |c i * S.a r.toNNReal ω i|) ≤ (D : ℝ))
    (hV : ∀ᵐ ω ∂P, (∑ i, |c i| * ((S.kL i ω (ρ ω) - S.kL i ω 0) +
      (S.kU i ω (ρ ω) - S.kU i ω 0))) ≤ (V : ℝ))
:
    ∀ᵐ ω ∂P, faceIntegral (fun t ω => trace c d (S.X t ω))
      (fun t ω => quadratic c (S.K t ω)) ρ ω = 0 := by
  have hZc : ∀ᵐ ω ∂P, Continuous (fun t => trace c d (S.X t ω)) :=
    S.hXc.mono fun ω hω => ((traceCLM c).continuous.comp hω).sub continuous_const
  have hQc : ∀ᵐ ω ∂P, Continuous (fun t => quadratic c (S.K t ω)) := by
    filter_upwards [ae_all_iff.mpr S.hKc] with ω hω
    exact continuous_finsetSum _ fun i _ => continuous_const.mul ((hω i).pow 2)
  have hb : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω,
      0 ≤ quadratic c (S.K t ω) ∧ quadratic c (S.K t ω) ≤ ∑ i, c i^2 * (C i : ℝ)^2 := by
    filter_upwards [hK] with ω hKω t ht
    exact ⟨quadratic_nonneg _ _, quadratic_bound c _ C (hKω t ht)⟩
  exact faceIntegral_ae_zero_of_curvature_bound _ _ ρ hZc hQc T hT
    (∑ i, c i^2 * (C i : ℝ)^2) (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    hb (2*(2*(R : ℝ)+D+V))
    (fun ε hε => curvatureIntegral_expectation_bound S c d ρ hρ T hT C R D V hK hR hD hV ε hε)

/-- Actual nondegeneracy on the face gives zero Lebesgue occupation on the
bounded stopped prefix. No pointwise-in-time probability statement follows. -/
theorem ae_trace_ne_zero (S : Data (ι := ι) mΩ P)
    (c : ι → ℝ) (d : ℝ) (ρ : Ω → ℝ≥0)
    (hρ : IsStoppingTime S.filtration (fun ω => (ρ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hT : ∀ ω, ρ ω ≤ T) (C : ι → ℝ≥0) (R D V : ℝ≥0)
    (hK : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, ∀ i, ‖S.K t ω i‖ ≤ (C i : ℝ))
    (hR : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, |trace c d (S.X t ω)| ≤ (R : ℝ))
    (hD : ∀ᵐ ω ∂P, (∑ i, ∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), |c i * S.a r.toNNReal ω i|) ≤ (D : ℝ))
    (hV : ∀ᵐ ω ∂P, (∑ i, |c i| * ((S.kL i ω (ρ ω) - S.kL i ω 0) +
      (S.kU i ω (ρ ω) - S.kU i ω 0))) ≤ (V : ℝ))

    (hpos : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, trace c d (S.X t ω) = 0 → 0 < quadratic c (S.K t ω)) :
    ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (ρ ω : ℝ)),
      trace c d (S.X r.toNNReal ω) ≠ 0 := by
  have hf := weighted_face_occupation_zero S c d ρ hρ T hT C R D V hK hR hD hV
  filter_upwards [hf,S.hXc,ae_all_iff.mpr S.hKc,hK,hpos] with ω hfω hXω hKω hbω hpω
  apply ae_trace_ne_zero_of_faceIntegral_zero _ _ ρ ω
    (((traceCLM c).continuous.comp hXω).sub continuous_const)
    (continuous_finsetSum _ fun i _ => continuous_const.mul ((hKω i).pow 2))
    (∑ i, c i^2*(C i : ℝ)^2) _ hfω hpω
  intro t ht
  exact ⟨quadratic_nonneg _ _, quadratic_bound c _ C (hbω t ht)⟩

end LinearTraceOccupation
end InterlacingDiffusions.Stochastic
