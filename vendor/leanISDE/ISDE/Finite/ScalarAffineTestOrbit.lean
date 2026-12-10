import ISDE.Finite.ScalarAffineFlow
import ISDE.Finite.ScalarAffineExpectation
import ISDE.Finite.ScalarAffineOffsetMoments
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Regularity of smooth tests under the actual affine scalar transition
kernel. The joint continuity in time and space includes the initial time. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal NNReal ProbabilityTheory Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Apply the actual fixed-time scalar kernel to a real test. -/
noncomputable def scalarAffineTestOrbit (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) (f : ℝ → ℝ) (t : ℝ≥0) (x : ℝ) : ℝ :=
  ∫ y, f y ∂scalarAffineTransitionKernel D b t x

private noncomputable def affineSlope (D : SourceBrownianBasis 1 Ω P) (b : ℝ)
    (t : ℝ≥0) (w : Ω) : ℝ :=
  scalarAffineExp b (fun r => D.B 0 r w) t

private theorem measurable_affineSlope (D : SourceBrownianBasis 1 Ω P) (b : ℝ) (t : ℝ≥0) :
    Measurable (affineSlope D b t) := by
  exact Real.continuous_exp.measurable.comp
    (((D.adapted 0 t).mono (D.filtration.le t)).measurable.add measurable_const)

private noncomputable def affineTranslation (D : SourceBrownianBasis 1 Ω P) (b : ℝ)
    (t : ℝ≥0) : Ω → ℝ := scalarAffineProcess b 0 (D.B 0) t

private theorem measurable_affineTranslation (D : SourceBrownianBasis 1 Ω P) (b : ℝ) (t : ℝ≥0) :
    Measurable (affineTranslation D b t) :=
  ((stronglyAdapted_scalarAffineProcess b 0 (D.adapted 0) t).mono (D.filtration.le t)).measurable

private theorem integral_pow_affineSlope (D : SourceBrownianBasis 1 Ω P) (b : ℝ) (t : ℝ≥0) (n : ℕ) :
    Integrable (fun w => ‖affineSlope D b t w‖^n) P :=
  integrable_brownian_exp_nat (D.brownian 0).toIsPreBrownianReal (b-1/2) t n

private theorem flow_eq_affineSlope_mul_add_translation (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) (x : ℝ) (t : ℝ≥0) (w : Ω) (hcont : Continuous (fun r => D.B 0 r w)) :
    scalarAffineProcess b x (D.B 0) t w = affineSlope D b t w * x + affineTranslation D b t w := by
  rw [scalarAffineProcess_eq_flow _ _ _ _ _ hcont, affineTranslation,
    scalarAffineProcess_eq_flow _ _ _ _ _ hcont]
  unfold scalarAffineFlow affineSlope
  ring

theorem scalarAffineTestOrbit_eq_affineExpectation (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) {f : ℝ → ℝ} (hf : Measurable f) (t : ℝ≥0) :
    scalarAffineTestOrbit D b f t =
      scalarAffineExpectation P (affineSlope D b t) (affineTranslation D b t) f := by
  funext x
  rw [scalarAffineTestOrbit, scalarAffineTransitionKernel_apply, integral_map
    (((stronglyAdapted_scalarAffineProcess b x (D.adapted 0) t).mono (D.filtration.le t)).measurable.aemeasurable)
    hf.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [(D.brownian 0).cont] with w hw
  exact congrArg f (flow_eq_affineSlope_mul_add_translation D b x t w hw)

set_option maxHeartbeats 1000000 in
private theorem continuous_weighted_affineExpectation (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (n : ℕ) (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) :
    Continuous (fun p : ℝ≥0 × ℝ => ∫ w,
      affineSlope D b p.1 w ^ n * f (affineSlope D b p.1 w*p.2 + affineTranslation D b p.1 w) ∂P) := by
  let A := affineSlope D b
  let G := affineTranslation D b
  let F (p : ℝ≥0 × ℝ) (w : Ω) := f (A p.1 w*p.2+G p.1 w)
  apply continuous_iff_continuousAt.mpr
  intro p₀
  let W (p : ℝ≥0 × ℝ) := ∫ w, A p.1 w ^ n * F p w ∂P
  let V (p : ℝ≥0 × ℝ) := ∫ w, A p₀.1 w ^ n * F p w ∂P
  have mA (t : ℝ≥0) : Measurable (A t) := measurable_affineSlope D b t
  have mG (t : ℝ≥0) : Measurable (G t) := measurable_affineTranslation D b t
  have mF (p : ℝ≥0 × ℝ) : Measurable (F p) :=
    hf.measurable.comp (((mA p.1).mul_const p.2).add (mG p.1))
  have iA (t : ℝ≥0) : Integrable (fun w => ‖A t w‖^n) P := integral_pow_affineSlope D b t n
  have iF (t : ℝ≥0) (p : ℝ≥0 × ℝ) : Integrable (fun w => A t w^n * F p w) P := by
    apply ((iA t).const_mul C).mono' (((mA t).pow_const n).mul (mF p)).aestronglyMeasurable
    filter_upwards with w
    change ‖A t w^n * F p w‖ ≤ C * ‖A t w‖^n
    rw [norm_mul, norm_pow]
    exact (mul_le_mul_of_nonneg_left (hC _) (pow_nonneg (norm_nonneg _) _)).trans_eq (mul_comm _ _)
  have hVa : Tendsto V (𝓝 p₀) (𝓝 (V p₀)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun w => ‖A p₀.1 w‖^n*C)
    · exact Eventually.of_forall fun p => (iF p₀.1 p).aestronglyMeasurable
    · exact Eventually.of_forall fun p => Eventually.of_forall fun w => by
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left (hC _) (pow_nonneg (norm_nonneg _) _)
    · exact (iA p₀.1).mul_const C
    · filter_upwards [(D.brownian 0).cont, ae_continuous_scalarAffineProcess b 0 (D.brownian 0).cont] with w hc hG
      have hA : Continuous (fun t => A t w) := continuous_scalarAffineExp b hc
      have hg : Continuous (fun t => G t w) := hG
      have h : Continuous (fun p : ℝ≥0 × ℝ => A p₀.1 w^n * F p w) :=
        continuous_const.mul (hf.comp (((hA.comp continuous_fst).mul continuous_snd).add (hg.comp continuous_fst)))
      exact h.tendsto p₀
  have hnorm (p : ℝ≥0 × ℝ) : ‖W p - V p‖ ≤ C * ∫ w, |A p.1 w^n - A p₀.1 w^n| ∂P := by
    have hdiff : Integrable (fun w => A p.1 w^n - A p₀.1 w^n) P := by
      have i (t : ℝ≥0) : Integrable (fun w => A t w^n) P :=
        (iA t).mono' (((mA t).pow_const n).aestronglyMeasurable)
          (Eventually.of_forall fun w => (norm_pow _ _).le)
      exact (i p.1).sub (i p₀.1)
    have h := integral_sub (iF p.1 p) (iF p₀.1 p)
    change ‖(∫ w, A p.1 w^n * F p w ∂P) - (∫ w, A p₀.1 w^n * F p w ∂P)‖ ≤ _
    rw [← h]
    simp_rw [← sub_mul]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    have I := ((iF p.1 p).sub (iF p₀.1 p)).congr
      (Eventually.of_forall fun w => (sub_mul _ _ _).symm)
    apply integral_mono I.norm (hdiff.abs.const_mul C)
    intro w
    change ‖(A p.1 w^n - A p₀.1 w^n) * F p w‖ ≤ C * |A p.1 w^n - A p₀.1 w^n|
    rw [norm_mul, Real.norm_eq_abs (A p.1 w^n - A p₀.1 w^n)]
    exact (mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)).trans_eq (mul_comm _ _)
  have hT := (tendsto_integral_abs_brownian_exp_pow_sub (D.brownian 0).toIsPreBrownianReal
    (b-1/2) n p₀.1).comp (continuous_fst.tendsto p₀)
  have hW : Tendsto (fun p => W p-V p) (𝓝 p₀) (𝓝 0) := by
    apply squeeze_zero_norm' (Eventually.of_forall hnorm)
    simpa [A, affineSlope, scalarAffineExp] using hT.const_mul C
  have ht := hW.add hVa
  change Tendsto W (𝓝 p₀) (𝓝 (V p₀))
  simpa only [sub_add_cancel, zero_add] using ht

/-- Every spatial derivative of a bounded smooth test's transition
expectation is continuous in the time–starting-point pair. -/
theorem continuous_iteratedDeriv_scalarAffineTestOrbit (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hbound : ∀ n, ∃ C, ∀ x, ‖iteratedDeriv n f x‖ ≤ C) (n : ℕ) :
    Continuous (fun p : ℝ≥0 × ℝ => iteratedDeriv n (scalarAffineTestOrbit D b f p.1) p.2) := by
  obtain ⟨C,hC⟩ := hbound n
  simp_rw [scalarAffineTestOrbit_eq_affineExpectation D b hf.continuous.measurable,
    iteratedDeriv_scalarAffineExpectation (measurable_affineSlope D b _).aemeasurable
      (measurable_affineTranslation D b _).aemeasurable hf hbound (integral_pow_affineSlope D b _)]
  exact continuous_weighted_affineExpectation D b (ContDiff.continuous_iteratedDeriv n hf (by simp)) n C hC

/-- Every bounded continuous test has a jointly continuous transition
expectation on all times and starting points. -/
theorem continuous_scalarAffineTestOrbit (D : SourceBrownianBasis 1 Ω P) (b : ℝ)
    {f : ℝ → ℝ} (hf : Continuous f) (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) :
    Continuous (fun p : ℝ≥0 × ℝ => scalarAffineTestOrbit D b f p.1 p.2) := by
  simp_rw [scalarAffineTestOrbit_eq_affineExpectation D b hf.measurable, scalarAffineExpectation]
  simpa only [pow_zero, one_mul] using continuous_weighted_affineExpectation D b hf 0 C hC

/-- The actual transition expectation at each time is smooth in its start. -/
theorem contDiff_scalarAffineTestOrbit (D : SourceBrownianBasis 1 Ω P) (b : ℝ) (t : ℝ≥0)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hbound : ∀ n, ∃ C, ∀ x, ‖iteratedDeriv n f x‖ ≤ C) :
    ContDiff ℝ ∞ (scalarAffineTestOrbit D b f t) := by
  rw [scalarAffineTestOrbit_eq_affineExpectation D b hf.continuous.measurable]
  exact contDiff_scalarAffineExpectation (measurable_affineSlope D b _).aemeasurable
    (measurable_affineTranslation D b _).aemeasurable hf hbound (integral_pow_affineSlope D b t)

/-- The exact Gaussian moment controls the space derivatives uniformly in
bounded time intervals and over all starting states. -/
theorem norm_iteratedDeriv_scalarAffineTestOrbit_le (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) (t : ℝ≥0) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hbound : ∀ n, ∃ C, ∀ x, ‖iteratedDeriv n f x‖ ≤ C) (n : ℕ) (x C : ℝ)
    (hC : ∀ y, ‖iteratedDeriv n f y‖ ≤ C) :
    ‖iteratedDeriv n (scalarAffineTestOrbit D b f t) x‖ ≤
      C * Real.exp ((n : ℝ)*(b-1/2)*(t : ℝ)+(t : ℝ)*(n : ℝ)^2/2) := by
  rw [scalarAffineTestOrbit_eq_affineExpectation D b hf.continuous.measurable,
    ← integral_brownian_exp_nat (D.brownian 0).toIsPreBrownianReal (b-1/2) t n]
  exact norm_iteratedDeriv_scalarAffineExpectation_le (measurable_affineSlope D b t).aemeasurable
    (measurable_affineTranslation D b t).aemeasurable hf hbound (integral_pow_affineSlope D b t) n x C hC

/-- For the actual transition law, the first and second derivatives of a
smooth bounded primitive have the weighted bounds required by (77). -/
theorem weighted_iteratedDeriv_scalarAffineTestOrbit_bounded (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) (t : ℝ≥0) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (h0 : ∃ C, ∀ x, ‖f x‖ ≤ C) (hc : HasCompactSupport (deriv f))
    {n : ℕ} (hn : 0 < n) (hn2 : n ≤ 2) :
    ∃ C, ∀ x, ‖x^n * iteratedDeriv n (scalarAffineTestOrbit D b f t) x‖ ≤ C := by
  rw [scalarAffineTestOrbit_eq_affineExpectation D b hf.continuous.measurable]
  exact weighted_iteratedDeriv_scalarAffineExpectation_bounded (measurable_affineSlope D b t).aemeasurable
    (memLp_scalarAffineOffset D b t) hf h0 hc (integral_pow_affineSlope D b t) hn hn2

end ISDE.Finite
