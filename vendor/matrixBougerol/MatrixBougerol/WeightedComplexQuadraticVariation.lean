module

public import MatrixBougerol.ComplexQuadraticVariation








@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal MatrixBougerol.ComplexQuadraticVariation

namespace MatrixBougerol.WeightedComplexQuadraticVariation

/-- The literal predictable weighted bilinear quadratic sum. -/
noncomputable def weightedComplexQuadraticSum {Ω : Type*} (B C : ℝ≥0 → Ω → ℝ)
    (t : ℕ → ℝ≥0) (ξ : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) : ℂ :=
  ∑ i ∈ Finset.range N, (ξ i ω : ℂ) *
    (complexProcess B C (t (i + 1)) ω - complexProcess B C (t i) ω) ^ 2

/-- Weighted sesquilinear quadratic sum after subtracting its 2 dt compensator. -/
noncomputable def weightedComplexConjugateError {Ω : Type*} (B C : ℝ≥0 → Ω → ℝ)
    (t : ℕ → ℝ≥0) (ξ : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) : ℂ :=
  ∑ i ∈ Finset.range N, (ξ i ω : ℂ) *
    ((complexProcess B C (t (i + 1)) ω - complexProcess B C (t i) ω) *
      star (complexProcess B C (t (i + 1)) ω - complexProcess B C (t i) ω) -
        (2 * ((t (i + 1) : ℝ) - t i) : ℂ))

lemma weightedComplexConjugateError_eq_sum_sub {Ω : Type*}
    (B C : ℝ≥0 → Ω → ℝ) (t : ℕ → ℝ≥0) (ξ : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    weightedComplexConjugateError B C t ξ N ω =
      (∑ i ∈ Finset.range N, (ξ i ω : ℂ) *
        (complexProcess B C (t (i + 1)) ω - complexProcess B C (t i) ω) *
          star (complexProcess B C (t (i + 1)) ω - complexProcess B C (t i) ω)) -
      (2 * ∑ i ∈ Finset.range N, ξ i ω * ((t (i + 1) : ℝ) - t i) : ℂ) := by
  unfold weightedComplexConjugateError
  rw [Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  push_cast
  ring

lemma weightedComplexQuadraticSum_re {Ω : Type*} (B C : ℝ≥0 → Ω → ℝ)
    (t : ℕ → ℝ≥0) (ξ : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    (weightedComplexQuadraticSum B C t ξ N ω).re =
      weightedCenteredQuadraticSum B t ξ N ω -
        weightedCenteredQuadraticSum C t ξ N ω := by
  simp only [weightedComplexQuadraticSum, Complex.re_sum,
    weightedCenteredQuadraticSum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  simp [complexProcess, centeredBrownianSquare, pow_two]
  ring

lemma weightedComplexQuadraticSum_im {Ω : Type*} (B C : ℝ≥0 → Ω → ℝ)
    (t : ℕ → ℝ≥0) (ξ : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    (weightedComplexQuadraticSum B C t ξ N ω).im =
      2 * weightedBrownianCrossSum B C t ξ N ω := by
  simp only [weightedComplexQuadraticSum, Complex.im_sum, weightedBrownianCrossSum,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp [complexProcess, crossBrownianIncrement, pow_two]
  ring

lemma weightedComplexConjugateError_re {Ω : Type*} (B C : ℝ≥0 → Ω → ℝ)
    (t : ℕ → ℝ≥0) (ξ : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    (weightedComplexConjugateError B C t ξ N ω).re =
      weightedCenteredQuadraticSum B t ξ N ω +
        weightedCenteredQuadraticSum C t ξ N ω := by
  simp only [weightedComplexConjugateError, Complex.re_sum,
    weightedCenteredQuadraticSum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  simp [complexProcess, centeredBrownianSquare, pow_two]
  ring

lemma weightedComplexConjugateError_im {Ω : Type*} (B C : ℝ≥0 → Ω → ℝ)
    (t : ℕ → ℝ≥0) (ξ : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    (weightedComplexConjugateError B C t ξ N ω).im = 0 := by
  simp only [weightedComplexConjugateError, Complex.im_sum]
  apply Finset.sum_eq_zero
  intro i hi
  have hz : ((complexProcess B C (t (i + 1)) ω - complexProcess B C (t i) ω) *
      star (complexProcess B C (t (i + 1)) ω - complexProcess B C (t i) ω) -
        (2 * ((t (i + 1) : ℝ) - t i) : ℂ)).im = 0 := by
    simp [complexProcess]
    ring
  simp only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, hz,
    mul_zero, zero_mul, add_zero]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {B C : ℝ≥0 → Ω → ℝ}
  (hB : IsPreBrownianReal B P) (hC : IsPreBrownianReal C P)
  (ℱ : Filtration ℝ≥0 mΩ)
  (hBa : StronglyAdapted ℱ B) (hCa : StronglyAdapted ℱ C)
  (hindB : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
  (hindC : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => C t ω - C s ω) inferInstance) (ℱ s) P)
  (hcross : ∀ s t, s ≤ t →
    IndepFun (fun ω => B t ω - B s ω) (fun ω => C t ω - C s ω) P)
  (hjoint : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => (B t ω - B s ω, C t ω - C s ω))
      inferInstance) (ℱ s) P)

include hB hC hindB hindC hcross hjoint in
set_option backward.isDefEq.respectTransparency false in
lemma weightedComplexQuadraticSum_memLp_two (t : ℕ → ℝ≥0) (ht : Monotone t)
    (ξ : ℕ → Ω → ℝ) (hξ : ∀ i, StronglyMeasurable[ℱ (t i)] (ξ i))
    (hξ2 : ∀ i, MemLp (ξ i) 2 P) (N : ℕ) :
    MemLp (weightedComplexQuadraticSum B C t ξ N) 2 P := by
  apply memLp_re_im_iff.mp
  constructor
  · have h := (weightedCenteredQuadraticSum_memLp_two hB ℱ hindB t ht ξ hξ hξ2 N).sub
      (weightedCenteredQuadraticSum_memLp_two hC ℱ hindC t ht ξ hξ hξ2 N)
    apply h.ae_eq
    filter_upwards [] with ω
    change weightedCenteredQuadraticSum B t ξ N ω -
      weightedCenteredQuadraticSum C t ξ N ω = (weightedComplexQuadraticSum B C t ξ N ω).re
    exact (weightedComplexQuadraticSum_re B C t ξ N ω).symm
  · simpa only [RCLike.im_eq_complex_im, weightedComplexQuadraticSum_im] using
      (weightedBrownianCrossSum_memLp_two hB hC ℱ hcross hjoint t ht ξ hξ hξ2 N).const_mul 2

include hB hC hindB hindC in
set_option backward.isDefEq.respectTransparency false in
lemma weightedComplexConjugateError_memLp_two (t : ℕ → ℝ≥0) (ht : Monotone t)
    (ξ : ℕ → Ω → ℝ) (hξ : ∀ i, StronglyMeasurable[ℱ (t i)] (ξ i))
    (hξ2 : ∀ i, MemLp (ξ i) 2 P) (N : ℕ) :
    MemLp (weightedComplexConjugateError B C t ξ N) 2 P := by
  apply memLp_re_im_iff.mp
  constructor
  · have h := (weightedCenteredQuadraticSum_memLp_two hB ℱ hindB t ht ξ hξ hξ2 N).add
      (weightedCenteredQuadraticSum_memLp_two hC ℱ hindC t ht ξ hξ hξ2 N)
    apply h.ae_eq
    filter_upwards [] with ω
    change weightedCenteredQuadraticSum B t ξ N ω +
      weightedCenteredQuadraticSum C t ξ N ω = (weightedComplexConjugateError B C t ξ N ω).re
    exact (weightedComplexConjugateError_re B C t ξ N ω).symm
  · simpa only [RCLike.im_eq_complex_im, weightedComplexConjugateError_im] using
      (memLp_const (0 : ℝ) : MemLp (fun _ : Ω => (0 : ℝ)) 2 P)

include hB hC hBa hCa hindB hindC hcross hjoint in
set_option backward.isDefEq.respectTransparency false in
/-- Conditional estimate for predictable weights bounded by deterministic A. -/
lemma weighted_complex_uniform_quadratic_energy_le (T : ℝ≥0) (n : ℕ)
    (ξ : ℕ → Ω → ℝ) (hξ : ∀ i, StronglyMeasurable[ℱ (uniformItoTime T n i)] (ξ i))
    (A : ℝ) (hA : 0 ≤ A) (hξA : ∀ i, ∀ᵐ ω ∂P, ‖ξ i ω‖ ≤ A) :
    (∫ ω, ‖weightedComplexQuadraticSum B C (uniformItoTime T n) ξ (n + 1) ω‖ ^ 2 ∂P) ≤
      12 * A ^ 2 * (T : ℝ) ^ 2 / (n + 1) := by
  let t := uniformItoTime T n
  let a := weightedCenteredQuadraticSum B t ξ (n + 1)
  let b := weightedCenteredQuadraticSum C t ξ (n + 1)
  let c := weightedBrownianCrossSum B C t ξ (n + 1)
  have hξ2 : ∀ i, MemLp (ξ i) 2 P := fun i =>
    MemLp.of_bound (((hξ i).mono (ℱ.le _)).aestronglyMeasurable) A (hξA i)
  have ha : MemLp a 2 P := weightedCenteredQuadraticSum_memLp_two hB ℱ hindB
    t (uniformItoTime_mono T n) ξ hξ hξ2 (n + 1)
  have hb : MemLp b 2 P := weightedCenteredQuadraticSum_memLp_two hC ℱ hindC
    t (uniformItoTime_mono T n) ξ hξ hξ2 (n + 1)
  have hc : MemLp c 2 P := weightedBrownianCrossSum_memLp_two hB hC ℱ hcross hjoint
    t (uniformItoTime_mono T n) ξ hξ hξ2 (n + 1)
  have hbound := integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun ω => sq_nonneg
      ‖weightedComplexQuadraticSum B C t ξ (n + 1) ω‖))
    (((ha.integrable_sq.const_mul 2).add (hb.integrable_sq.const_mul 2)).add
      (hc.integrable_sq.const_mul 4))
    (Filter.Eventually.of_forall (fun ω => by
      change ‖weightedComplexQuadraticSum B C t ξ (n + 1) ω‖ ^ 2 ≤
        2 * a ω ^ 2 + 2 * b ω ^ 2 + 4 * c ω ^ 2
      rw [Complex.sq_norm, Complex.normSq_apply, weightedComplexQuadraticSum_re,
        weightedComplexQuadraticSum_im]
      nlinarith [sq_nonneg (a ω + b ω)]))
  change (∫ ω, ‖weightedComplexQuadraticSum B C t ξ (n + 1) ω‖ ^ 2 ∂P) ≤
    ∫ ω, 2 * a ω ^ 2 + 2 * b ω ^ 2 + 4 * c ω ^ 2 ∂P at hbound
  have hab : Integrable (fun ω => 2 * a ω ^ 2 + 2 * b ω ^ 2) P := by
    convert! (ha.integrable_sq.const_mul 2).add (hb.integrable_sq.const_mul 2) using 1
  rw [integral_add hab (hc.integrable_sq.const_mul 4),
    integral_add (ha.integrable_sq.const_mul 2) (hb.integrable_sq.const_mul 2),
    integral_const_mul, integral_const_mul, integral_const_mul] at hbound
  have hEa := brownian_uniform_weighted_quadratic_error_le hB ℱ hBa hindB T n ξ hξ A hA hξA
  have hEb := brownian_uniform_weighted_quadratic_error_le hC ℱ hCa hindC T n ξ hξ A hA hξA
  have hEc := brownian_uniform_weighted_cross_error_le hB hC ℱ hBa hCa hcross hjoint T n ξ hξ A hA hξA
  change (∫ ω, a ω ^ 2 ∂P) ≤ _ at hEa
  change (∫ ω, b ω ^ 2 ∂P) ≤ _ at hEb
  change (∫ ω, c ω ^ 2 ∂P) ≤ _ at hEc
  calc
    _ ≤ _ := hbound
    _ ≤ 2 * (2 * A ^ 2 * (T : ℝ) ^ 2 / (n + 1)) +
        2 * (2 * A ^ 2 * (T : ℝ) ^ 2 / (n + 1)) +
        4 * (A ^ 2 * (T : ℝ) ^ 2 / (n + 1)) := by gcongr
    _ = _ := by ring

include hB hC hBa hCa hindB hindC in
set_option backward.isDefEq.respectTransparency false in
/-- Conditional compensated conjugate estimate for bounded predictable weights. -/
lemma weighted_complex_uniform_conjugate_energy_le (T : ℝ≥0) (n : ℕ)
    (ξ : ℕ → Ω → ℝ) (hξ : ∀ i, StronglyMeasurable[ℱ (uniformItoTime T n i)] (ξ i))
    (A : ℝ) (hA : 0 ≤ A) (hξA : ∀ i, ∀ᵐ ω ∂P, ‖ξ i ω‖ ≤ A) :
    (∫ ω, ‖weightedComplexConjugateError B C (uniformItoTime T n) ξ (n + 1) ω‖ ^ 2 ∂P) ≤
      8 * A ^ 2 * (T : ℝ) ^ 2 / (n + 1) := by
  let t := uniformItoTime T n
  let a := weightedCenteredQuadraticSum B t ξ (n + 1)
  let b := weightedCenteredQuadraticSum C t ξ (n + 1)
  have hξ2 : ∀ i, MemLp (ξ i) 2 P := fun i =>
    MemLp.of_bound (((hξ i).mono (ℱ.le _)).aestronglyMeasurable) A (hξA i)
  have ha : MemLp a 2 P := weightedCenteredQuadraticSum_memLp_two hB ℱ hindB
    t (uniformItoTime_mono T n) ξ hξ hξ2 (n + 1)
  have hb : MemLp b 2 P := weightedCenteredQuadraticSum_memLp_two hC ℱ hindC
    t (uniformItoTime_mono T n) ξ hξ hξ2 (n + 1)
  have hbound := integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun ω => sq_nonneg
      ‖weightedComplexConjugateError B C t ξ (n + 1) ω‖))
    ((ha.integrable_sq.const_mul 2).add (hb.integrable_sq.const_mul 2))
    (Filter.Eventually.of_forall (fun ω => by
      change ‖weightedComplexConjugateError B C t ξ (n + 1) ω‖ ^ 2 ≤
        2 * a ω ^ 2 + 2 * b ω ^ 2
      rw [Complex.sq_norm, Complex.normSq_apply, weightedComplexConjugateError_re,
        weightedComplexConjugateError_im]
      nlinarith [sq_nonneg (a ω - b ω)]))
  change (∫ ω, ‖weightedComplexConjugateError B C t ξ (n + 1) ω‖ ^ 2 ∂P) ≤
    ∫ ω, 2 * a ω ^ 2 + 2 * b ω ^ 2 ∂P at hbound
  rw [integral_add (ha.integrable_sq.const_mul 2) (hb.integrable_sq.const_mul 2),
    integral_const_mul, integral_const_mul] at hbound
  have hEa := brownian_uniform_weighted_quadratic_error_le hB ℱ hBa hindB T n ξ hξ A hA hξA
  have hEb := brownian_uniform_weighted_quadratic_error_le hC ℱ hCa hindC T n ξ hξ A hA hξA
  change (∫ ω, a ω ^ 2 ∂P) ≤ _ at hEa
  change (∫ ω, b ω ^ 2 ∂P) ≤ _ at hEb
  calc
    _ ≤ _ := hbound
    _ ≤ 2 * (2 * A ^ 2 * (T : ℝ) ^ 2 / (n + 1)) +
        2 * (2 * A ^ 2 * (T : ℝ) ^ 2 / (n + 1)) := by gcongr
    _ = _ := by ring

include hB hC hBa hCa hindB hindC hcross hjoint in
/-- Bounded predictable bilinear weighted sums converge to zero in mean square. -/
lemma weighted_complex_uniform_quadratic_mean_square_tendsto (T : ℝ≥0)
    (ξ : ℕ → ℕ → Ω → ℝ)
    (hξ : ∀ n i, StronglyMeasurable[ℱ (uniformItoTime T n i)] (ξ n i))
    (A : ℝ) (hA : 0 ≤ A) (hξA : ∀ n i, ∀ᵐ ω ∂P, ‖ξ n i ω‖ ≤ A) :
    Tendsto (fun n => ∫ ω,
      ‖weightedComplexQuadraticSum B C (uniformItoTime T n) (ξ n) (n + 1) ω‖ ^ 2 ∂P)
      atTop (nhds 0) := by
  apply squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _))
    (fun n => weighted_complex_uniform_quadratic_energy_le hB hC ℱ hBa hCa
      hindB hindC hcross hjoint T n (ξ n) (hξ n) A hA (hξA n))
  exact tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)

include hB hC hBa hCa hindB hindC in
/-- The compensated bounded predictable conjugate sums converge in mean square. -/
lemma weighted_complex_uniform_conjugate_mean_square_tendsto (T : ℝ≥0)
    (ξ : ℕ → ℕ → Ω → ℝ)
    (hξ : ∀ n i, StronglyMeasurable[ℱ (uniformItoTime T n i)] (ξ n i))
    (A : ℝ) (hA : 0 ≤ A) (hξA : ∀ n i, ∀ᵐ ω ∂P, ‖ξ n i ω‖ ≤ A) :
    Tendsto (fun n => ∫ ω,
      ‖weightedComplexConjugateError B C (uniformItoTime T n) (ξ n) (n + 1) ω‖ ^ 2 ∂P)
      atTop (nhds 0) := by
  apply squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _))
    (fun n => weighted_complex_uniform_conjugate_energy_le hB hC ℱ hBa hCa
      hindB hindC T n (ξ n) (hξ n) A hA (hξA n))
  exact tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)

omit [IsProbabilityMeasure P] in
/-- Complex mean-square convergence to zero implies convergence in measure. -/
lemma complex_tendstoInMeasure_of_mean_square_tendsto (f : ℕ → Ω → ℂ)
    (hf : ∀ n, MemLp (f n) 2 P)
    (hlim : Tendsto (fun n => ∫ ω, ‖f n ω‖ ^ 2 ∂P) atTop (nhds 0)) :
    TendstoInMeasure P f atTop (fun _ => 0) := by
  have hnorm := real_tendstoInMeasure_of_mean_square_tendsto
    (fun n ω => ‖f n ω‖) (fun _ => 0)
    (fun n => by simpa only [sub_zero] using (hf n).norm)
    (by simpa only [sub_zero] using hlim)
  simpa only [tendstoInMeasure_iff_norm, sub_zero, Real.norm_eq_abs, abs_norm] using hnorm

include hB hC hBa hCa hindB hindC hcross hjoint in
/-- Bounded predictable bilinear weighted sums converge to zero in measure. -/
lemma weighted_complex_uniform_quadratic_tendstoInMeasure (T : ℝ≥0)
    (ξ : ℕ → ℕ → Ω → ℝ)
    (hξ : ∀ n i, StronglyMeasurable[ℱ (uniformItoTime T n i)] (ξ n i))
    (A : ℝ) (hA : 0 ≤ A) (hξA : ∀ n i, ∀ᵐ ω ∂P, ‖ξ n i ω‖ ≤ A) :
    TendstoInMeasure P
      (fun n => weightedComplexQuadraticSum B C (uniformItoTime T n) (ξ n) (n + 1))
      atTop (fun _ => 0) := by
  apply complex_tendstoInMeasure_of_mean_square_tendsto
  · intro n
    apply weightedComplexQuadraticSum_memLp_two hB hC ℱ hindB hindC hcross hjoint
      (uniformItoTime T n) (uniformItoTime_mono T n) (ξ n) (hξ n)
    intro i
    exact MemLp.of_bound (((hξ n i).mono (ℱ.le _)).aestronglyMeasurable) A (hξA n i)
  · exact weighted_complex_uniform_quadratic_mean_square_tendsto hB hC ℱ hBa hCa
      hindB hindC hcross hjoint T ξ hξ A hA hξA

include hB hC hBa hCa hindB hindC in
/-- Bounded predictable compensated conjugate sums converge to zero in measure. -/
lemma weighted_complex_uniform_conjugate_tendstoInMeasure (T : ℝ≥0)
    (ξ : ℕ → ℕ → Ω → ℝ)
    (hξ : ∀ n i, StronglyMeasurable[ℱ (uniformItoTime T n i)] (ξ n i))
    (A : ℝ) (hA : 0 ≤ A) (hξA : ∀ n i, ∀ᵐ ω ∂P, ‖ξ n i ω‖ ≤ A) :
    TendstoInMeasure P
      (fun n => weightedComplexConjugateError B C (uniformItoTime T n) (ξ n) (n + 1))
      atTop (fun _ => 0) := by
  apply complex_tendstoInMeasure_of_mean_square_tendsto
  · intro n
    apply weightedComplexConjugateError_memLp_two hB hC ℱ hindB hindC
      (uniformItoTime T n) (uniformItoTime_mono T n) (ξ n) (hξ n)
    intro i
    exact MemLp.of_bound (((hξ n i).mono (ℱ.le _)).aestronglyMeasurable) A (hξA n i)
  · exact weighted_complex_uniform_conjugate_mean_square_tendsto hB hC ℱ hBa hCa
      hindB hindC T ξ hξ A hA hξA

end MatrixBougerol.WeightedComplexQuadraticVariation
