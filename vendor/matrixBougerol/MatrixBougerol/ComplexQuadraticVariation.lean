module

public import LaguerreEvolution.Internal.BrownianCrossVariation
public import Mathlib.Analysis.Complex.Basic

/-!
Finite-mesh complex Brownian quadratic variation, with the normalization of
arXiv:1707.09915v2, pages 4 and 7. The real and imaginary Brownian components
each have variance t. These are actual sums of process increments; no formal
stochastic differentials or assumed quadratic-variation identities are used.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal

namespace MatrixBougerol.ComplexQuadraticVariation

/-- The literal complex process with prescribed real and imaginary parts. -/
noncomputable def complexProcess {Ω : Type*} (B C : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℂ := ⟨B t ω, C t ω⟩

/-- Bilinear quadratic sum on an arbitrary finite time mesh. -/
noncomputable def complexQuadraticSum {Ω : Type*} (B C : ℝ≥0 → Ω → ℝ)
    (t : ℕ → ℝ≥0) (N : ℕ) (ω : Ω) : ℂ :=
  ∑ i ∈ Finset.range N,
    (complexProcess B C (t (i + 1)) ω - complexProcess B C (t i) ω) ^ 2

/-- Sesquilinear quadratic sum, with conjugation in the second factor. -/
noncomputable def complexConjugateQuadraticSum {Ω : Type*} (B C : ℝ≥0 → Ω → ℝ)
    (t : ℕ → ℝ≥0) (N : ℕ) (ω : Ω) : ℂ :=
  ∑ i ∈ Finset.range N,
    (complexProcess B C (t (i + 1)) ω - complexProcess B C (t i) ω) *
      star (complexProcess B C (t (i + 1)) ω - complexProcess B C (t i) ω)

lemma complexQuadraticSum_re {Ω : Type*} (B C : ℝ≥0 → Ω → ℝ)
    (t : ℕ → ℝ≥0) (N : ℕ) (ω : Ω) :
    (complexQuadraticSum B C t N ω).re =
      brownianQuadraticSum B t N ω - brownianQuadraticSum C t N ω := by
  simp [complexQuadraticSum, complexProcess, brownianQuadraticSum,
    pow_two, Finset.sum_sub_distrib]

lemma complexQuadraticSum_im {Ω : Type*} (B C : ℝ≥0 → Ω → ℝ)
    (t : ℕ → ℝ≥0) (N : ℕ) (ω : Ω) :
    (complexQuadraticSum B C t N ω).im =
      2 * weightedBrownianCrossSum B C t (fun _ _ => 1) N ω := by
  simp only [complexQuadraticSum, Complex.im_sum, weightedBrownianCrossSum,
    one_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp [complexProcess, crossBrownianIncrement, pow_two]
  ring

lemma complexConjugateQuadraticSum_re {Ω : Type*} (B C : ℝ≥0 → Ω → ℝ)
    (t : ℕ → ℝ≥0) (N : ℕ) (ω : Ω) :
    (complexConjugateQuadraticSum B C t N ω).re =
      brownianQuadraticSum B t N ω + brownianQuadraticSum C t N ω := by
  simp only [complexConjugateQuadraticSum, Complex.re_sum, brownianQuadraticSum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  simp [complexProcess]
  ring

lemma complexConjugateQuadraticSum_im {Ω : Type*} (B C : ℝ≥0 → Ω → ℝ)
    (t : ℕ → ℝ≥0) (N : ℕ) (ω : Ω) :
    (complexConjugateQuadraticSum B C t N ω).im = 0 := by
  simp only [complexConjugateQuadraticSum, Complex.im_sum]
  apply Finset.sum_eq_zero
  intro i hi
  simp [complexProcess]
  ring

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

include hB in
set_option backward.isDefEq.respectTransparency false in
lemma brownianQuadraticSum_memLp_two (t : ℕ → ℝ≥0) (N : ℕ) :
    MemLp (brownianQuadraticSum B t N) 2 P := by
  have h := (centeredQuadraticSum_memLp_two hB t N).add
    (memLp_const ((t N : ℝ) - t 0))
  rw [centeredQuadraticSum_eq_error] at h
  exact h.ae_eq (Filter.Eventually.of_forall (fun ω => by
    change (brownianQuadraticSum B t N ω - ((t N : ℝ) - t 0)) +
      ((t N : ℝ) - t 0) = brownianQuadraticSum B t N ω
    ring))

include hB hC ℱ hcross hjoint in
set_option backward.isDefEq.respectTransparency false in
lemma complexQuadraticSum_memLp_two (t : ℕ → ℝ≥0) (ht : Monotone t) (N : ℕ) :
    MemLp (complexQuadraticSum B C t N) 2 P := by
  apply memLp_re_im_iff.mp
  constructor
  · have h := (brownianQuadraticSum_memLp_two hB t N).sub
      (brownianQuadraticSum_memLp_two hC t N)
    apply h.ae_eq
    filter_upwards [] with ω
    change brownianQuadraticSum B t N ω - brownianQuadraticSum C t N ω =
      (complexQuadraticSum B C t N ω).re
    exact (complexQuadraticSum_re B C t N ω).symm
  · simpa only [RCLike.im_eq_complex_im, complexQuadraticSum_im] using
      (weightedBrownianCrossSum_memLp_two hB hC ℱ hcross hjoint t ht
        (fun _ _ => 1) (fun _ => stronglyMeasurable_const)
        (fun _ => memLp_const 1) N).const_mul 2

include hB hC in
set_option backward.isDefEq.respectTransparency false in
lemma complexConjugateQuadraticSum_memLp_two (t : ℕ → ℝ≥0) (N : ℕ) :
    MemLp (complexConjugateQuadraticSum B C t N) 2 P := by
  apply memLp_re_im_iff.mp
  constructor
  · have h := (brownianQuadraticSum_memLp_two hB t N).add
      (brownianQuadraticSum_memLp_two hC t N)
    apply h.ae_eq
    filter_upwards [] with ω
    change brownianQuadraticSum B t N ω + brownianQuadraticSum C t N ω =
      (complexConjugateQuadraticSum B C t N ω).re
    exact (complexConjugateQuadraticSum_re B C t N ω).symm
  · simpa only [RCLike.im_eq_complex_im, complexConjugateQuadraticSum_im] using
      (memLp_const (0 : ℝ) : MemLp (fun _ : Ω => (0 : ℝ)) 2 P)

include hB hC hBa hCa hindB hindC hcross hjoint in
set_option backward.isDefEq.respectTransparency false in
/-- Quantitative L² bound for the complex bilinear quadratic sum. -/
lemma complex_uniform_quadratic_energy_le (T : ℝ≥0) (n : ℕ) :
    (∫ ω, ‖complexQuadraticSum B C (uniformItoTime T n) (n + 1) ω‖ ^ 2 ∂P) ≤
      12 * (T : ℝ) ^ 2 / (n + 1) := by
  let t := uniformItoTime T n
  let a : Ω → ℝ := fun ω => brownianQuadraticSum B t (n + 1) ω - T
  let b : Ω → ℝ := fun ω => brownianQuadraticSum C t (n + 1) ω - T
  let c := weightedBrownianCrossSum B C t (fun _ _ => 1) (n + 1)
  have ha : MemLp a 2 P := (brownianQuadraticSum_memLp_two hB t (n + 1)).sub
    (memLp_const (T : ℝ))
  have hb : MemLp b 2 P := (brownianQuadraticSum_memLp_two hC t (n + 1)).sub
    (memLp_const (T : ℝ))
  have hc : MemLp c 2 P := weightedBrownianCrossSum_memLp_two hB hC ℱ hcross hjoint
    t (uniformItoTime_mono T n) (fun _ _ => 1) (fun _ => stronglyMeasurable_const)
    (fun _ => memLp_const 1) (n + 1)
  have hbound := integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun ω => sq_nonneg
      ‖complexQuadraticSum B C t (n + 1) ω‖))
    (((ha.integrable_sq.const_mul 2).add (hb.integrable_sq.const_mul 2)).add
      (hc.integrable_sq.const_mul 4))
    (Filter.Eventually.of_forall (fun ω => by
      change ‖complexQuadraticSum B C t (n + 1) ω‖ ^ 2 ≤
        2 * a ω ^ 2 + 2 * b ω ^ 2 + 4 * c ω ^ 2
      rw [Complex.sq_norm, Complex.normSq_apply, complexQuadraticSum_re,
        complexQuadraticSum_im]
      dsimp [a, b, c]
      nlinarith [sq_nonneg (a ω + b ω)]))
  change (∫ ω, ‖complexQuadraticSum B C t (n + 1) ω‖ ^ 2 ∂P) ≤
    ∫ ω, 2 * a ω ^ 2 + 2 * b ω ^ 2 + 4 * c ω ^ 2 ∂P at hbound
  have hab : Integrable (fun ω => 2 * a ω ^ 2 + 2 * b ω ^ 2) P := by
    convert! (ha.integrable_sq.const_mul 2).add (hb.integrable_sq.const_mul 2) using 1
  rw [integral_add hab
    (hc.integrable_sq.const_mul 4),
    integral_add (ha.integrable_sq.const_mul 2) (hb.integrable_sq.const_mul 2),
    integral_const_mul, integral_const_mul, integral_const_mul] at hbound
  have hEa := brownian_uniform_quadratic_error hB ℱ hBa hindB T n
  have hEb := brownian_uniform_quadratic_error hC ℱ hCa hindC T n
  have hEc := brownian_uniform_cross_energy hB hC ℱ hBa hCa hcross hjoint T n
  change (∫ ω, a ω ^ 2 ∂P) = _ at hEa
  change (∫ ω, b ω ^ 2 ∂P) = _ at hEb
  change (∫ ω, c ω ^ 2 ∂P) = _ at hEc
  rw [hEa, hEb, hEc] at hbound
  calc
    _ ≤ _ := hbound
    _ = _ := by ring

include hB hC hBa hCa hindB hindC in
/-- The conjugate quadratic sum has the paper's limiting covariance 2t. -/
lemma complex_uniform_conjugate_quadratic_energy_le (T : ℝ≥0) (n : ℕ) :
    (∫ ω, ‖complexConjugateQuadraticSum B C (uniformItoTime T n) (n + 1) ω -
      (2 * (T : ℝ) : ℂ)‖ ^ 2 ∂P) ≤ 8 * (T : ℝ) ^ 2 / (n + 1) := by
  let t := uniformItoTime T n
  let a : Ω → ℝ := fun ω => brownianQuadraticSum B t (n + 1) ω - T
  let b : Ω → ℝ := fun ω => brownianQuadraticSum C t (n + 1) ω - T
  have ha : MemLp a 2 P := (brownianQuadraticSum_memLp_two hB t (n + 1)).sub
    (memLp_const (T : ℝ))
  have hb : MemLp b 2 P := (brownianQuadraticSum_memLp_two hC t (n + 1)).sub
    (memLp_const (T : ℝ))
  have hbound := integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun ω => sq_nonneg
      ‖complexConjugateQuadraticSum B C t (n + 1) ω - (2 * (T : ℝ) : ℂ)‖))
    ((ha.integrable_sq.const_mul 2).add (hb.integrable_sq.const_mul 2))
    (Filter.Eventually.of_forall (fun ω => by
      change ‖complexConjugateQuadraticSum B C t (n + 1) ω -
        (2 * (T : ℝ) : ℂ)‖ ^ 2 ≤ 2 * a ω ^ 2 + 2 * b ω ^ 2
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im,
        complexConjugateQuadraticSum_re, complexConjugateQuadraticSum_im]
      dsimp [a, b]
      nlinarith [sq_nonneg (a ω - b ω)]))
  change (∫ ω, ‖complexConjugateQuadraticSum B C t (n + 1) ω -
    (2 * (T : ℝ) : ℂ)‖ ^ 2 ∂P) ≤ ∫ ω, 2 * a ω ^ 2 + 2 * b ω ^ 2 ∂P at hbound
  rw [integral_add (ha.integrable_sq.const_mul 2) (hb.integrable_sq.const_mul 2),
    integral_const_mul, integral_const_mul] at hbound
  have hEa := brownian_uniform_quadratic_error hB ℱ hBa hindB T n
  have hEb := brownian_uniform_quadratic_error hC ℱ hCa hindC T n
  change (∫ ω, a ω ^ 2 ∂P) = _ at hEa
  change (∫ ω, b ω ^ 2 ∂P) = _ at hEb
  rw [hEa, hEb] at hbound
  calc
    _ ≤ _ := hbound
    _ = _ := by ring

include hB hC hBa hCa hindB hindC hcross hjoint in
/-- Uniform-mesh sums of (ΔZ)² converge to zero in mean square. -/
lemma complex_uniform_quadratic_mean_square_tendsto (T : ℝ≥0) :
    Tendsto (fun n => ∫ ω,
      ‖complexQuadraticSum B C (uniformItoTime T n) (n + 1) ω‖ ^ 2 ∂P)
      atTop (nhds 0) := by
  apply squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _))
    (fun n => complex_uniform_quadratic_energy_le hB hC ℱ hBa hCa
      hindB hindC hcross hjoint T n)
  exact tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)

include hB hC hBa hCa hindB hindC in
/-- Uniform-mesh sums of ΔZ·conj(ΔZ) converge to 2t in mean square. -/
lemma complex_uniform_conjugate_quadratic_mean_square_tendsto (T : ℝ≥0) :
    Tendsto (fun n => ∫ ω,
      ‖complexConjugateQuadraticSum B C (uniformItoTime T n) (n + 1) ω -
        (2 * (T : ℝ) : ℂ)‖ ^ 2 ∂P) atTop (nhds 0) := by
  apply squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _))
    (fun n => complex_uniform_conjugate_quadratic_energy_le hB hC ℱ hBa hCa
      hindB hindC T n)
  exact tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)

end MatrixBougerol.ComplexQuadraticVariation
