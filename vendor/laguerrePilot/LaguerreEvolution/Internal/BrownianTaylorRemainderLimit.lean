module

public import LaguerreEvolution.Internal.TaylorMeshPathLimit
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic

/-! Actual convergence in measure of Brownian quadratic sums and C² Taylor remainders. -/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

namespace LaguerreGeneral.Internal

lemma real_tendstoInMeasure_of_mean_square_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (f : ℕ → Ω → ℝ) (g : Ω → ℝ)
    (hf : ∀ n, MemLp (fun ω => f n ω - g ω) 2 P)
    (hlim : Tendsto (fun n => ∫ ω, (f n ω - g ω) ^ 2 ∂P) atTop (nhds 0)) :
    TendstoInMeasure P f atTop g := by
  let D := fun n => (hf n).toLp (fun ω => f n ω - g ω)
  have heq (n) : ‖D n‖ ^ 2 = ∫ ω, (f n ω - g ω) ^ 2 ∂P := by
    rw [realL2_norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [(hf n).coeFn_toLp] with ω hω
    exact congrArg (fun r : ℝ => r ^ 2) hω
  have hn : Tendsto (fun n => ‖D n‖) atTop (nhds 0) := by
    have hsq : Tendsto (fun n => ‖D n‖ ^ 2) atTop (nhds 0) := by simpa only [heq] using hlim
    have h := (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
  have he (n) : eLpNorm (f n - g) 2 P = ENNReal.ofReal ‖D n‖ := by
    have h := Lp.enorm_toLp (hf n)
    rw [← ofReal_norm] at h
    exact h.symm
  simpa only [he, Function.comp_def, ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp hn

lemma brownian_uniform_quadratic_tendstoInMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (T : ℝ≥0) :
    TendstoInMeasure P (fun n => brownianQuadraticSum B (uniformItoTime T n) (n + 1)) atTop
      (fun _ => (T : ℝ)) := by
  apply real_tendstoInMeasure_of_mean_square_tendsto _ _ _
    (brownian_uniform_quadratic_mean_square_tendsto hB ℱ hBa hind T)
  intro n
  have h := centeredQuadraticSum_memLp_two hB (uniformItoTime T n) (n + 1)
  rw [centeredQuadraticSum_eq_error] at h
  simpa only [uniformItoTime_last, uniformItoTime_zero, NNReal.coe_zero, sub_zero] using h

lemma brownian_uniform_taylor_remainder_stronglyMeasurable {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (T : ℝ≥0) (n : ℕ) :
    StronglyMeasurable (fun ω => secondOrderTaylorSum f
      (fun i => B (uniformItoTime T n i) ω) (n + 1)) := by
  have hB (t) : StronglyMeasurable (B t) := (hBa t).mono (ℱ.le t)
  have hfd : Continuous (deriv f) := by
    simpa only [iteratedDeriv_one] using hf.continuous_iteratedDeriv 1 (by norm_num)
  have hfg : Continuous (iteratedDeriv 2 f) := hf.continuous_iteratedDeriv' 2
  have heq : (fun ω => secondOrderTaylorSum f (fun i => B (uniformItoTime T n i) ω) (n + 1)) =
      ∑ i ∈ Finset.range (n + 1), (fun ω => secondOrderTaylorRemainder f
        (B (uniformItoTime T n i) ω) (B (uniformItoTime T n (i + 1)) ω)) := by
    funext ω
    simp only [secondOrderTaylorSum, Finset.sum_apply]
  rw [heq]
  apply Finset.stronglyMeasurable_sum
  intro i _
  exact (((hf.continuous.comp_stronglyMeasurable (hB _)).sub
    (hf.continuous.comp_stronglyMeasurable (hB _))).sub
      ((hfd.comp_stronglyMeasurable (hB _)).mul ((hB _).sub (hB _)))).sub
        (((hfg.comp_stronglyMeasurable (hB _)).div stronglyMeasurable_const).mul (((hB _).sub (hB _)).pow 2))

lemma brownian_uniform_taylor_remainder_tendstoInMeasure {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (T : ℝ≥0) :
    TendstoInMeasure P (fun n ω => secondOrderTaylorSum f
      (fun i => B (uniformItoTime T n i) ω) (n + 1)) atTop (fun _ => 0) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n =>
    (brownian_uniform_taylor_remainder_stronglyMeasurable ℱ hBa f hf T n).aestronglyMeasurable)).mpr
  intro ns hns
  obtain ⟨ms, hms, hQ⟩ :=
    ((brownian_uniform_quadratic_tendstoInMeasure hB.toIsPreBrownianReal ℱ hBa hind T).comp
      hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ms, hms, ?_⟩
  filter_upwards [hQ, hB.cont] with ω hQω hc
  exact taylor_uniform_mesh_tendsto_of_quadratic_tendsto f hf B T ω hc
    (ns ∘ ms) (hns.comp hms).tendsto_atTop T hQω

end LaguerreGeneral.Internal
