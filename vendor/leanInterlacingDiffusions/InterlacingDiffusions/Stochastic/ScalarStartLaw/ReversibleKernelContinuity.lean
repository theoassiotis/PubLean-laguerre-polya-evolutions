module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ReversibleKernelTests

/-! Uniform bounded-test continuity at zero for integrable reversible
initial laws. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {E : Type*} [MeasurableSpace E]
  (ν : Measure E) [SFinite ν] (κ : ℝ≥0 → Kernel E E) [∀ t, IsFiniteKernel (κ t)]
  (hκ : ∀ t x, κ t x univ ≤ 1)
  (hrev : ∀ t, Measure.map Prod.swap (ν ⊗ₘ κ t) = ν ⊗ₘ κ t)

include hκ hrev in
/-- For a nonnegative initial density, reversibility bounds the
total difference by twice the lost overlap with that density. -/
theorem reversibleKernel_test_diff_le_overlap (t : ℝ≥0)
    (f : E → ℝ) (hf : Measurable f) (hfi : Integrable f ν) (hf0 : ∀ x, 0 ≤ f x)
    (g : E → ℝ) (hg : Measurable g) (hG : ∀ y, ‖g y‖ ≤ 1) :
    ‖(∫ x, f x * (∫ y, g y ∂κ t x) ∂ν) - ∫ x, f x * g x ∂ν‖ ≤
      2 * ((∫ x, f x ∂ν) - ∫ x, min (f x) (∫ y, f y ∂κ t x) ∂ν) := by
  let kf (x : E) := ∫ y, f y ∂κ t x
  have hkm : Measurable kf := hf.stronglyMeasurable.integral_kernel.measurable
  obtain ⟨hki,hK⟩ := reversibleKernel_nonnegative_integral_integrable ν (κ t) (hκ t)
    (hrev t) f hf hfi hf0
  have h0 (x : E) : 0 ≤ kf x := integral_nonneg hf0
  have hm : Integrable (fun x => min (f x) (kf x)) ν :=
    hfi.mono' (hf.min hkm).aestronglyMeasurable (ae_of_all _ (fun x => by
      rw [Real.norm_of_nonneg (le_min (hf0 x) (h0 x))]
      exact min_le_left _ _))
  have hp : Integrable (fun x => kf x*g x) ν := hki.mul_bdd hg.aestronglyMeasurable (ae_of_all _ hG)
  have hq : Integrable (fun x => f x*g x) ν := hfi.mul_bdd hg.aestronglyMeasurable (ae_of_all _ hG)
  rw [reversibleKernel_integral_product ν (κ t) (hκ t) (hrev t) f g hf hfi hg 1 zero_le_one hG,
    ← integral_sub hp hq]
  have hEq : (fun x => kf x*g x - f x*g x) = fun x => (kf x-f x)*g x :=
    funext fun _ => (sub_mul _ _ _).symm
  rw [hEq]
  have hN : (fun x => ‖kf x - f x‖) = fun x => kf x + f x - 2 * min (f x) (kf x) := by
    funext x
    rw [Real.norm_eq_abs]
    by_cases h : f x ≤ kf x
    · rw [min_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
    · rw [min_eq_right (le_of_not_ge h), abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))]
      ring
  calc
    _ ≤ ∫ x, ‖kf x - f x‖ ∂ν := by
      apply norm_integral_le_of_norm_le (hki.sub hfi).norm
      filter_upwards [] with x
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (hG x) (norm_nonneg _)).trans_eq (mul_one _)
    _ = (∫ x, kf x ∂ν) + (∫ x, f x ∂ν) - 2*(∫ x, min (f x) (kf x) ∂ν) := by
      have hSum : Integrable (fun x => kf x + f x) ν := hki.add hfi
      have hMin : Integrable (fun x => 2 * min (f x) (kf x)) ν := hm.const_mul 2
      rw [hN, integral_sub hSum hMin, integral_const_mul, integral_add hki hfi]
    _ ≤ _ := by linarith only [hK]

private theorem tendsto_reversibleKernel_overlap_at_zero
    (g : E → ℝ) (hgm : Measurable g) (hgi : Integrable g ν) (hg : ∀ x, 0 ≤ g x)
    (h0 : ∀ᵐ x ∂ν, Tendsto (fun t => ∫ y, g y ∂κ t x) (𝓝 0) (𝓝 (g x))) :
    Tendsto (fun t => ∫ x, min (g x) (∫ y, g y ∂κ t x) ∂ν) (𝓝 0) (𝓝 (∫ x, g x ∂ν)) := by
  apply tendsto_integral_filter_of_dominated_convergence g
  · exact Eventually.of_forall (fun t => (hgm.min hgm.stronglyMeasurable.integral_kernel.measurable).aestronglyMeasurable)
  · exact Eventually.of_forall (fun t => ae_of_all _ (fun x => by
      rw [Real.norm_of_nonneg (le_min (hg x) (integral_nonneg hg))]
      exact min_le_left _ _))
  · exact hgi
  · filter_upwards [h0] with x hx
    simpa only [min_self] using (tendsto_const_nhds (x := g x)).min hx

include hκ hrev in
/-- Genuine stochastic continuity at each start and density approximation
give continuity uniformly over all measurable tests of norm at most one. -/
theorem reversibleKernel_uniform_tests_at_zero
    (f : E → ℝ) (hf : Measurable f) (hfi : Integrable f ν)
    (hApprox : ∀ δ > (0 : ℝ), ∃ g : E → ℝ, Measurable g ∧ (∀ x, 0 ≤ g x) ∧ Integrable g ν ∧
      (∫ x, ‖f x - g x‖ ∂ν) ≤ δ ∧
      ∀ᵐ x ∂ν, Tendsto (fun t => ∫ y, g y ∂κ t x) (𝓝 0) (𝓝 (g x)))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ≥0), ∀ g : E → ℝ, Measurable g → (∀ x, ‖g x‖ ≤ 1) →
      ‖(∫ x, f x * (∫ y, g y ∂κ t x) ∂ν) - ∫ x, f x * g x ∂ν‖ < ε := by
  obtain ⟨q,hqm,hq,hqi,hfq,hq0⟩ := hApprox (ε/4) (by positivity)
  have ht := tendsto_reversibleKernel_overlap_at_zero ν κ q hqm hqi hq hq0
  have hzero : Tendsto (fun t => 2 * ((∫ x, q x ∂ν) - ∫ x, min (q x) (∫ y, q y ∂κ t x) ∂ν))
      (𝓝 0) (𝓝 0) := by
    simpa only [sub_self, mul_zero] using
      ((tendsto_const_nhds (x := ∫ x, q x ∂ν)).sub ht).const_mul 2
  filter_upwards [hzero (gt_mem_nhds (show 0 < ε/2 by positivity))] with t ht
  change 2 * ((∫ x, q x ∂ν) - ∫ x, min (q x) (∫ y, q y ∂κ t x) ∂ν) < ε/2 at ht
  intro g hg hG
  let Kg (x : E) := ∫ y, g y ∂κ t x
  have hKg : Measurable Kg := hg.stronglyMeasurable.integral_kernel.measurable
  have hgB (x : E) : ‖Kg x‖ ≤ 1 :=
    norm_integral_subprobability_le (κ t x) (hκ t x) zero_le_one hG
  have hErr (v : E → ℝ) (hv : Measurable v) (hB : ∀ x, ‖v x‖ ≤ 1) :
      ‖(∫ x, f x*v x ∂ν) - ∫ x, q x*v x ∂ν‖ ≤ ε/4 := by
    rw [← integral_sub (hfi.mul_bdd hv.aestronglyMeasurable (ae_of_all _ hB))
      (hqi.mul_bdd hv.aestronglyMeasurable (ae_of_all _ hB))]
    refine (norm_integral_le_of_norm_le (hfi.sub hqi).norm ?_).trans hfq
    filter_upwards [] with x
    change ‖f x * v x - q x * v x‖ ≤ ‖f x-q x‖
    rw [← sub_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _)).trans_eq (mul_one _)
  have hQ := reversibleKernel_test_diff_le_overlap ν κ hκ hrev t q hqm hqi hq g hg hG
  have he : (∫ x, f x*Kg x ∂ν) - (∫ x, f x*g x ∂ν) =
      ((∫ x, f x*Kg x ∂ν) - ∫ x, q x*Kg x ∂ν) +
      ((∫ x, q x*Kg x ∂ν) - ∫ x, q x*g x ∂ν) -
      ((∫ x, f x*g x ∂ν) - ∫ x, q x*g x ∂ν) := by ring
  rw [show (∫ x, f x * (∫ y, g y ∂κ t x) ∂ν) = ∫ x, f x*Kg x ∂ν from rfl,he]
  refine (norm_sub_le _ _).trans_lt ?_
  have hA := norm_add_le ((∫ x, f x*Kg x ∂ν) - ∫ x, q x*Kg x ∂ν)
    ((∫ x, q x*Kg x ∂ν) - ∫ x, q x*g x ∂ν)
  change ‖(∫ x, q x*Kg x ∂ν) - ∫ x, q x*g x ∂ν‖ ≤ _ at hQ
  linarith only [hA, hErr Kg hKg hgB, hErr g hg hG, hQ, ht]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
