module

public import InterlacingDiffusions.Stochastic.ApproximateYWComparison
public import InterlacingDiffusions.Analysis.YWModulusConstruction
import Mathlib.Tactic

/-! Finite-horizon uniform-in-time L¹ Cauchy comparison for actual reflected
solutions with uniformly approximating noise coefficients. This conclusion
concerns expectations at each time, not expectation of a path supremum. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {σ σ₁ σ₂ b : ℝ → ℝ} {D₀ : Set ℝ} {lower upper : Ω → C(ℝ≥0, ℝ)}

local notation "Sol₁" => BoundedReflectedSolution P B hB ℱ hBa hind σ₁ b lower upper
local notation "Sol₂" => BoundedReflectedSolution P B hB ℱ hBa hind σ₂ b lower upper

/-- One absolute-value approximation error suffices: the initial smooth test
is bounded above by the initial absolute gap. -/
theorem approximate_reflected_l1_volterra (S : Sol₁) (R : Sol₂)
    (F : YWTestFamilyOn σ D₀)
    (hσ₁ : Continuous σ₁) (hσ₂ : Continuous σ₂)
    (hSD : ∀ᵐ ω ∂P, ∀ t, S.path t ω ∈ D₀)
    (hRD : ∀ᵐ ω ∂P, ∀ t, R.path t ω ∈ D₀)
    (ε η : ℝ≥0)
    (hε : ∀ x ∈ D₀, ‖σ₁ x - σ x‖ ≤ (ε : ℝ))
    (hη : ∀ x ∈ D₀, ‖σ₂ x - σ x‖ ≤ (η : ℝ))
    (L : ℝ≥0) (hb : LipschitzWith L b) (n : ℕ) (T : ℝ≥0) :
    (∫ ω, |S.path T ω - R.path T ω| ∂P) ≤
      (∫ ω, |S.path 0 ω - R.path 0 ω| ∂P) + (F.error n : ℝ) +
      (L : ℝ) * (∫ r in Ioc (0 : ℝ) (T : ℝ),
        ∫ ω, |S.path r.toNNReal ω - R.path r.toNNReal ω| ∂P) +
      (approximateYWCorrection F n ε η : ℝ) * (T : ℝ) := by
  have hc := approximate_reflected_smooth_comparison S R F hσ₁ hσ₂ hSD hRD ε η hε hη L hb n T
  have hleft := integral_mono (S.approximate_gap_integrable R T)
    ((S.approximate_test_integrable R F n T).add (integrable_const (F.error n : ℝ)))
    (fun ω => by
      simp only [Pi.add_apply]
      linarith [(F.approximate n (S.path T ω - R.path T ω)).1])
  have hright := integral_mono (S.approximate_test_integrable R F n 0)
    (S.approximate_gap_integrable R 0)
    (fun ω => (F.approximate n (S.path 0 ω - R.path 0 ω)).2)
  simp only [Pi.add_apply] at hleft
  rw [integral_add (S.approximate_test_integrable R F n T) (integrable_const _)] at hleft
  simp only [integral_const, probReal_univ, one_smul] at hleft
  linarith only [hleft, hright, hc]

/-- Actual bounded reflected solution comparison, uniform over a prescribed
finite horizon after freezing the smooth test index. -/
theorem approximate_reflected_l1_bound (S : Sol₁) (R : Sol₂)
    (F : YWTestFamilyOn σ D₀)
    (hσ₁ : Continuous σ₁) (hσ₂ : Continuous σ₂)
    (hSD : ∀ᵐ ω ∂P, ∀ t, S.path t ω ∈ D₀)
    (hRD : ∀ᵐ ω ∂P, ∀ t, R.path t ω ∈ D₀)
    (ε η : ℝ≥0)
    (hε : ∀ x ∈ D₀, ‖σ₁ x - σ x‖ ≤ (ε : ℝ))
    (hη : ∀ x ∈ D₀, ‖σ₂ x - σ x‖ ≤ (η : ℝ))
    (L : ℝ≥0) (hb : LipschitzWith L b) (n : ℕ) (T t : ℝ≥0) (ht : t ≤ T) :
    (∫ ω, |S.path t ω - R.path t ω| ∂P) ≤
      ((∫ ω, |S.path 0 ω - R.path 0 ω| ∂P) + (F.error n : ℝ) +
        (approximateYWCorrection F n ε η : ℝ) * (T : ℝ)) *
          Real.exp ((L : ℝ) * (t : ℝ)) := by
  let G := fun t ω => |S.path t ω - R.path t ω|
  have hGc : ∀ᵐ ω ∂P, Continuous (fun t => G t ω) := by
    filter_upwards [S.continuous_path, R.continuous_path] with ω hs hr
    exact (hs.sub hr).abs
  have hEc := bounded_process_expectation_continuous G
    (fun t => (S.approximate_gap_integrable R t).aestronglyMeasurable) hGc
    (S.pathBound + R.pathBound) (S.approximate_gap_bounded R)
  let f : ℝ → ℝ := fun t => ∫ ω, G t.toNNReal ω ∂P
  let A : ℝ := f 0 + (F.error n : ℝ) + (approximateYWCorrection F n ε η : ℝ) * T
  have hfc : Continuous f := hEc.comp continuous_real_toNNReal
  have hn (t : ℝ) : 0 ≤ f t := integral_nonneg fun _ => abs_nonneg _
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hbound (r : ℝ) (hr : r ∈ Icc (0 : ℝ) (T : ℝ)) :
      f r ≤ A + (L : ℝ) * ∫ s in (0 : ℝ)..r, f s := by
    have hv := approximate_reflected_l1_volterra S R F hσ₁ hσ₂ hSD hRD ε η hε hη L hb n r.toNNReal
    have htime := mul_le_mul_of_nonneg_left hr.2 (approximateYWCorrection F n ε η).coe_nonneg
    rw [Real.coe_toNNReal r hr.1] at hv
    simp only [Real.toNNReal_zero, intervalIntegral.integral_of_le hr.1, A, f, G] at *
    linarith only [hv, htime]
  have hgr := continuous_volterra_le_exp f hfc A L T hA L.coe_nonneg
    (fun r _ => hn r) hbound (t : ℝ) ⟨t.coe_nonneg, ht⟩
  simpa only [A, f, G, Real.toNNReal_coe, Real.toNNReal_zero] using hgr

/-- First choose a smooth-test index, then a positive coefficient-error
threshold. Neither choice depends on a pair of solutions. -/
theorem approximateYW_two_scale_small (F : YWTestFamilyOn σ D₀)
    (L : ℝ≥0) (T : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ n : ℕ, ∃ τ : ℝ≥0, 0 < τ ∧ ∀ ε η : ℝ≥0, ε ≤ τ → η ≤ τ →
      ((F.error n : ℝ) + (approximateYWCorrection F n ε η : ℝ) * (T : ℝ)) *
        Real.exp ((L : ℝ) * (T : ℝ)) < δ := by
  let E : ℝ := Real.exp ((L : ℝ) * (T : ℝ))
  have hnlim : Tendsto (fun n => ((F.error n : ℝ) + 2 * (F.correction n : ℝ) * T) * E)
      atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul, zero_add] using
      (F.error_tendsto.add ((tendsto_const_nhds.mul F.correction_tendsto).mul_const (T : ℝ))).mul_const E
  obtain ⟨n, hn⟩ := (hnlim.eventually (gt_mem_nhds hδ)).exists
  let r := Analysis.YWModulusData.constructionScale
  have hr := Analysis.YWModulusData.constructionScale_tendsto
  have hlim : Tendsto (fun k => ((F.error n : ℝ) +
      (2 * (F.correction n : ℝ) + (F.curvature_bound n : ℝ) * ((r k : ℝ) + r k)^2) * T) * E)
      atTop (𝓝 (((F.error n : ℝ) + 2 * (F.correction n : ℝ) * T) * E)) := by
    simpa only [zero_add, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, add_zero] using
      (tendsto_const_nhds.add ((tendsto_const_nhds.add
        (tendsto_const_nhds.mul ((hr.add hr).pow 2))).mul_const (T : ℝ))).mul_const E
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hn)).exists
  refine ⟨n, r k, ?_, fun ε η hε hη => ?_⟩
  · exact_mod_cast Analysis.YWModulusData.constructionScale_pos k
  · have hc : approximateYWCorrection F n ε η ≤ approximateYWCorrection F n (r k) (r k) := by
      dsimp only [approximateYWCorrection]
      gcongr
    have hc' : (approximateYWCorrection F n ε η : ℝ) ≤ approximateYWCorrection F n (r k) (r k) := hc
    have hE : 0 ≤ E := (Real.exp_pos _).le
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (add_le_add (le_refl (F.error n : ℝ)) (mul_le_mul_of_nonneg_right hc' T.coe_nonneg)) hE)
    simpa only [approximateYWCorrection, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow,
      NNReal.coe_ofNat] using hk

/-- Uniform-in-time finite-horizon L¹ Cauchy for actual solutions to a sequence
of noises converging uniformly on the state domain. Every stochastic estimate
is derived above. The paths may have different deterministic bounds. -/
theorem approximate_reflected_uniform_l1_cauchy
    (σa : ℕ → ℝ → ℝ)
    (S : ∀ i, BoundedReflectedSolution P B hB ℱ hBa hind (σa i) b lower upper)
    (F : YWTestFamilyOn σ D₀) (hσa : ∀ i, Continuous (σa i))
    (hSD : ∀ i, ∀ᵐ ω ∂P, ∀ t, (S i).path t ω ∈ D₀)
    (ε : ℕ → ℝ≥0) (hε : Tendsto (fun i => (ε i : ℝ)) atTop (𝓝 0))
    (happrox : ∀ i, ∀ x ∈ D₀, ‖σa i x - σ x‖ ≤ (ε i : ℝ))
    (L : ℝ≥0) (hb : LipschitzWith L b)
    (h0 : ∀ i j, (S i).path 0 =ᵐ[P] (S j).path 0)
    (T : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, ∀ t : ℝ≥0, t ≤ T →
      (∫ ω, |(S i).path t ω - (S j).path t ω| ∂P) < δ := by
  obtain ⟨n, τ, hτ, hsmall⟩ := approximateYW_two_scale_small F L T δ hδ
  have hτ' : (0 : ℝ) < τ := by exact_mod_cast hτ
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hε.eventually (gt_mem_nhds hτ'))
  refine ⟨N, fun i hi j hj t ht => ?_⟩
  have hzero : (∫ ω, |(S i).path 0 ω - (S j).path 0 ω| ∂P) = 0 := by
    calc
      _ = ∫ _ω : Ω, (0 : ℝ) ∂P := integral_congr_ae ((h0 i j).mono fun ω h => by simp [h])
      _ = 0 := integral_zero Ω ℝ
  have hbound := approximate_reflected_l1_bound (S i) (S j) F (hσa i) (hσa j)
    (hSD i) (hSD j) (ε i) (ε j) (happrox i) (happrox j) L hb n T t ht
  rw [hzero, zero_add] at hbound
  have hA : 0 ≤ (F.error n : ℝ) + (approximateYWCorrection F n (ε i) (ε j) : ℝ) * T := by positivity
  have hexp : Real.exp ((L : ℝ) * (t : ℝ)) ≤ Real.exp ((L : ℝ) * (T : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht L.coe_nonneg)
  have hei : ε i ≤ τ := by exact_mod_cast (hN i hi).le
  have hej : ε j ≤ τ := by exact_mod_cast (hN j hj).le
  exact hbound.trans_lt ((mul_le_mul_of_nonneg_left hexp hA).trans_lt (hsmall _ _ hei hej))

/-- The original source reciprocal-divergence modulus supplies the test
family used by the approximate-solution Cauchy theorem. -/
theorem approximate_reflected_uniform_l1_cauchy_of_modulus
    (σa : ℕ → ℝ → ℝ)
    (S : ∀ i, BoundedReflectedSolution P B hB ℱ hBa hind (σa i) b lower upper)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (c : ℝ≥0)
    (hnoise : ∀ x ∈ D₀, ∀ y ∈ D₀, x ≠ y → (σ x - σ y)^2 ≤ (c : ℝ) * ρ |x-y|)
    (hσa : ∀ i, Continuous (σa i))
    (hSD : ∀ i, ∀ᵐ ω ∂P, ∀ t, (S i).path t ω ∈ D₀)
    (ε : ℕ → ℝ≥0) (hε : Tendsto (fun i => (ε i : ℝ)) atTop (𝓝 0))
    (happrox : ∀ i, ∀ x ∈ D₀, ‖σa i x - σ x‖ ≤ (ε i : ℝ))
    (L : ℝ≥0) (hb : LipschitzWith L b)
    (h0 : ∀ i j, (S i).path 0 =ᵐ[P] (S j).path 0)
    (T : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, ∀ t : ℝ≥0, t ≤ T →
      (∫ ω, |(S i).path t ω - (S j).path t ω| ∂P) < δ :=
  approximate_reflected_uniform_l1_cauchy σa S (hρ.testFamilyOn σ D₀ c hnoise)
    hσa hSD ε hε happrox L hb h0 T δ hδ

end InterlacingDiffusions.Stochastic
