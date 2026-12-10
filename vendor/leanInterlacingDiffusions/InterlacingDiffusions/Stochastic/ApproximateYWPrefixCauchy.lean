module

public import InterlacingDiffusions.Stochastic.ApproximateYWPrefix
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
  {σ σ₁ σ₂ b : ℝ → ℝ} {D₀ : Set ℝ} {lower upper : Ω → C(ℝ≥0, ℝ)} {T₀ : ℝ≥0}

local notation "Sol₁" => ReflectedPrefixSolution P B hB ℱ hBa hind σ₁ b lower upper (fun _ => T₀)
local notation "Sol₂" => ReflectedPrefixSolution P B hB ℱ hBa hind σ₂ b lower upper (fun _ => T₀)

/-- Stopping only the auxiliary path evaluation at the deterministic cutoff
gives an actual bounded gap for expectation interchange. The semimartingale
used by Ito remains the original auxiliary continuation. -/
theorem ReflectedPrefixSolution.approximate_prefix_gap_bounded (S : Sol₁) (R : Sol₂)
    (CS CR : ℝ≥0)
    (hCS : ∀ᵐ ω ∂P, ∀ t, t ≤ T₀ → ‖S.path t ω‖ ≤ (CS : ℝ))
    (hCR : ∀ᵐ ω ∂P, ∀ t, t ≤ T₀ → ‖R.path t ω‖ ≤ (CR : ℝ)) :
    ∀ᵐ ω ∂P, ∀ t, ‖|S.path (min t T₀) ω - R.path (min t T₀) ω|‖ ≤ ((CS + CR : ℝ≥0) : ℝ) := by
  filter_upwards [hCS, hCR] with ω hs hr t
  rw [Real.norm_eq_abs, abs_abs]
  exact (norm_sub_le _ _).trans (by simpa only [NNReal.coe_add] using add_le_add (hs (min t T₀) (min_le_right _ _)) (hr (min t T₀) (min_le_right _ _)))

theorem ReflectedPrefixSolution.approximate_prefix_gap_integrable (S : Sol₁) (R : Sol₂)
    (CS CR : ℝ≥0)
    (hCS : ∀ᵐ ω ∂P, ∀ t, t ≤ T₀ → ‖S.path t ω‖ ≤ (CS : ℝ))
    (hCR : ∀ᵐ ω ∂P, ∀ t, t ≤ T₀ → ‖R.path t ω‖ ≤ (CR : ℝ)) (t : ℝ≥0) (ht : t ≤ T₀) :
    Integrable (fun ω => |S.path t ω - R.path t ω|) P := by
  apply (integrable_const ((CS + CR : ℝ≥0) : ℝ)).mono'
  · exact (continuous_abs.comp_stronglyMeasurable
      (((S.adapted t).mono (ℱ.le t)).sub ((R.adapted t).mono (ℱ.le t)))).aestronglyMeasurable
  · exact (S.approximate_prefix_gap_bounded R CS CR hCS hCR).mono fun _ h => by simpa only [min_eq_left ht] using h t

theorem ReflectedPrefixSolution.approximate_prefix_test_integrable (S : Sol₁) (R : Sol₂)
    (F : YWTestFamilyOn σ D₀) (CS CR : ℝ≥0)
    (hCS : ∀ᵐ ω ∂P, ∀ t, t ≤ T₀ → ‖S.path t ω‖ ≤ (CS : ℝ))
    (hCR : ∀ᵐ ω ∂P, ∀ t, t ≤ T₀ → ‖R.path t ω‖ ≤ (CR : ℝ)) (n : ℕ) (t : ℝ≥0) (ht : t ≤ T₀) :
    Integrable (fun ω => F.test n (S.path t ω - R.path t ω)) P := by
  apply (integrable_const (((CS + CR : ℝ≥0) : ℝ) + (F.error n : ℝ))).mono'
  · exact ((F.smooth n).continuous.comp_stronglyMeasurable
      (((S.adapted t).mono (ℱ.le t)).sub ((R.adapted t).mono (ℱ.le t)))).aestronglyMeasurable
  · filter_upwards [S.approximate_prefix_gap_bounded R CS CR hCS hCR] with ω hω
    have hgap := hω t
    rw [min_eq_left ht] at hgap
    rw [Real.norm_eq_abs, abs_abs] at hgap
    rw [Real.norm_eq_abs]
    have ha := F.approximate n (S.path t ω - R.path t ω)
    exact abs_le.mpr ⟨by linarith [abs_nonneg (S.path t ω - R.path t ω)],
      by linarith [(F.error n).coe_nonneg]⟩

set_option backward.isDefEq.respectTransparency false in
/-- The local stochastic term has zero expectation at every deterministic
live-prefix time by the actual bounded stopping mean theorem. -/
theorem approximate_reflected_prefix_smooth_comparison (S : Sol₁) (R : Sol₂)
    (F : YWTestFamilyOn σ D₀) (CS CR CN : ℝ≥0)
    (hCS : ∀ᵐ ω ∂P, ∀ t, t ≤ T₀ → ‖S.path t ω‖ ≤ (CS : ℝ))
    (hCR : ∀ᵐ ω ∂P, ∀ t, t ≤ T₀ → ‖R.path t ω‖ ≤ (CR : ℝ))
    (hCN : ∀ᵐ ω ∂P, ∀ t, t ≤ T₀ → ‖S.noise t ω - R.noise t ω‖ ≤ (CN : ℝ))
    (hSD : ∀ᵐ ω ∂P, ∀ t, t ≤ T₀ → S.path t ω ∈ D₀)
    (hRD : ∀ᵐ ω ∂P, ∀ t, t ≤ T₀ → R.path t ω ∈ D₀)
    (ε η : ℝ≥0)
    (hε : ∀ x ∈ D₀, ‖σ₁ x - σ x‖ ≤ (ε : ℝ))
    (hη : ∀ x ∈ D₀, ‖σ₂ x - σ x‖ ≤ (η : ℝ))
    (L : ℝ≥0) (hb : LipschitzOnWith L b D₀) (n : ℕ) (t : ℝ≥0) (ht : t ≤ T₀) :
    (∫ ω, F.test n (S.path t ω - R.path t ω) ∂P) ≤
      (∫ ω, F.test n (S.path 0 ω - R.path 0 ω) ∂P) +
      (L : ℝ) * (∫ r in Ioc (0 : ℝ) (t : ℝ),
        ∫ ω, |S.path r.toNNReal ω - R.path r.toNNReal ω| ∂P) +
      (approximateYWCorrection F n ε η : ℝ) * (t : ℝ) := by
  let G := fun t ω => |S.path (min t T₀) ω - R.path (min t T₀) ω|
  have hGm (t) : AEStronglyMeasurable (G t) P :=
    (S.approximate_prefix_gap_integrable R CS CR hCS hCR (min t T₀) (min_le_right _ _)).aestronglyMeasurable
  have hGc : ∀ᵐ ω ∂P, Continuous (fun t => G t ω) := by
    filter_upwards [S.continuous_path, R.continuous_path] with ω hs hr
    exact ((hs.comp (continuous_id.min continuous_const)).sub
      (hr.comp (continuous_id.min continuous_const))).abs
  have htime := bounded_process_time_expectation G hGm hGc (CS + CR)
    (S.approximate_prefix_gap_bounded R CS CR hCS hCR) t
  have hpathEq : (fun ω => ∫ r in Ioc (0 : ℝ) (t : ℝ), G r.toNNReal ω) =
      (fun ω => ∫ r in Ioc (0 : ℝ) (t : ℝ), |S.path r.toNNReal ω - R.path r.toNNReal ω|) := by
    funext ω
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have hrT : r.toNNReal ≤ T₀ := (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht
    simp only [G, min_eq_left hrT]
  have hexpEq : (∫ r in Ioc (0 : ℝ) (t : ℝ), ∫ ω, G r.toNNReal ω ∂P) =
      ∫ r in Ioc (0 : ℝ) (t : ℝ), ∫ ω, |S.path r.toNNReal ω - R.path r.toNNReal ω| ∂P := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have hrT : r.toNNReal ≤ T₀ := (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht
    simp only [G, min_eq_left hrT]
  rw [hpathEq, hexpEq] at htime
  obtain ⟨I, hIspec, hbound⟩ := approximate_reflected_prefix_smooth_ito_bound S R F
    hSD hRD ε η hε hη L hb n
  let W := fun s ω => deriv (F.test n) (S.path s ω - R.path s ω) * (S.noise s ω - R.noise s ω)
  have hφc : Continuous (deriv (F.test n)) := by
    simpa only [iteratedDeriv_one] using (F.smooth n).continuous_iteratedDeriv 1 (by norm_num)
  have hWa : StronglyAdapted ℱ W := fun s =>
    (hφc.comp_stronglyMeasurable ((S.adapted s).sub (R.adapted s))).mul
      ((S.noise_adapted s).sub (R.noise_adapted s))
  have hWc : ∀ᵐ ω ∂P, Continuous (fun s => W s ω) := by
    filter_upwards [S.continuous_path, R.continuous_path, S.noise_continuous, R.noise_continuous]
      with ω hs hr hsn hrn
    exact (hφc.comp (hs.sub hr)).mul (hsn.sub hrn)
  have hWb : ∀ᵐ ω ∂P, ∀ s ≤ t, ‖W s ω‖ ≤ (CN : ℝ) := by
    filter_upwards [hCN] with ω hcn s hs
    rw [norm_mul, Real.norm_eq_abs]
    exact (mul_le_mul (F.slope_bound n _) (hcn s (hs.trans ht)) (norm_nonneg _)
      (by norm_num : (0 : ℝ) ≤ 1)).trans_eq (one_mul _)
  have hmean := canonicalLocalItoSpec_bounded_stopping_mean hB ℱ hBa hind W hWa hWc
    I hIspec (fun _ => t) (isStoppingTime_const ℱ t) t (fun _ => le_rfl) CN hWb
  have h₀ := S.approximate_prefix_test_integrable R F CS CR hCS hCR n 0 bot_le
  have hT := S.approximate_prefix_test_integrable R F CS CR hCS hCR n t ht
  have hD := htime.1.const_mul (L : ℝ)
  have hconst := integrable_const ((approximateYWCorrection F n ε η : ℝ) * (t : ℝ)) (μ := P)
  have hpoint : ∀ᵐ ω ∂P, F.test n (S.path t ω - R.path t ω) ≤
      ((F.test n (S.path 0 ω - R.path 0 ω) + I t ω) +
        (L : ℝ) * (∫ r in Ioc (0 : ℝ) (t : ℝ), |S.path r.toNNReal ω - R.path r.toNNReal ω|)) +
      (approximateYWCorrection F n ε η : ℝ) * (t : ℝ) := by
    filter_upwards [hbound] with ω hω
    have ht' := hω t ht
    linarith only [ht']
  have hint := integral_mono_ae hT (((h₀.add hmean.1).add hD).add hconst) hpoint
  have ho := integral_add ((h₀.add hmean.1).add hD) hconst
  have hi := integral_add (h₀.add hmean.1) hD
  have hj := integral_add h₀ hmean.1
  simp only [Pi.add_apply] at hint ho hi hj
  rw [ho, hi, hj, hmean.2, add_zero, integral_const_mul, htime.2] at hint
  simpa only [integral_const, probReal_univ, one_smul, G] using hint

/-- One absolute-value approximation error suffices: the initial smooth test
is bounded above by the initial absolute gap. -/
theorem approximate_reflected_prefix_l1_volterra (S : Sol₁) (R : Sol₂)
    (F : YWTestFamilyOn σ D₀)
    (CS CR CN : ℝ≥0)
    (hCS : ∀ᵐ ω ∂P, ∀ t, t ≤ T₀ → ‖S.path t ω‖ ≤ (CS : ℝ))
    (hCR : ∀ᵐ ω ∂P, ∀ t, t ≤ T₀ → ‖R.path t ω‖ ≤ (CR : ℝ))
    (hCN : ∀ᵐ ω ∂P, ∀ t, t ≤ T₀ → ‖S.noise t ω - R.noise t ω‖ ≤ (CN : ℝ))
    (hSD : ∀ᵐ ω ∂P, ∀ t, t ≤ T₀ → S.path t ω ∈ D₀)
    (hRD : ∀ᵐ ω ∂P, ∀ t, t ≤ T₀ → R.path t ω ∈ D₀)
    (ε η : ℝ≥0)
    (hε : ∀ x ∈ D₀, ‖σ₁ x - σ x‖ ≤ (ε : ℝ))
    (hη : ∀ x ∈ D₀, ‖σ₂ x - σ x‖ ≤ (η : ℝ))
    (L : ℝ≥0) (hb : LipschitzOnWith L b D₀) (n : ℕ) (T : ℝ≥0) (hT : T ≤ T₀) :
    (∫ ω, |S.path T ω - R.path T ω| ∂P) ≤
      (∫ ω, |S.path 0 ω - R.path 0 ω| ∂P) + (F.error n : ℝ) +
      (L : ℝ) * (∫ r in Ioc (0 : ℝ) (T : ℝ),
        ∫ ω, |S.path r.toNNReal ω - R.path r.toNNReal ω| ∂P) +
      (approximateYWCorrection F n ε η : ℝ) * (T : ℝ) := by
  have hc := approximate_reflected_prefix_smooth_comparison S R F CS CR CN hCS hCR hCN hSD hRD ε η hε hη L hb n T hT
  have hleft := integral_mono (S.approximate_prefix_gap_integrable R CS CR hCS hCR T hT)
    ((S.approximate_prefix_test_integrable R F CS CR hCS hCR n T hT).add (integrable_const (F.error n : ℝ)))
    (fun ω => by
      simp only [Pi.add_apply]
      linarith [(F.approximate n (S.path T ω - R.path T ω)).1])
  have hright := integral_mono (S.approximate_prefix_test_integrable R F CS CR hCS hCR n 0 bot_le)
    (S.approximate_prefix_gap_integrable R CS CR hCS hCR 0 bot_le)
    (fun ω => (F.approximate n (S.path 0 ω - R.path 0 ω)).2)
  simp only [Pi.add_apply] at hleft
  rw [integral_add (S.approximate_prefix_test_integrable R F CS CR hCS hCR n T hT) (integrable_const _)] at hleft
  simp only [integral_const, probReal_univ, one_smul] at hleft
  linarith only [hleft, hright, hc]

/-- Actual bounded reflected solution comparison, uniform over a prescribed
finite horizon after freezing the smooth test index. -/
theorem approximate_reflected_prefix_l1_bound (S : Sol₁) (R : Sol₂)
    (F : YWTestFamilyOn σ D₀)
    (CS CR CN : ℝ≥0)
    (hCS : ∀ᵐ ω ∂P, ∀ t, t ≤ T₀ → ‖S.path t ω‖ ≤ (CS : ℝ))
    (hCR : ∀ᵐ ω ∂P, ∀ t, t ≤ T₀ → ‖R.path t ω‖ ≤ (CR : ℝ))
    (hCN : ∀ᵐ ω ∂P, ∀ t, t ≤ T₀ → ‖S.noise t ω - R.noise t ω‖ ≤ (CN : ℝ))
    (hSD : ∀ᵐ ω ∂P, ∀ t, t ≤ T₀ → S.path t ω ∈ D₀)
    (hRD : ∀ᵐ ω ∂P, ∀ t, t ≤ T₀ → R.path t ω ∈ D₀)
    (ε η : ℝ≥0)
    (hε : ∀ x ∈ D₀, ‖σ₁ x - σ x‖ ≤ (ε : ℝ))
    (hη : ∀ x ∈ D₀, ‖σ₂ x - σ x‖ ≤ (η : ℝ))
    (L : ℝ≥0) (hb : LipschitzOnWith L b D₀) (n : ℕ) (T t : ℝ≥0) (hT : T ≤ T₀) (ht : t ≤ T) :
    (∫ ω, |S.path t ω - R.path t ω| ∂P) ≤
      ((∫ ω, |S.path 0 ω - R.path 0 ω| ∂P) + (F.error n : ℝ) +
        (approximateYWCorrection F n ε η : ℝ) * (T : ℝ)) *
          Real.exp ((L : ℝ) * (t : ℝ)) := by
  let G := fun t ω => |S.path (min t T₀) ω - R.path (min t T₀) ω|
  have hGc : ∀ᵐ ω ∂P, Continuous (fun t => G t ω) := by
    filter_upwards [S.continuous_path, R.continuous_path] with ω hs hr
    exact ((hs.comp (continuous_id.min continuous_const)).sub
      (hr.comp (continuous_id.min continuous_const))).abs
  have hEc := bounded_process_expectation_continuous G
    (fun t => (S.approximate_prefix_gap_integrable R CS CR hCS hCR (min t T₀) (min_le_right _ _)).aestronglyMeasurable) hGc
    (CS + CR) (S.approximate_prefix_gap_bounded R CS CR hCS hCR)
  let f : ℝ → ℝ := fun t => ∫ ω, G t.toNNReal ω ∂P
  let A : ℝ := f 0 + (F.error n : ℝ) + (approximateYWCorrection F n ε η : ℝ) * T
  have hfc : Continuous f := hEc.comp continuous_real_toNNReal
  have hn (t : ℝ) : 0 ≤ f t := integral_nonneg fun _ => abs_nonneg _
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hbound (r : ℝ) (hr : r ∈ Icc (0 : ℝ) (T : ℝ)) :
      f r ≤ A + (L : ℝ) * ∫ s in (0 : ℝ)..r, f s := by
    have hv := approximate_reflected_prefix_l1_volterra S R F CS CR CN hCS hCR hCN hSD hRD ε η hε hη L hb n r.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hr.2).trans hT)
    have htime := mul_le_mul_of_nonneg_left hr.2 (approximateYWCorrection F n ε η).coe_nonneg
    rw [Real.coe_toNNReal r hr.1] at hv
    have hrT : r.toNNReal ≤ T₀ := (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans hT
    have hEq : (∫ s in Ioc (0 : ℝ) r, f s) =
        ∫ s in Ioc (0 : ℝ) r, ∫ ω, |S.path s.toNNReal ω - R.path s.toNNReal ω| ∂P := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro q hq
      have hqT : q.toNNReal ≤ T₀ :=
        (Real.toNNReal_le_toNNReal hq.2).trans hrT
      simp only [f, G, min_eq_left hqT]
    rw [intervalIntegral.integral_of_le hr.1, hEq]
    simp only [A, f, G, min_eq_left hrT, Real.toNNReal_zero, min_eq_left (show (0 : ℝ≥0) ≤ T₀ from bot_le)]
    linarith only [hv, htime]
  have hgr := continuous_volterra_le_exp f hfc A L T hA L.coe_nonneg
    (fun r _ => hn r) hbound (t : ℝ) ⟨t.coe_nonneg, ht⟩
  simpa only [A, f, G, Real.toNNReal_coe, Real.toNNReal_zero,
    min_eq_left (ht.trans hT), min_eq_left (show (0 : ℝ≥0) ≤ T₀ from bot_le)] using hgr


/-- Uniform finite-horizon L¹ Cauchy for actual approximate prefix solutions.
All caps are imposed only on the intended prefix; they may vary by index.
The auxiliary continuation need not be bounded or solve the SDER after T. -/
theorem approximate_reflected_prefix_uniform_l1_cauchy
    (T : ℝ≥0) (σa : ℕ → ℝ → ℝ)
    (S : ∀ i, ReflectedPrefixSolution P B hB ℱ hBa hind (σa i) b lower upper (fun _ => T))
    (F : YWTestFamilyOn σ D₀)
    (Cpath Cnoise : ℕ → ℝ≥0)
    (hpath : ∀ i, ∀ᵐ ω ∂P, ∀ t, t ≤ T → ‖(S i).path t ω‖ ≤ (Cpath i : ℝ))
    (hnoise : ∀ i, ∀ᵐ ω ∂P, ∀ t, t ≤ T → ‖(S i).noise t ω‖ ≤ (Cnoise i : ℝ))
    (hSD : ∀ i, ∀ᵐ ω ∂P, ∀ t, t ≤ T → (S i).path t ω ∈ D₀)
    (ε : ℕ → ℝ≥0) (hε : Tendsto (fun i => (ε i : ℝ)) atTop (𝓝 0))
    (happrox : ∀ i, ∀ x ∈ D₀, ‖σa i x - σ x‖ ≤ (ε i : ℝ))
    (L : ℝ≥0) (hb : LipschitzOnWith L b D₀)
    (h0 : ∀ i j, (S i).path 0 =ᵐ[P] (S j).path 0)
    (δ : ℝ) (hδ : 0 < δ) :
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
  have hgapnoise : ∀ᵐ ω ∂P, ∀ s, s ≤ T →
      ‖(S i).noise s ω - (S j).noise s ω‖ ≤ ((Cnoise i + Cnoise j : ℝ≥0) : ℝ) := by
    filter_upwards [hnoise i, hnoise j] with ω hni hnj s hs
    exact (norm_sub_le _ _).trans (by simpa only [NNReal.coe_add] using add_le_add (hni s hs) (hnj s hs))
  have hbound := approximate_reflected_prefix_l1_bound (S i) (S j) F
    (Cpath i) (Cpath j) (Cnoise i + Cnoise j) (hpath i) (hpath j) hgapnoise
    (hSD i) (hSD j) (ε i) (ε j) (happrox i) (happrox j) L hb n T t le_rfl ht
  rw [hzero, zero_add] at hbound
  have hA : 0 ≤ (F.error n : ℝ) + (approximateYWCorrection F n (ε i) (ε j) : ℝ) * T := by positivity
  have hexp : Real.exp ((L : ℝ) * (t : ℝ)) ≤ Real.exp ((L : ℝ) * (T : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht L.coe_nonneg)
  have hei : ε i ≤ τ := by exact_mod_cast (hN i hi).le
  have hej : ε j ≤ τ := by exact_mod_cast (hN j hj).le
  exact hbound.trans_lt ((mul_le_mul_of_nonneg_left hexp hA).trans_lt (hsmall _ _ hei hej))

/-- The source's general reciprocal-divergence modulus produces the test
family for the actual prefix Cauchy conclusion. -/
theorem approximate_reflected_prefix_uniform_l1_cauchy_of_modulus
    (T : ℝ≥0) (σa : ℕ → ℝ → ℝ)
    (S : ∀ i, ReflectedPrefixSolution P B hB ℱ hBa hind (σa i) b lower upper (fun _ => T))
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (c : ℝ≥0)
    (hσ : ∀ x ∈ D₀, ∀ y ∈ D₀, x ≠ y → (σ x - σ y)^2 ≤ (c : ℝ) * ρ |x-y|)
    (Cpath Cnoise : ℕ → ℝ≥0)
    (hpath : ∀ i, ∀ᵐ ω ∂P, ∀ t, t ≤ T → ‖(S i).path t ω‖ ≤ (Cpath i : ℝ))
    (hnoise : ∀ i, ∀ᵐ ω ∂P, ∀ t, t ≤ T → ‖(S i).noise t ω‖ ≤ (Cnoise i : ℝ))
    (hSD : ∀ i, ∀ᵐ ω ∂P, ∀ t, t ≤ T → (S i).path t ω ∈ D₀)
    (ε : ℕ → ℝ≥0) (hε : Tendsto (fun i => (ε i : ℝ)) atTop (𝓝 0))
    (happrox : ∀ i, ∀ x ∈ D₀, ‖σa i x - σ x‖ ≤ (ε i : ℝ))
    (L : ℝ≥0) (hb : LipschitzOnWith L b D₀)
    (h0 : ∀ i j, (S i).path 0 =ᵐ[P] (S j).path 0)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, ∀ t : ℝ≥0, t ≤ T →
      (∫ ω, |(S i).path t ω - (S j).path t ω| ∂P) < δ :=
  approximate_reflected_prefix_uniform_l1_cauchy T σa S (hρ.testFamilyOn σ D₀ c hσ)
    Cpath Cnoise hpath hnoise hSD ε hε happrox L hb h0 δ hδ

end InterlacingDiffusions.Stochastic
