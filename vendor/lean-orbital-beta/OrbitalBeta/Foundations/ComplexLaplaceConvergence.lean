module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.Topology.Order.Compact
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-! Complex Laplace transforms under weak convergence and a uniform exponential
moment bound. The exponential moment hypotheses remain explicit. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace OrbitalBeta.Foundations

/-- The complex Laplace transform of a real measure at a complex argument. -/
def complexLaplace (μ : Measure ℝ) (z : ℂ) : ℂ :=
  ∫ x : ℝ, Complex.exp (z * (x:ℂ)) ∂μ

/-- Portmanteau transfers a uniform absolute exponential moment bound to the
weak limit. Integrability of the limiting exponential is a conclusion. -/
theorem integrable_exp_abs_of_weak_tendsto
    {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hμ : Tendsto μs atTop (𝓝 μ)) (R C : ℝ)
    (hi : ∀ n, Integrable (fun x : ℝ => Real.exp (R * |x|)) (μs n : Measure ℝ))
    (hb : ∀ n, (∫ x : ℝ, Real.exp (R * |x|) ∂(μs n : Measure ℝ)) ≤ C) :
    Integrable (fun x : ℝ => Real.exp (R * |x|)) (μ : Measure ℝ) ∧
      (∫ x : ℝ, Real.exp (R * |x|) ∂(μ : Measure ℝ)) ≤ C := by
  have hc : Continuous (fun x : ℝ => Real.exp (R * |x|)) := by fun_prop
  have hn : ∀ x : ℝ, 0 ≤ Real.exp (R * |x|) := fun x => (Real.exp_pos _).le
  have hport :=
    lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
      hc hn (fun G hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ hG)
  have hupper : atTop.liminf
      (fun n => ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (R * |x|)) ∂(μs n : Measure ℝ)) ≤
        ENNReal.ofReal C := by
    apply liminf_le_of_frequently_le'
    exact Filter.Eventually.frequently (Filter.Eventually.of_forall fun n => by
      rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ hn)]
      exact ENNReal.ofReal_le_ofReal (hb n))
  have hfinite : (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (R * |x|)) ∂(μ : Measure ℝ)) ≠ ∞ :=
    ne_of_lt ((hport.trans hupper).trans_lt ENNReal.ofReal_lt_top)
  have hlim : Integrable (fun x : ℝ => Real.exp (R * |x|)) (μ : Measure ℝ) :=
    (lintegral_ofReal_ne_top_iff_integrable hc.aestronglyMeasurable (ae_of_all _ hn)).mp hfinite
  refine ⟨hlim, ?_⟩
  have hC : 0 ≤ C := (integral_nonneg hn).trans (hb 0)
  have he := hport.trans hupper
  rw [← ofReal_integral_eq_lintegral_ofReal hlim (ae_of_all _ hn)] at he
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp he

lemma norm_complex_exp_mul_real (z : ℂ) (x : ℝ) :
    ‖Complex.exp (z * (x:ℂ))‖ = Real.exp (z.re * x) := by
  simp only [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]

lemma norm_complex_exp_mul_real_le (z : ℂ) (x R : ℝ) (hz : |z.re| ≤ R) :
    ‖Complex.exp (z * (x:ℂ))‖ ≤ Real.exp (R * |x|) := by
  rw [norm_complex_exp_mul_real]
  apply Real.exp_le_exp.mpr
  exact (le_abs_self (z.re * x)).trans
    ((abs_mul z.re x).symm ▸ mul_le_mul_of_nonneg_right hz (abs_nonneg x))

theorem integrable_complexLaplace_integrand {μ : Measure ℝ} {R : ℝ}
    (hi : Integrable (fun x : ℝ => Real.exp (R * |x|)) μ)
    (z : ℂ) (hz : |z.re| ≤ R) :
    Integrable (fun x : ℝ => Complex.exp (z * (x:ℂ))) μ := by
  apply hi.mono' (by fun_prop)
  exact ae_of_all _ fun x => norm_complex_exp_mul_real_le z x R hz

/-- A direct norm bound with no bounded-support premise. -/
theorem norm_complexLaplace_le_exp_abs {μ : Measure ℝ} {R : ℝ}
    (hi : Integrable (fun x : ℝ => Real.exp (R * |x|)) μ)
    (z : ℂ) (hz : |z.re| ≤ R) :
    ‖complexLaplace μ z‖ ≤ ∫ x : ℝ, Real.exp (R * |x|) ∂μ := by
  exact norm_integral_le_of_norm_le hi
    (ae_of_all _ fun x => norm_complex_exp_mul_real_le z x R hz)

/-- Continuous projection to the symmetric interval used to truncate Laplace tests. -/
def laplaceClip (A x : ℝ) : ℝ := max (-A) (min A x)

lemma continuous_laplaceClip (A : ℝ) : Continuous (laplaceClip A) := by
  unfold laplaceClip
  fun_prop

lemma abs_laplaceClip_le {A : ℝ} (hA : 0 ≤ A) (x : ℝ) : |laplaceClip A x| ≤ A := by
  apply abs_le.mpr
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma laplaceClip_eq_self {A x : ℝ} (hx : |x| ≤ A) : laplaceClip A x = x := by
  rw [laplaceClip, min_eq_right (abs_le.mp hx).2, max_eq_right (abs_le.mp hx).1]

lemma abs_laplaceClip_le_abs {A : ℝ} (hA : 0 ≤ A) (x : ℝ) :
    |laplaceClip A x| ≤ |x| := by
  by_cases hx : |x| ≤ A
  · rw [laplaceClip_eq_self hx]
  · exact (abs_laplaceClip_le hA x).trans (le_of_not_ge hx)

/-- Every clipped Laplace integrand is a legitimate bounded continuous weak test. -/
def clippedLaplaceTest (z : ℂ) (A : ℝ) (hA : 0 ≤ A) : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => Complex.exp (z * (laplaceClip A x:ℂ)))
    (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_laplaceClip A)))) (Real.exp (|z.re| * A))
    (fun x => (norm_complex_exp_mul_real_le z (laplaceClip A x) |z.re| le_rfl).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_laplaceClip_le hA x)
        (abs_nonneg _))))

lemma clippedLaplaceTest_apply (z : ℂ) (A : ℝ) (hA : 0 ≤ A) (x : ℝ) :
    clippedLaplaceTest z A hA x = Complex.exp (z * (laplaceClip A x:ℂ)) := rfl

lemma norm_complexLaplace_clip_difference_le {R r A : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) (hA : 0 ≤ A) (z : ℂ) (hz : |z.re| ≤ r) (x : ℝ) :
    ‖Complex.exp (z * (x:ℂ)) - clippedLaplaceTest z A hA x‖ ≤
      (2 * Real.exp (-(R-r)*A)) * Real.exp (R*|x|) := by
  by_cases hx : |x| ≤ A
  · simp only [clippedLaplaceTest_apply, laplaceClip_eq_self hx, sub_self, norm_zero]
    positivity
  · have htail : Real.exp (r*|x|) ≤ Real.exp (-(R-r)*A) * Real.exp (R*|x|) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonneg_left (le_of_not_ge hx) (sub_nonneg.mpr hrR.le)
      nlinarith
    have hclip : ‖clippedLaplaceTest z A hA x‖ ≤ Real.exp (r*|x|) := by
      exact (norm_complex_exp_mul_real_le z (laplaceClip A x) r hz).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_laplaceClip_le_abs hA x) hr))
    calc
      _ ≤ ‖Complex.exp (z * (x:ℂ))‖ + ‖clippedLaplaceTest z A hA x‖ := norm_sub_le _ _
      _ ≤ Real.exp (r*|x|) + Real.exp (r*|x|) :=
        add_le_add (norm_complex_exp_mul_real_le z x r hz) hclip
      _ ≤ _ := by nlinarith

/-- A uniform exponential tail estimate on every closed narrower vertical strip. -/
theorem norm_complexLaplace_sub_clipped_le {μ : Measure ℝ} [IsFiniteMeasure μ]
    {R r A : ℝ} (hi : Integrable (fun x : ℝ => Real.exp (R*|x|)) μ)
    (hr : 0 ≤ r) (hrR : r < R) (hA : 0 ≤ A) (z : ℂ) (hz : |z.re| ≤ r) :
    ‖complexLaplace μ z - ∫ x, clippedLaplaceTest z A hA x ∂μ‖ ≤
      (2 * Real.exp (-(R-r)*A)) * ∫ x : ℝ, Real.exp (R*|x|) ∂μ := by
  rw [complexLaplace, ← integral_sub
    (integrable_complexLaplace_integrand hi z (hz.trans hrR.le))
    ((clippedLaplaceTest z A hA).integrable (μ := μ))]
  have h := norm_integral_le_of_norm_le (hi.const_mul (2 * Real.exp (-(R-r)*A)))
    (ae_of_all _ fun x => norm_complexLaplace_clip_difference_le hr hrR hA z hz x)
  simpa only [integral_const_mul] using h

/-- Weak convergence plus a uniform absolute exponential bound gives pointwise
complex Laplace convergence at every point of the open vertical strip. -/
theorem tendsto_complexLaplace_of_weak_tendsto
    {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hμ : Tendsto μs atTop (𝓝 μ)) {R C : ℝ}
    (hi : ∀ n, Integrable (fun x : ℝ => Real.exp (R*|x|)) (μs n : Measure ℝ))
    (hb : ∀ n, (∫ x : ℝ, Real.exp (R*|x|) ∂(μs n : Measure ℝ)) ≤ C)
    (z : ℂ) (hz : |z.re| < R) :
    Tendsto (fun n => complexLaplace (μs n : Measure ℝ) z) atTop
      (𝓝 (complexLaplace (μ : Measure ℝ) z)) := by
  obtain ⟨hlimi, hlimb⟩ := integrable_exp_abs_of_weak_tendsto hμ R C hi hb
  have hC : 0 ≤ C := (integral_nonneg fun x => (Real.exp_pos _).le).trans (hb 0)
  have hedec : Tendsto (fun A : ℝ => (2 * Real.exp (-(R-|z.re|)*A)) * C)
      atTop (𝓝 0) := by
    have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_const_mul_atTop_of_pos (sub_pos.mpr hz)).mpr tendsto_id)
    simpa only [Function.comp_apply, id_eq, neg_mul, mul_zero, zero_mul] using
      (tendsto_const_nhds.mul he).mul_const C
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨A, hA, hAb⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (hedec.eventually (gt_mem_nhds (by linarith : (0:ℝ) < ε/3)))).exists
  have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hμ
    (clippedLaplaceTest z A hA)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht (ε/3) (by linarith)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := (norm_complexLaplace_sub_clipped_le (hi n) (abs_nonneg z.re) hz hA z le_rfl).trans
    (mul_le_mul_of_nonneg_left (hb n) (by positivity))
  have h3 := (norm_complexLaplace_sub_clipped_le hlimi (abs_nonneg z.re) hz hA z le_rfl).trans
    (mul_le_mul_of_nonneg_left hlimb (by positivity))
  have h2 := hN n hn
  rw [dist_eq_norm] at h2 ⊢
  have htriangle := dist_triangle4
    (complexLaplace (μs n : Measure ℝ) z)
    (∫ x, clippedLaplaceTest z A hA x ∂(μs n : Measure ℝ))
    (∫ x, clippedLaplaceTest z A hA x ∂(μ : Measure ℝ))
    (complexLaplace (μ : Measure ℝ) z)
  simp only [dist_eq_norm] at htriangle
  rw [norm_sub_rev (∫ x, clippedLaplaceTest z A hA x ∂(μ : Measure ℝ))] at htriangle
  linarith

lemma convex_complex_closed_strip (r : ℝ) : Convex ℝ {z : ℂ | |z.re| ≤ r} := by
  intro z hz w hw a b ha hb hab
  change |(a • z + b • w).re| ≤ r
  simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
  calc
    |a*z.re+b*w.re| ≤ |a*z.re|+|b*w.re| := abs_add_le _ _
    _ = a*|z.re|+b*|w.re| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a*r+b*r := add_le_add (mul_le_mul_of_nonneg_left hz ha) (mul_le_mul_of_nonneg_left hw hb)
    _ = r := by rw [← add_mul, hab, one_mul]

lemma norm_complex_exp_sub_exp_le_strip {r : ℝ} (z w : ℂ)
    (hz : |z.re| ≤ r) (hw : |w.re| ≤ r) (x : ℝ) :
    ‖Complex.exp (z*(x:ℂ))-Complex.exp (w*(x:ℂ))‖ ≤
      (|x| *Real.exp (r*|x|))*‖z-w‖ := by
  have hd (v : ℂ) : HasDerivAt (fun u : ℂ => Complex.exp (u*(x:ℂ)))
      (Complex.exp (v*(x:ℂ))*(x:ℂ)) v := by
    simpa only [one_mul, id_eq] using ((hasDerivAt_id v).mul_const (x:ℂ)).cexp
  apply Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun v _ => (hd v).hasDerivWithinAt) ?_ (convex_complex_closed_strip r) hw hz
  intro v hv
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right (norm_complex_exp_mul_real_le v x r hv) (abs_nonneg x)).trans_eq
    (mul_comm _ _)

lemma abs_mul_exp_le_exp_div {R r : ℝ} (hrR : r < R) (x : ℝ) :
    |x| *Real.exp (r*|x|) ≤ (R-r)⁻¹ * Real.exp (R*|x|) := by
  have hm : 0 < R-r := sub_pos.mpr hrR
  have he : (R-r)*|x| ≤ Real.exp ((R-r)*|x|) := by
    linarith [Real.add_one_le_exp ((R-r)*|x|)]
  calc
    _ = (R-r)⁻¹ * (((R-r)*|x|)*Real.exp (r*|x|)) := by field_simp
    _ ≤ (R-r)⁻¹ * (Real.exp ((R-r)*|x|)*Real.exp (r*|x|)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le) (inv_nonneg.mpr hm.le)
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

/-- Exponential moment control supplies a common Lipschitz constant on each
closed narrower strip; compactness is only needed later for uniform convergence. -/
theorem norm_complexLaplace_sub_le {μ : Measure ℝ} {R r C : ℝ}
    (hi : Integrable (fun x : ℝ => Real.exp (R*|x|)) μ)
    (hb : (∫ x : ℝ, Real.exp (R*|x|) ∂μ) ≤ C) (hrR : r < R)
    (z w : ℂ) (hz : |z.re| ≤ r) (hw : |w.re| ≤ r) :
    ‖complexLaplace μ z-complexLaplace μ w‖ ≤ ((R-r)⁻¹*C)*‖z-w‖ := by
  rw [complexLaplace, complexLaplace, ← integral_sub
    (integrable_complexLaplace_integrand hi z (hz.trans hrR.le))
    (integrable_complexLaplace_integrand hi w (hw.trans hrR.le))]
  have hbound (x : ℝ) :
      ‖Complex.exp (z*(x:ℂ))-Complex.exp (w*(x:ℂ))‖ ≤
        ((R-r)⁻¹*‖z-w‖)*Real.exp (R*|x|) := by
    calc
      _ ≤ (|x| *Real.exp (r*|x|))*‖z-w‖ := norm_complex_exp_sub_exp_le_strip z w hz hw x
      _ ≤ ((R-r)⁻¹*Real.exp (R*|x|))*‖z-w‖ :=
        mul_le_mul_of_nonneg_right (abs_mul_exp_le_exp_div hrR x) (norm_nonneg _)
      _ = _ := by ring
  have hi' := norm_integral_le_of_norm_le (hi.const_mul ((R-r)⁻¹*‖z-w‖)) (ae_of_all _ hbound)
  rw [integral_const_mul] at hi'
  have hb' := mul_le_mul_of_nonneg_left hb
    (mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hrR.le)) (norm_nonneg (z-w)))
  exact hi'.trans (hb'.trans_eq (by ring))

/-- Uniform complex Laplace convergence on a compact subset of any closed
narrower strip. The limit's exponential bound is derived by Portmanteau. -/
theorem tendstoUniformlyOn_complexLaplace_of_weak_tendsto
    {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hμ : Tendsto μs atTop (𝓝 μ)) {R r C : ℝ}
    (hi : ∀ n, Integrable (fun x : ℝ => Real.exp (R*|x|)) (μs n : Measure ℝ))
    (hb : ∀ n, (∫ x : ℝ, Real.exp (R*|x|) ∂(μs n : Measure ℝ)) ≤ C)
    (hrR : r < R) (K : Set ℂ) (hK : IsCompact K) (hKr : ∀ z ∈ K, |z.re| ≤ r) :
    TendstoUniformlyOn (fun n z => complexLaplace (μs n : Measure ℝ) z)
      (complexLaplace (μ : Measure ℝ)) atTop K := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hC : 0 ≤ C := (integral_nonneg fun x => (Real.exp_pos _).le).trans (hb 0)
  let D : ℝ≥0 := ⟨(R-r)⁻¹*C, mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hrR.le)) hC⟩
  let F : ℕ → K → ℂ := fun n z => complexLaplace (μs n : Measure ℝ) z
  let f : K → ℂ := fun z => complexLaplace (μ : Measure ℝ) z
  have hlip (n : ℕ) : LipschitzWith D (F n) := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    simp only [dist_eq_norm, Subtype.dist_eq, F, D]
    exact norm_complexLaplace_sub_le (hi n) (hb n) hrR z w (hKr z z.property) (hKr w w.property)
  have hpi : Tendsto F atTop (𝓝 f) := tendsto_pi_nhds.mpr fun z =>
    tendsto_complexLaplace_of_weak_tendsto hμ hi hb z ((hKr z z.property).trans_lt hrR)
  have hequi := (LipschitzWith.uniformEquicontinuous F D hlip).equicontinuous
  have hu := (hequi.tendsto_uniformFun_iff_pi atTop f).mpr hpi
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  exact UniformFun.tendsto_iff_tendstoUniformly.mp hu

/-- A uniform absolute exponential moment bound and weak convergence imply
locally uniform complex Laplace convergence throughout the open vertical strip.
The exponential integrability of the weak limit is proved, not assumed. -/
theorem tendstoLocallyUniformlyOn_complexLaplace_of_weak_tendsto
    {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hμ : Tendsto μs atTop (𝓝 μ)) {R C : ℝ}
    (hi : ∀ n, Integrable (fun x : ℝ => Real.exp (R*|x|)) (μs n : Measure ℝ))
    (hb : ∀ n, (∫ x : ℝ, Real.exp (R*|x|) ∂(μs n : Measure ℝ)) ≤ C) :
    TendstoLocallyUniformlyOn (fun n z => complexLaplace (μs n : Measure ℝ) z)
      (complexLaplace (μ : Measure ℝ)) atTop {z : ℂ | |z.re| < R} := by
  have hopen : IsOpen {z : ℂ | |z.re| < R} := isOpen_lt (by fun_prop) continuous_const
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hopen).mpr
  intro K hsub hK
  by_cases hne : K.Nonempty
  · obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn hne
      ((Complex.continuous_re.abs).continuousOn)
    exact tendstoUniformlyOn_complexLaplace_of_weak_tendsto hμ hi hb (hsub hz) K hK
      (fun w hw => hmax hw)
  · have hKempty : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    simp only [hKempty, tendstoUniformlyOn_empty]

/-- A finite Lebesgue-expectation bound alone is enough: the integrability of
every input and of the limiting law is derived rather than separately assumed. -/
theorem tendstoLocallyUniformlyOn_complexLaplace_of_lintegral_bound
    {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hμ : Tendsto μs atTop (𝓝 μ)) {R C : ℝ}
    (hb : ∀ n, (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (R*|x|))
      ∂(μs n : Measure ℝ)) ≤ ENNReal.ofReal C) :
    TendstoLocallyUniformlyOn (fun n z => complexLaplace (μs n : Measure ℝ) z)
      (complexLaplace (μ : Measure ℝ)) atTop {z : ℂ | |z.re| < R} := by
  have hi (n : ℕ) : Integrable (fun x : ℝ => Real.exp (R*|x|)) (μs n : Measure ℝ) :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (ae_of_all _ fun x => (Real.exp_pos _).le)).mp
      (ne_of_lt ((hb n).trans_lt ENNReal.ofReal_lt_top))
  have hreal (n : ℕ) : (∫ x : ℝ, Real.exp (R*|x|) ∂(μs n : Measure ℝ)) ≤ max C 0 := by
    have h := (hb n).trans (ENNReal.ofReal_le_ofReal (le_max_left C 0))
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n)
      (ae_of_all _ fun x => (Real.exp_pos _).le)] at h
    exact (ENNReal.ofReal_le_ofReal_iff (le_max_right C 0)).mp h
  exact tendstoLocallyUniformlyOn_complexLaplace_of_weak_tendsto hμ hi hreal

end OrbitalBeta.Foundations
