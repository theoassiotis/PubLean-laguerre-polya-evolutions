module

public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Probability.Independence.Integration

/-! Square-summable series of independent centered, unit-variance real variables. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace NNReal Topology

namespace LaguerrePolyaEvolutions

/-- Square-summable real coefficients give a convergent series along an orthonormal family. -/
theorem orthonormal_weighted_summable {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {v : ℕ → H}
    (hv : Orthonormal ℝ v) {w : ℕ → ℝ} (hw : Summable (fun i => (w i) ^ 2)) :
    Summable (fun i => w i • v i) := by
  simpa only [LinearIsometry.toSpanSingleton_apply, Real.norm_eq_abs, sq_abs] using
    (hv.orthogonalFamily.summable_iff_norm_sq_summable w).2
      (by simpa only [Real.norm_eq_abs, sq_abs] using hw)

/-- The squared norm of an orthonormal weighted series is its coefficient energy. -/
theorem orthonormal_weighted_tsum_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {v : ℕ → H}
    (hv : Orthonormal ℝ v) {w : ℕ → ℝ} (hw : Summable (fun i => (w i) ^ 2)) :
    ‖∑' i, w i • v i‖ ^ 2 = ∑' i, (w i) ^ 2 := by
  have hs := orthonormal_weighted_summable hv hw
  have hfinite (n : ℕ) :
      ‖∑ i ∈ Finset.range n, w i • v i‖ ^ 2 = ∑ i ∈ Finset.range n, (w i) ^ 2 := by
    simpa only [LinearIsometry.toSpanSingleton_apply, Real.norm_eq_abs, sq_abs] using
      hv.orthogonalFamily.norm_sum w (Finset.range n)
  exact tendsto_nhds_unique
    (hs.hasSum.tendsto_sum_nat.norm.pow 2)
    ((hw.hasSum.tendsto_sum_nat).congr (fun n => (hfinite n).symm))

section RandomVariables

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The inner product of two `L²` random variables is their mixed second moment. -/
theorem toLp_inner_eq_integral_mul {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    inner ℝ (hX.toLp X) (hY.toLp Y) = ∫ ω, X ω * Y ω ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hX.coeFn_toLp, hY.coeFn_toLp] with ω hωX hωY
  rw [hωX, hωY]
  change Y ω * X ω = X ω * Y ω
  exact mul_comm _ _

/-- Independent centered variables of unit second moment form an orthonormal `L²` family. -/
theorem centered_toLp_orthonormal (X : ℕ → Ω → ℝ)
    (hX : ∀ i, MemLp (X i) 2 μ)
    (hcenter : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hvariance : ∀ i, ∫ ω, (X i ω) ^ 2 ∂μ = 1)
    (hindep : Pairwise (fun i j => IndepFun (X i) (X j) μ)) :
    Orthonormal ℝ (fun i => (hX i).toLp (X i)) := by
  constructor
  · intro i
    have hi : ‖(hX i).toLp (X i)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, toLp_inner_eq_integral_mul]
      simpa only [← sq] using hvariance i
    nlinarith [norm_nonneg ((hX i).toLp (X i))]
  · intro i j hij
    rw [toLp_inner_eq_integral_mul,
      (hindep hij).integral_fun_mul_eq_mul_integral (hX i).aestronglyMeasurable (hX j).aestronglyMeasurable,
      hcenter i, zero_mul]

/-- The expectation of an `L²` variable is its inner product with the constant one. -/
theorem inner_constOne_toLp_eq_integral [IsFiniteMeasure μ] (S : Lp ℝ 2 μ) :
    inner ℝ ((memLp_const (p := 2) (μ := μ) (1 : ℝ)).toLp (fun _ : Ω => 1)) S =
      ∫ ω, S ω ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_const (p := 2) (μ := μ) (1 : ℝ)).coeFn_toLp] with ω hω
  rw [hω]
  change S ω * 1 = S ω
  exact mul_one _

/-- Natural partial sums of a square-summable independent centered unit-variance series converge
in `L²`; its limit is centered and has second moment equal to the coefficient energy. -/
theorem centeredSeries_exists [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ)
    (hX : ∀ i, MemLp (X i) 2 μ)
    (hcenter : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hvariance : ∀ i, ∫ ω, (X i ω) ^ 2 ∂μ = 1)
    (hindep : Pairwise (fun i j => IndepFun (X i) (X j) μ))
    (w : ℕ → ℝ) (hw : Summable (fun i => (w i) ^ 2)) :
    ∃ S : Lp ℝ 2 μ,
      Tendsto (fun n => ∑ i ∈ Finset.range n, w i • (hX i).toLp (X i)) atTop (𝓝 S) ∧
      (∫ ω, S ω ∂μ = 0) ∧
      (∫ ω, (S ω) ^ 2 ∂μ = ∑' i, (w i) ^ 2) := by
  let v : ℕ → Lp ℝ 2 μ := fun i => (hX i).toLp (X i)
  have hv : Orthonormal ℝ v := centered_toLp_orthonormal X hX hcenter hvariance hindep
  have hs := orthonormal_weighted_summable hv hw
  refine ⟨∑' i, w i • v i, hs.hasSum.tendsto_sum_nat, ?_, ?_⟩
  · let one : Lp ℝ 2 μ :=
      (memLp_const (p := 2) (μ := μ) (1 : ℝ)).toLp (fun _ : Ω => 1)
    rw [← inner_constOne_toLp_eq_integral]
    change (innerSL ℝ one) (∑' i, w i • v i) = 0
    rw [(innerSL ℝ one).map_tsum hs]
    have hz (i : ℕ) : (innerSL ℝ one) (w i • v i) = 0 := by
      rw [map_smul]
      change w i • inner ℝ one (v i) = 0
      rw [inner_constOne_toLp_eq_integral, integral_congr_ae (hX i).coeFn_toLp, hcenter i]
      simp
    simp only [hz, tsum_zero]
  · rw [← orthonormal_weighted_tsum_norm_sq hv hw, ← real_inner_self_eq_norm_sq,
      L2.inner_def]
    congr 1
    ext ω
    simp [pow_two]

/-- Second moments and squared norms agree in real `L²`. -/
theorem lp_integral_sq_eq_norm_sq (S : Lp ℝ 2 μ) :
    (∫ ω, (S ω) ^ 2 ∂μ) = ‖S‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  congr 1
  ext ω
  simp [pow_two]

/-- Adding an independent centered square-integrable coordinate preserves convergence and adds
its second moment. This applies, in particular, to the Gaussian coordinate of Lemma 2.2. -/
theorem centeredSeries_exists_with_extra [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ)
    (hX : ∀ i, MemLp (X i) 2 μ)
    (hcenter : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hvariance : ∀ i, ∫ ω, (X i ω) ^ 2 ∂μ = 1)
    (hindep : Pairwise (fun i j => IndepFun (X i) (X j) μ))
    (w : ℕ → ℝ) (hw : Summable (fun i => (w i) ^ 2))
    (G : Ω → ℝ) (hG : MemLp G 2 μ) (hGcenter : ∫ ω, G ω ∂μ = 0)
    (hGindep : ∀ i, IndepFun G (X i) μ) :
    ∃ T : Lp ℝ 2 μ,
      Tendsto (fun n => hG.toLp G + ∑ i ∈ Finset.range n, w i • (hX i).toLp (X i))
        atTop (𝓝 T) ∧
      (∫ ω, T ω ∂μ = 0) ∧
      (∫ ω, (T ω) ^ 2 ∂μ = (∫ ω, (G ω) ^ 2 ∂μ) + ∑' i, (w i) ^ 2) := by
  obtain ⟨S, hSconv, hScenter, hSvariance⟩ :=
    centeredSeries_exists X hX hcenter hvariance hindep w hw
  have hv := centered_toLp_orthonormal X hX hcenter hvariance hindep
  have hs := orthonormal_weighted_summable hv hw
  have hS : S = ∑' i, w i • (hX i).toLp (X i) :=
    tendsto_nhds_unique hSconv hs.hasSum.tendsto_sum_nat
  have hcross : inner ℝ (hG.toLp G) S = 0 := by
    rw [hS]
    change (innerSL ℝ (hG.toLp G)) (∑' i, w i • (hX i).toLp (X i)) = 0
    rw [(innerSL ℝ (hG.toLp G)).map_tsum hs]
    have hz (i : ℕ) : (innerSL ℝ (hG.toLp G)) (w i • (hX i).toLp (X i)) = 0 := by
      rw [map_smul]
      change w i • inner ℝ (hG.toLp G) ((hX i).toLp (X i)) = 0
      rw [toLp_inner_eq_integral_mul,
        (hGindep i).integral_fun_mul_eq_mul_integral
          hG.aestronglyMeasurable (hX i).aestronglyMeasurable,
        hGcenter, zero_mul]
      simp
    simp only [hz, tsum_zero]
  refine ⟨hG.toLp G + S, hSconv.const_add _, ?_, ?_⟩
  · calc
      (∫ ω, (hG.toLp G + S) ω ∂μ) = ∫ ω, (hG.toLp G) ω + S ω ∂μ :=
        integral_congr_ae (Lp.coeFn_add _ _)
      _ = (∫ ω, (hG.toLp G) ω ∂μ) + ∫ ω, S ω ∂μ :=
        integral_add ((Lp.memLp (hG.toLp G)).integrable (by norm_num))
          ((Lp.memLp S).integrable (by norm_num))
      _ = 0 := by rw [integral_congr_ae hG.coeFn_toLp, hGcenter, hScenter, add_zero]
  · rw [lp_integral_sq_eq_norm_sq, norm_add_sq_real, hcross, mul_zero, add_zero,
      ← lp_integral_sq_eq_norm_sq S, hSvariance,
      ← lp_integral_sq_eq_norm_sq (hG.toLp G)]
    congr 1
    exact integral_congr_ae (hG.coeFn_toLp.fun_comp (fun x : ℝ => x ^ 2))

/-- Integration of complex-valued functions is continuous on `L²` over a finite measure. -/
theorem continuous_integral_l2_complex [IsFiniteMeasure μ] :
    Continuous (fun S : Lp ℂ 2 μ => ∫ ω, S ω ∂μ) := by
  let one : Lp ℂ 2 μ := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ Set.univ) 1
  have heq (S : Lp ℂ 2 μ) : inner ℂ one S = ∫ ω, S ω ∂μ := by
    simpa only [Measure.restrict_univ] using
      L2.inner_indicatorConstLp_one MeasurableSet.univ (measure_ne_top μ Set.univ) S
  have hc : Continuous (fun S : Lp ℂ 2 μ => inner ℂ one S) := (innerSL ℂ one).continuous
  simpa only [heq] using hc

/-- A Lipschitz function vanishing at zero can be passed through an `L²` limit inside expectation. -/
theorem tendsto_integral_comp_lipschitz_of_tendsto_l2 [IsFiniteMeasure μ]
    {ι : Type*} {l : Filter ι} {S : ι → Lp ℝ 2 μ} {T : Lp ℝ 2 μ}
    (hS : Tendsto S l (𝓝 T)) {F : ℝ → ℂ} {K : ℝ≥0}
    (hF : LipschitzWith K F) (hFzero : F 0 = 0) :
    Tendsto (fun n => ∫ ω, F (S n ω) ∂μ) l (𝓝 (∫ ω, F (T ω) ∂μ)) := by
  have heq (U : Lp ℝ 2 μ) :
      (∫ ω, (hF.compLp hFzero U) ω ∂μ) = ∫ ω, F (U ω) ∂μ :=
    integral_congr_ae (hF.coeFn_compLp hFzero U)
  simpa only [Function.comp_def, heq] using (continuous_integral_l2_complex.tendsto
    (hF.compLp hFzero T)).comp ((hF.continuous_compLp hFzero).tendsto T |>.comp hS)

/-- The centered Fourier exponential is globally Lipschitz. -/
theorem lipschitzWith_exp_I_mul_sub_one (u : ℝ) :
    LipschitzWith ‖u‖₊ (fun x : ℝ => Complex.exp (Complex.I * (u * x : ℝ)) - 1) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right]
  have hexp : Complex.exp (Complex.I * (u * x : ℝ)) -
      Complex.exp (Complex.I * (u * y : ℝ)) =
      Complex.exp (Complex.I * (u * y : ℝ)) *
        (Complex.exp (Complex.I * (u * (x - y) : ℝ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hexp, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (by rw [norm_mul]; rfl)

/-- Characteristic integrals pass to an `L²` limit on the original probability space. -/
theorem tendsto_integral_exp_of_tendsto_l2 [IsProbabilityMeasure μ]
    {ι : Type*} {l : Filter ι} {S : ι → Lp ℝ 2 μ} {T : Lp ℝ 2 μ}
    (hS : Tendsto S l (𝓝 T)) (u : ℝ) :
    Tendsto (fun n => ∫ ω, Complex.exp (Complex.I * (u * S n ω : ℝ)) ∂μ)
      l (𝓝 (∫ ω, Complex.exp (Complex.I * (u * T ω : ℝ)) ∂μ)) := by
  let F : ℝ → ℂ := fun x => Complex.exp (Complex.I * (u * x : ℝ)) - 1
  have hF : LipschitzWith ‖u‖₊ F := lipschitzWith_exp_I_mul_sub_one u
  have hFzero : F 0 = 0 := by simp [F]
  have heq (U : Lp ℝ 2 μ) :
      (∫ ω, Complex.exp (Complex.I * (u * U ω : ℝ)) ∂μ) =
        (∫ ω, F (U ω) ∂μ) + 1 := by
    have hInt : Integrable (fun ω => F (U ω)) μ :=
      (hF.comp_memLp hFzero (Lp.memLp U)).integrable (by norm_num)
    calc
      _ = ∫ ω, F (U ω) + 1 ∂μ := by simp [F]
      _ = (∫ ω, F (U ω) ∂μ) + 1 := by
        rw [integral_add hInt (integrable_const (1 : ℂ))]
        simp
  simp only [heq]
  exact (tendsto_integral_comp_lipschitz_of_tendsto_l2 hS hF hFzero).add_const 1

end RandomVariables

end LaguerrePolyaEvolutions
