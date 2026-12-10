module

public import OrbitalBeta.Foundations.IndependentSeries
public import OrbitalBeta.Foundations.NaturalSeries
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! L2 convergence and moments of the actual natural-order sum of an
independent centered real series with summable second moments. -/
@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ENNReal NNReal InnerProductSpace

namespace OrbitalBeta.Foundations

variable {S : Type*} {mS : MeasurableSpace S} {μ : Measure S}
variable {X : ℕ → S → ℝ}

theorem norm_toLp_two_sq {f : S → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖^2 = ∫ ω, (f ω)^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with ω hω
  simp only [hω, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

theorem eLpNorm_two_sum_sub_le_secondMoment_tail [IsProbabilityMeasure μ]
    (hLp : ∀ n, MemLp (X n) 2 μ) (hmean : ∀ n, ∫ ω, X n ω ∂μ = 0)
    (hind : iIndepFun X μ) (hsum : Summable (fun n => ∫ ω, (X n ω)^2 ∂μ))
    {m n : ℕ} (hmn : m ≤ n) :
    eLpNorm (fun ω => (∑ i ∈ Finset.range n, X i ω) -
      ∑ i ∈ Finset.range m, X i ω) 2 μ ≤
      ENNReal.ofReal (Real.sqrt ((∑' i, ∫ ω, (X i ω)^2 ∂μ) -
        ∑ i ∈ Finset.range m, ∫ ω, (X i ω)^2 ∂μ)) := by
  let f : S → ℝ := fun ω => (∑ i ∈ Finset.range n, X i ω) -
    ∑ i ∈ Finset.range m, X i ω
  have hf : MemLp f 2 μ := (memLp_finsetSum _ (fun i _ => hLp i)).sub
    (memLp_finsetSum _ (fun i _ => hLp i))
  have heq : f = fun ω => ∑ i ∈ Finset.range n \ Finset.range m, X i ω := by
    funext ω
    exact (eq_sub_iff_add_eq.mpr (Finset.sum_sdiff (Finset.range_mono hmn))).symm
  have hsq : ‖hf.toLp f‖^2 ≤ (∑' i, ∫ ω, (X i ω)^2 ∂μ) -
      ∑ i ∈ Finset.range m, ∫ ω, (X i ω)^2 ∂μ := by
    rw [norm_toLp_two_sq, heq, integral_sq_finset_sum_of_independent_centered hLp hmean hind]
    have hs := Finset.sum_sdiff (f := fun i => ∫ ω, (X i ω)^2 ∂μ) (Finset.range_mono hmn)
    have hb := hsum.sum_le_tsum (Finset.range n) (fun _ _ => integral_nonneg fun _ => sq_nonneg _)
    linarith
  change eLpNorm f 2 μ ≤ _
  rw [← Lp.enorm_toLp hf, ← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  calc
    ‖hf.toLp f‖ = Real.sqrt (‖hf.toLp f‖^2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ _ := Real.sqrt_le_sqrt hsq

theorem eLpNorm_two_naturalSum_sub_le_secondMoment_tail [IsProbabilityMeasure μ]
    (hXm : ∀ n, Measurable (X n)) (hLp : ∀ n, MemLp (X n) 2 μ)
    (hmean : ∀ n, ∫ ω, X n ω ∂μ = 0) (hind : iIndepFun X μ)
    (hsum : Summable (fun n => ∫ ω, (X n ω)^2 ∂μ)) (m : ℕ) :
    eLpNorm (fun ω => Draft.naturalSum (fun i => X i ω) -
      ∑ i ∈ Finset.range m, X i ω) 2 μ ≤
      ENNReal.ofReal (Real.sqrt ((∑' i, ∫ ω, (X i ω)^2 ∂μ) -
        ∑ i ∈ Finset.range m, ∫ ω, (X i ω)^2 ∂μ)) := by
  apply Lp.eLpNorm_le_of_ae_tendsto
    (u := (atTop : Filter ℕ))
    (f := fun n ω => (∑ i ∈ Finset.range n, X i ω) -
      ∑ i ∈ Finset.range m, X i ω)
  · filter_upwards [eventually_ge_atTop m] with n hn
    exact eLpNorm_two_sum_sub_le_secondMoment_tail hLp hmean hind hsum hn
  · intro n
    exact ((memLp_finsetSum _ fun i _ => hLp i).sub
      (memLp_finsetSum _ fun i _ => hLp i)).aestronglyMeasurable
  · exact ((measurable_naturalSum hXm).sub
      (Finset.measurable_fun_sum _ fun i _ => hXm i)).aestronglyMeasurable
  · filter_upwards [ae_naturalConverges_of_independent_centered hXm hLp hmean hind hsum]
      with ω hω
    exact (tendsto_naturalSum hω).sub tendsto_const_nhds

theorem memLp_two_naturalSum_of_independent_centered [IsProbabilityMeasure μ]
    (hXm : ∀ n, Measurable (X n)) (hLp : ∀ n, MemLp (X n) 2 μ)
    (hmean : ∀ n, ∫ ω, X n ω ∂μ = 0) (hind : iIndepFun X μ)
    (hsum : Summable (fun n => ∫ ω, (X n ω)^2 ∂μ)) :
    MemLp (fun ω => Draft.naturalSum (fun i => X i ω)) 2 μ := by
  have h := eLpNorm_two_naturalSum_sub_le_secondMoment_tail hXm hLp hmean hind hsum 0
  simp only [Finset.range_zero, Finset.sum_empty, sub_zero] at h
  exact h.trans_lt ENNReal.ofReal_lt_top

theorem tendsto_eLpNorm_two_naturalSum_of_independent_centered [IsProbabilityMeasure μ]
    (hXm : ∀ n, Measurable (X n)) (hLp : ∀ n, MemLp (X n) 2 μ)
    (hmean : ∀ n, ∫ ω, X n ω ∂μ = 0) (hind : iIndepFun X μ)
    (hsum : Summable (fun n => ∫ ω, (X n ω)^2 ∂μ)) :
    Tendsto (fun n => eLpNorm ((fun ω => ∑ i ∈ Finset.range n, X i ω) -
      (fun ω => Draft.naturalSum (fun i => X i ω))) 2 μ) atTop (𝓝 0) := by
  have hb : Tendsto (fun m => ENNReal.ofReal (Real.sqrt ((∑' i, ∫ ω, (X i ω)^2 ∂μ) -
      ∑ i ∈ Finset.range m, ∫ ω, (X i ω)^2 ∂μ))) atTop (𝓝 0) := by
    convert ENNReal.tendsto_ofReal
      (((tendsto_const_nhds (x := ∑' i, ∫ ω, (X i ω)^2 ∂μ)).sub
        hsum.hasSum.tendsto_sum_nat).sqrt) using 1
    simp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun _ => zero_le)
  intro n
  dsimp only
  rw [eLpNorm_sub_comm]
  exact eLpNorm_two_naturalSum_sub_le_secondMoment_tail hXm hLp hmean hind hsum n

theorem integral_naturalSum_of_independent_centered [IsProbabilityMeasure μ]
    (hXm : ∀ n, Measurable (X n)) (hLp : ∀ n, MemLp (X n) 2 μ)
    (hmean : ∀ n, ∫ ω, X n ω ∂μ = 0) (hind : iIndepFun X μ)
    (hsum : Summable (fun n => ∫ ω, (X n ω)^2 ∂μ)) :
    (∫ ω, Draft.naturalSum (fun i => X i ω) ∂μ) = 0 := by
  have h2 := tendsto_eLpNorm_two_naturalSum_of_independent_centered hXm hLp hmean hind hsum
  have h1 : Tendsto (fun n => eLpNorm ((fun ω => ∑ i ∈ Finset.range n, X i ω) -
      (fun ω => Draft.naturalSum (fun i => X i ω))) 1 μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
      (fun _ => eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))
  have hI := tendsto_integral_of_L1' (fun ω => Draft.naturalSum (fun i => X i ω))
    (Eventually.of_forall fun n => (memLp_finsetSum (Finset.range n)
      (fun i _ => hLp i)).integrable (by norm_num)) h1
  have hm : ∀ n, (∫ ω, ∑ i ∈ Finset.range n, X i ω ∂μ) = 0 := by
    intro n
    rw [integral_finsetSum _ (fun i _ => (hLp i).integrable (by norm_num))]
    simp only [hmean, Finset.sum_const_zero]
  exact tendsto_nhds_unique hI (by simpa only [hm] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))

theorem integral_sq_naturalSum_of_independent_centered [IsProbabilityMeasure μ]
    (hXm : ∀ n, Measurable (X n)) (hLp : ∀ n, MemLp (X n) 2 μ)
    (hmean : ∀ n, ∫ ω, X n ω ∂μ = 0) (hind : iIndepFun X μ)
    (hsum : Summable (fun n => ∫ ω, (X n ω)^2 ∂μ)) :
    (∫ ω, (Draft.naturalSum (fun i => X i ω))^2 ∂μ) =
      ∑' i, ∫ ω, (X i ω)^2 ∂μ := by
  have hf : ∀ n, MemLp (fun ω => ∑ i ∈ Finset.range n, X i ω) 2 μ :=
    fun _ => memLp_finsetSum _ fun i _ => hLp i
  have hg := memLp_two_naturalSum_of_independent_centered hXm hLp hmean hind hsum
  have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hf _ hg).mpr
    (tendsto_eLpNorm_two_naturalSum_of_independent_centered hXm hLp hmean hind hsum)
  have hsq : Tendsto (fun n => ∫ ω, (∑ i ∈ Finset.range n, X i ω)^2 ∂μ)
      atTop (𝓝 (∫ ω, (Draft.naturalSum (fun i => X i ω))^2 ∂μ)) := by
    simpa only [norm_toLp_two_sq] using ht.norm.pow 2
  have hsum' : Tendsto (fun n => ∑ i ∈ Finset.range n, ∫ ω, (X i ω)^2 ∂μ)
      atTop (𝓝 (∫ ω, (Draft.naturalSum (fun i => X i ω))^2 ∂μ)) := by
    simpa only [integral_sq_finset_sum_of_independent_centered hLp hmean hind] using hsq
  exact tendsto_nhds_unique hsum' hsum.hasSum.tendsto_sum_nat

theorem variance_naturalSum_of_independent_centered [IsProbabilityMeasure μ]
    (hXm : ∀ n, Measurable (X n)) (hLp : ∀ n, MemLp (X n) 2 μ)
    (hmean : ∀ n, ∫ ω, X n ω ∂μ = 0) (hind : iIndepFun X μ)
    (hsum : Summable (fun n => ∫ ω, (X n ω)^2 ∂μ)) :
    variance (fun ω => Draft.naturalSum (fun i => X i ω)) μ =
      ∑' i, ∫ ω, (X i ω)^2 ∂μ := by
  rw [variance_of_integral_eq_zero
    (memLp_two_naturalSum_of_independent_centered hXm hLp hmean hind hsum).aemeasurable
    (integral_naturalSum_of_independent_centered hXm hLp hmean hind hsum)]
  exact integral_sq_naturalSum_of_independent_centered hXm hLp hmean hind hsum

end OrbitalBeta.Foundations
