module

public import GLNSpde.Finite.ClosedGLCommonNoise
public import GLNSpde.Finite.GLPhysicalCouplingEstimate
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! Weak compact-open continuity of the actual closed finite GL path laws. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open InterlacingDiffusions.Stochastic
open scoped Topology BigOperators NNReal ENNReal

namespace GLNSpde
open Draft
variable {n : ℕ}

set_option maxHeartbeats 1000000 in
/-- Weak compact-open continuity on all closed starts, across every rank
stratum. The same-driver energy estimate is applied on a probability-one
trace carrying all paths of the convergent sequence. -/
theorem continuous_closedGLFiniteLaw (θ : ℝ) (n : ℕ) :
    Continuous (closedGLFiniteLaw (n := n) θ) := by
  rw [continuous_iff_seqContinuous]
  intro x y hxy
  let d (z : WPlus n) : ℝ := ∑ i, (z.val i - y.val i)^2
  have hd : Continuous d := continuous_finsetSum _ fun i _ =>
    (((continuous_apply i).comp continuous_subtype_val).sub continuous_const).pow 2
  have hd0 : d y = 0 := by simp [d]
  have hdlim : Tendsto (fun k => d (x k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hd0] using (hd.tendsto y).comp hxy
  apply tendsto_of_subseq_tendsto
  intro ns hns
  let q (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ k
  have hq (k : ℕ) : 0 < q k := by dsimp [q]; positivity
  have hq0 : Tendsto q atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hsmall (k : ℕ) : ∃ l : ℕ, d (x (ns l)) < (q k)^2 :=
    ((hdlim.comp hns).eventually (Iio_mem_nhds (sq_pos_of_pos (hq k)))).exists
  choose φ hφ using hsmall
  refine ⟨φ, ?_⟩
  let z (k : ℕ) := x (ns (φ k))
  change Tendsto (fun k => closedGLFiniteLaw θ (z k)) atTop (𝓝 (closedGLFiniteLaw θ y))
  let Ω := ConstructedLogBrownianSpace n
  let P : Measure Ω := constructedLogBrownianMeasure n
  let F := constructedLogBrownianFiltration n
  let B := LogBrownianDrivers n
  have hB : isBrownianFamily P F B := logBrownianFamily n
  haveI : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (constructedLogBrownianMeasure n))
  let G : Set Ω := closedGLBrownianGoodSet θ y B ∩ ⋂ k, closedGLBrownianGoodSet θ (z k) B
  have hG : MeasurableSet G := (measurableSet_closedGLBrownianGoodSet hB.1 θ y).inter
    (MeasurableSet.iInter (fun k => measurableSet_closedGLBrownianGoodSet hB.1 θ (z k)))
  have hfull : ∀ᵐ ω ∂P, ω ∈ G := by
    filter_upwards [closedGLBrownianGoodSet_full hB θ y, ae_all_iff.mpr (fun k =>
      closedGLBrownianGoodSet_full hB θ (z k))] with ω hy hz
    exact ⟨hy, mem_iInter.mpr hz⟩
  let Q : Measure G := P.comap Subtype.val
  haveI : IsProbabilityMeasure Q := fullMeasureTrace_probability G hG hfull
  let F' := traceFiltration F G
  let B' (i : Fin n) (ω : G) := B i ω.val
  have hB' : isBrownianFamily Q F' B' := isBrownianFamily_trace hB G hG hfull
  let Y := closedGLBrownianPath θ y B'
  let X (k : ℕ) := closedGLBrownianPath θ (z k) B'
  have hY := closedGLBrownianPath_equation hB' θ y (fun ω => ω.property.1)
  have hX (k : ℕ) := closedGLBrownianPath_equation hB' θ (z k) (fun ω => mem_iInter.mp ω.property.2 k)
  let A (m k : ℕ) : Set G :=
    {ω | q k ≤ prefixNorm (m : Time) (glDiscountedSquaredDistance θ (X k ω) (Y ω))}
  have hA (m k : ℕ) : Q (A m k) ≤ ENNReal.ofReal (q k) := by
    have hm := finiteGL_sameBrownian_maximal θ hB' (X k) Y (hX k).1 hY.1
      (hX k).2.1 hY.2.1 (hX k).2.2 hY.2.2 (z k) y
      (ae_of_all _ (closedGLBrownianPath_initial θ (z k) B'))
      (ae_of_all _ (closedGLBrownianPath_initial θ y B')) (m : Time) (hq k)
    change q k * Q.real (A m k) ≤ d (z k) at hm
    have hb : Q.real (A m k) ≤ q k := by
      apply (le_of_mul_le_mul_left ?_ (hq k))
      exact hm.trans (by simpa only [pow_two] using (hφ k).le)
    rw [← ofReal_measureReal (μ := Q) (s := A m k)]
    exact ENNReal.ofReal_le_ofReal hb
  have hsum : ∑' k, ENNReal.ofReal (q k) = 2 := by
    have he (k : ℕ) : ENNReal.ofReal (q k) = (2⁻¹ : ℝ≥0∞)^k := by
      dsimp only [q]
      rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div]
    simp_rw [he]
    exact ENNReal.tsum_geometric_two
  have hBC (m : ℕ) : ∀ᵐ ω ∂Q, ∀ᶠ k in atTop, ω ∉ A m k := by
    apply ae_eventually_notMem
    exact ne_top_of_le_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      ((ENNReal.tsum_le_tsum (hA m)).trans_eq hsum)
  have hpaths : ∀ᵐ ω ∂Q, Tendsto (fun k => X k ω) atTop (𝓝 (Y ω)) := by
    filter_upwards [ae_all_iff.mpr hBC] with ω ho
    let e : C(WPlus n, Fin n → ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
    apply (ContinuousMap.isEmbedding_postcomp e Topology.IsEmbedding.subtypeVal).tendsto_nhds_iff.mpr
    apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
    intro K hK
    obtain ⟨T, hT⟩ := hK.bddAbove
    obtain ⟨m, hm⟩ := exists_nat_ge T
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    let c : ℝ := θ + (n : ℝ) + 1
    let C : ℝ := Real.exp (|c| * (m : ℝ))
    have hqc : Tendsto (fun k => C * q k) atTop (𝓝 0) := by
      simpa only [mul_zero] using hq0.const_mul C
    filter_upwards [ho m, hqc.eventually (Iio_mem_nhds (sq_pos_of_pos hε))] with k hk hkc t ht
    have htm : t ≤ (m : Time) := (hT ht).trans hm
    have hp : prefixNorm (m : Time) (glDiscountedSquaredDistance θ (X k ω) (Y ω)) < q k :=
      lt_of_not_ge hk
    have hE := (prefixNorm_lt_iff.mp hp) t htm
    let s := ∑ i, ((X k ω t).val i - (Y ω t).val i)^2
    have hs : 0 ≤ s := Finset.sum_nonneg fun i _ => sq_nonneg _
    change ‖Real.exp (-c * (t : ℝ)) * s‖ < q k at hE
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hs)] at hE
    have htR : (t : ℝ) ≤ (m : ℝ) := by exact_mod_cast htm
    have hexp : Real.exp (c * (t : ℝ)) ≤ C := Real.exp_le_exp.mpr
      ((mul_le_mul_of_nonneg_right (le_abs_self c) t.coe_nonneg).trans
        (mul_le_mul_of_nonneg_left htR (abs_nonneg c)))
    have hsq : s < ε ^ 2 := by
      have heq : Real.exp (c * (t : ℝ)) * (Real.exp (-c * (t : ℝ)) * s) = s := by
        rw [← mul_assoc, ← Real.exp_add]
        simp [neg_mul]
      rw [← heq]
      exact ((mul_lt_mul_of_pos_left hE (Real.exp_pos _)).trans_le
        (mul_le_mul_of_nonneg_right hexp (hq k).le)).trans hkc
    rw [dist_comm]
    change dist (X k ω t).val (Y ω t).val < ε
    rw [dist_eq_norm]
    apply (pi_norm_lt_iff hε).mpr
    intro i
    have hterm : ((X k ω t).val i - (Y ω t).val i)^2 ≤ s :=
      Finset.single_le_sum (fun j _ => sq_nonneg ((X k ω t).val j - (Y ω t).val j))
        (Finset.mem_univ i)
    change |(X k ω t).val i - (Y ω t).val i| < ε
    exact (sq_lt_sq₀ (abs_nonneg _) hε.le).mp (by simpa only [sq_abs] using hterm.trans_lt hsq)
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hYl := closedGLBrownianPath_law hB' θ y
  have hXl (k : ℕ) := closedGLBrownianPath_law hB' θ (z k)
  have hYm := measurable_closedGLBrownianPath hB'.1 θ y
  have hXm (k : ℕ) := measurable_closedGLBrownianPath hB'.1 θ (z k)
  simp_rw [← hYl, ← hXl]
  simp_rw [integral_map (hXm _).aemeasurable f.continuous.measurable.aestronglyMeasurable]
  rw [integral_map hYm.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
  · intro k
    exact (f.continuous.measurable.comp (hXm k)).aestronglyMeasurable
  · exact integrable_const _
  · intro k
    exact ae_of_all _ fun ω => f.norm_coe_le_norm (X k ω)
  · exact hpaths.mono fun _ hw => f.continuous.continuousAt.tendsto.comp hw

end GLNSpde
