module

public import LaguerreEvolution.Internal.FiniteBilinearComparison
public import LaguerreEvolution.Internal.BoundedItoMeshEstimates
public import LaguerreEvolution.Internal.BrownianCrossVariation
import Mathlib.Tactic

/-! Actual cross-variation of bounded stochastic integrals. The bilinear
comparison is produced from the actual one-driver approximation estimates. -/

public section

open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma bounded_ito_bilinear_comparison_tendsto {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B C : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hC : IsBrownianReal C P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : StronglyAdapted ℱ B) (hCa : StronglyAdapted ℱ C)
    (hindB : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hindC : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => C t ω - C s ω) inferInstance) (ℱ s) P)
    (K H : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K) (hHa : StronglyAdapted ℱ H)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (hHc : ∀ᵐ ω ∂P, Continuous (fun t => H t ω)) (CK CH : ℝ≥0)
    (hKb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (CK : ℝ))
    (hHb : ∀ᵐ ω ∂P, ∀ t, ‖H t ω‖ ≤ (CH : ℝ)) (M N : ℝ≥0 → Ω → ℝ)
    (hMI : ∀ S, ∃ G : predictableL2Closure ℱ P,
      (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand K S ∧
        M S =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hindB G)
    (hNI : ∀ S, ∃ G : predictableL2Closure ℱ P,
      (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand H S ∧
        N S =ᵐ[P] itoTerminalIsometry hC.toIsPreBrownianReal ℱ hCa hindC G) (T : ℝ≥0) :
    Tendsto (fun n => ∫ ω, ∑ i ∈ Finset.range (n + 1),
      |(M (uniformItoTime T n (i + 1)) ω - M (uniformItoTime T n i) ω) *
          (N (uniformItoTime T n (i + 1)) ω - N (uniformItoTime T n i) ω) -
        (K (uniformItoTime T n i) ω *
          (B (uniformItoTime T n (i + 1)) ω - B (uniformItoTime T n i) ω)) *
        (H (uniformItoTime T n i) ω *
          (C (uniformItoTime T n (i + 1)) ω - C (uniformItoTime T n i) ω))| ∂P)
      atTop (nhds 0) := by
  let a := fun n i ω => M (uniformItoTime T n (i + 1)) ω - M (uniformItoTime T n i) ω
  let b := fun n i ω => N (uniformItoTime T n (i + 1)) ω - N (uniformItoTime T n i) ω
  let c := fun n i ω => K (uniformItoTime T n i) ω *
    (B (uniformItoTime T n (i + 1)) ω - B (uniformItoTime T n i) ω)
  let d := fun n i ω => H (uniformItoTime T n i) ω *
    (C (uniformItoTime T n (i + 1)) ω - C (uniformItoTime T n i) ω)
  have hM2 (s) : MemLp (M s) 2 P := by
    obtain ⟨G, _, hMG⟩ := hMI s
    exact (Lp.memLp (itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hindB G)).ae_eq hMG.symm
  have hN2 (s) : MemLp (N s) 2 P := by
    obtain ⟨G, _, hNG⟩ := hNI s
    exact (Lp.memLp (itoTerminalIsometry hC.toIsPreBrownianReal ℱ hCa hindC G)).ae_eq hNG.symm
  have ha (n i) : MemLp (a n i) 2 P := (hM2 _).sub (hM2 _)
  have hb (n i) : MemLp (b n i) 2 P := (hN2 _).sub (hN2 _)
  have hc (n i) : MemLp (c n i) 2 P := predictable_brownian_step_memLp_two hB.toIsPreBrownianReal ℱ
    _ _ _ (hKa _) (boundedAdapted_memLp_two ℱ K hKa CK hKb _) (hindB _ _ (uniformItoTime_mono T n i.le_succ))
  have hd (n i) : MemLp (d n i) 2 P := predictable_brownian_step_memLp_two hC.toIsPreBrownianReal ℱ
    _ _ _ (hHa _) (boundedAdapted_memLp_two ℱ H hHa CH hHb _) (hindC _ _ (uniformItoTime_mono T n i.le_succ))
  obtain ⟨hAEnergy, hAErr⟩ := bounded_ito_uniform_mesh_estimates_of_terminal hB ℱ hBa hindB
    K hKa hKc CK hKb M hMI T
  obtain ⟨hBEnergy, hBErr⟩ := bounded_ito_uniform_mesh_estimates_of_terminal hC ℱ hCa hindC
    H hHa hHc CH hHb N hNI T
  have hCEnergy (n) : (∫ ω, ∑ i ∈ Finset.range (n + 1), c n i ω ^ 2 ∂P) ≤
      (CK : ℝ) ^ 2 * (T : ℝ) := by
    simpa only [uniformItoTime_last, uniformItoTime_zero, NNReal.coe_zero, sub_zero] using
      predictable_brownian_mesh_energy_le hB.toIsPreBrownianReal ℱ hindB K hKa CK hKb
        (uniformItoTime T n) (uniformItoTime_mono T n) (n + 1)
  have hlim : Tendsto (fun n =>
      Real.sqrt (∫ ω, ∑ i ∈ Finset.range (n + 1), (a n i ω - c n i ω) ^ 2 ∂P) *
        Real.sqrt ((CH : ℝ) ^ 2 * (T : ℝ)) +
      Real.sqrt ((CK : ℝ) ^ 2 * (T : ℝ)) *
        Real.sqrt (∫ ω, ∑ i ∈ Finset.range (n + 1), (b n i ω - d n i ω) ^ 2 ∂P))
      atTop (nhds 0) := by
    have h := (((Real.continuous_sqrt.tendsto 0).comp hAErr).mul_const
      (Real.sqrt ((CH : ℝ) ^ 2 * (T : ℝ)))).add
        (((Real.continuous_sqrt.tendsto 0).comp hBErr).const_mul (Real.sqrt ((CK : ℝ) ^ 2 * (T : ℝ))))
    simpa only [Function.comp_def, Real.sqrt_zero, zero_mul, mul_zero, add_zero] using h
  apply squeeze_zero (fun _ => integral_nonneg (fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)) _ hlim
  intro n
  exact (finite_bilinear_error_integral_le (a n) (b n) (c n) (d n) (ha n) (hb n) (hc n) (hd n) (n + 1)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hBEnergy n)) (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hCEnergy n)) (Real.sqrt_nonneg _)))

set_option backward.isDefEq.respectTransparency false in
lemma bounded_ito_weighted_cross_limits {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B C : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hC : IsBrownianReal C P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : StronglyAdapted ℱ B) (hCa : StronglyAdapted ℱ C)
    (hindB : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hindC : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => C t ω - C s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ s t, s ≤ t → IndepFun (fun ω => B t ω - B s ω) (fun ω => C t ω - C s ω) P)
    (hjoint : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B t ω - B s ω, C t ω - C s ω)) inferInstance) (ℱ s) P)
    (K H : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K) (hHa : StronglyAdapted ℱ H)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (hHc : ∀ᵐ ω ∂P, Continuous (fun t => H t ω)) (CK CH : ℝ≥0)
    (hKb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (CK : ℝ))
    (hHb : ∀ᵐ ω ∂P, ∀ t, ‖H t ω‖ ≤ (CH : ℝ)) (M N : ℝ≥0 → Ω → ℝ)
    (hMI : ∀ S, ∃ G : predictableL2Closure ℱ P,
      (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand K S ∧
        M S =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hindB G)
    (hNI : ∀ S, ∃ G : predictableL2Closure ℱ P,
      (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand H S ∧
        N S =ᵐ[P] itoTerminalIsometry hC.toIsPreBrownianReal ℱ hCa hindC G) (T : ℝ≥0)
    (ξ : ℕ → ℕ → Ω → ℝ)
    (hξ : ∀ n i, StronglyMeasurable[ℱ (uniformItoTime T n i)] (ξ n i)) (A : ℝ≥0)
    (hξb : ∀ n i, ∀ᵐ ω ∂P, ‖ξ n i ω‖ ≤ (A : ℝ)) :
    (Tendsto (fun n => ∫ ω, |∑ i ∈ Finset.range (n + 1), ξ n i ω *
      ((M (uniformItoTime T n (i + 1)) ω - M (uniformItoTime T n i) ω) *
        (N (uniformItoTime T n (i + 1)) ω - N (uniformItoTime T n i) ω))| ∂P)
      atTop (nhds 0)) ∧
    TendstoInMeasure P (fun n ω => ∑ i ∈ Finset.range (n + 1), ξ n i ω *
      ((M (uniformItoTime T n (i + 1)) ω - M (uniformItoTime T n i) ω) *
        (N (uniformItoTime T n (i + 1)) ω - N (uniformItoTime T n i) ω))) atTop (fun _ => 0) := by
  let a := fun n i ω => M (uniformItoTime T n (i + 1)) ω - M (uniformItoTime T n i) ω
  let b := fun n i ω => N (uniformItoTime T n (i + 1)) ω - N (uniformItoTime T n i) ω
  let c := fun n i ω => K (uniformItoTime T n i) ω *
    (B (uniformItoTime T n (i + 1)) ω - B (uniformItoTime T n i) ω)
  let d := fun n i ω => H (uniformItoTime T n i) ω *
    (C (uniformItoTime T n (i + 1)) ω - C (uniformItoTime T n i) ω)
  let η := fun n i ω => ξ n i ω * K (uniformItoTime T n i) ω * H (uniformItoTime T n i) ω
  let Q := fun n ω => ∑ i ∈ Finset.range (n + 1), ξ n i ω * (a n i ω * b n i ω)
  let Qb := fun n => weightedBrownianCrossSum B C (uniformItoTime T n) (η n) (n + 1)
  let E := fun n ω => Q n ω - Qb n ω
  have hM2 (s) : MemLp (M s) 2 P := by
    obtain ⟨G, _, hMG⟩ := hMI s
    exact (Lp.memLp (itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hindB G)).ae_eq hMG.symm
  have hN2 (s) : MemLp (N s) 2 P := by
    obtain ⟨G, _, hNG⟩ := hNI s
    exact (Lp.memLp (itoTerminalIsometry hC.toIsPreBrownianReal ℱ hCa hindC G)).ae_eq hNG.symm
  have ha (n i) : MemLp (a n i) 2 P := (hM2 _).sub (hM2 _)
  have hb (n i) : MemLp (b n i) 2 P := (hN2 _).sub (hN2 _)
  have hc (n i) : MemLp (c n i) 2 P := predictable_brownian_step_memLp_two hB.toIsPreBrownianReal ℱ
    _ _ _ (hKa _) (boundedAdapted_memLp_two ℱ K hKa CK hKb _) (hindB _ _ (uniformItoTime_mono T n i.le_succ))
  have hd (n i) : MemLp (d n i) 2 P := predictable_brownian_step_memLp_two hC.toIsPreBrownianReal ℱ
    _ _ _ (hHa _) (boundedAdapted_memLp_two ℱ H hHa CH hHb _) (hindC _ _ (uniformItoTime_mono T n i.le_succ))
  have hηa (n i) : StronglyMeasurable[ℱ (uniformItoTime T n i)] (η n i) :=
    ((hξ n i).mul (hKa _)).mul (hHa _)
  have hηb (n i) : ∀ᵐ ω ∂P, ‖η n i ω‖ ≤ ((A * CK * CH : ℝ≥0) : ℝ) := by
    filter_upwards [hξb n i, hKb, hHb] with ω hξω hKω hHω
    simp only [η, norm_mul, NNReal.coe_mul]
    exact mul_le_mul (mul_le_mul hξω (hKω _) (norm_nonneg _) A.coe_nonneg)
      (hHω _) (norm_nonneg _) (mul_nonneg A.coe_nonneg CK.coe_nonneg)
  have hη2 (n i) : MemLp (η n i) 2 P := MemLp.of_bound
    ((hηa n i).mono (ℱ.le _)).aestronglyMeasurable ((A * CK * CH : ℝ≥0) : ℝ) (hηb n i)
  have hQb2 (n) : MemLp (Qb n) 2 P := weightedBrownianCrossSum_memLp_two
    hB.toIsPreBrownianReal hC.toIsPreBrownianReal ℱ hcross hjoint (uniformItoTime T n)
    (uniformItoTime_mono T n) (η n) (hηa n) (hη2 n) (n + 1)
  have hQInt (n) : Integrable (Q n) P := by
    apply integrable_finsetSum
    intro i _
    have hprod : Integrable (fun ω => a n i ω * b n i ω) P := by
      simpa only [Pi.mul_def] using (ha n i).integrable_mul (hb n i)
    exact hprod.bdd_mul ((hξ n i).mono (ℱ.le _)).aestronglyMeasurable (hξb n i)
  have hQbInt (n) : Integrable (Qb n) P := (hQb2 n).integrable (by norm_num)
  have hEInt (n) : Integrable (E n) P := (hQInt n).sub (hQbInt n)
  have hQbEq (n) (ω : Ω) : Qb n ω = ∑ i ∈ Finset.range (n + 1), ξ n i ω * (c n i ω * d n i ω) := by
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [η, crossBrownianIncrement, c, d]
    ring
  have hEEq (n) (ω : Ω) : E n ω =
      ∑ i ∈ Finset.range (n + 1), ξ n i ω * (a n i ω * b n i ω - c n i ω * d n i ω) := by
    dsimp only [E]
    rw [hQbEq]
    change (∑ i ∈ Finset.range (n + 1), ξ n i ω * (a n i ω * b n i ω)) - _ = _
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hComp := bounded_ito_bilinear_comparison_tendsto hB hC ℱ hBa hCa hindB hindC
    K H hKa hHa hKc hHc CK CH hKb hHb M N hMI hNI T
  have hEAbs : Tendsto (fun n => ∫ ω, |E n ω| ∂P) atTop (nhds 0) := by
    have hlim : Tendsto (fun n => (A : ℝ) * ∫ ω, ∑ i ∈ Finset.range (n + 1),
        |a n i ω * b n i ω - c n i ω * d n i ω| ∂P) atTop (nhds 0) := by
      simpa only [mul_zero] using hComp.const_mul (A : ℝ)
    apply squeeze_zero (fun _ => integral_nonneg (fun _ => abs_nonneg _)) _ hlim
    intro n
    rw [← integral_const_mul]
    apply integral_mono_ae (by simpa only [Real.norm_eq_abs] using (hEInt n).norm)
      ((finite_bilinear_error_integrable (a n) (b n) (c n) (d n) (ha n) (hb n) (hc n) (hd n) (n + 1)).const_mul (A : ℝ))
    filter_upwards [ae_all_iff.mpr (fun i => hξb n i)] with ω hξω
    rw [hEEq, Finset.mul_sum]
    calc
      _ ≤ ∑ i ∈ Finset.range (n + 1), |ξ n i ω * (a n i ω * b n i ω - c n i ω * d n i ω)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hξω i) (abs_nonneg _)
  have hQbAbs : Tendsto (fun n => ∫ ω, |Qb n ω| ∂P) atTop (nhds 0) := by
    have hms := brownian_uniform_weighted_cross_mean_square_tendsto
      hB.toIsPreBrownianReal hC.toIsPreBrownianReal ℱ hBa hCa hcross hjoint T η hηa
      ((A * CK * CH : ℝ≥0) : ℝ) (A * CK * CH).coe_nonneg hηb
    have hlim : Tendsto (fun n => Real.sqrt (∫ ω, Qb n ω ^ 2 ∂P)) atTop (nhds 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hms
    apply squeeze_zero (fun _ => integral_nonneg (fun _ => abs_nonneg _)) _ hlim
    intro n
    have h := real_integral_abs_mul_le_sqrt (hQb2 n) (memLp_const (1 : ℝ))
    simpa only [mul_one, one_pow, integral_const, probReal_univ, one_smul, Real.sqrt_one] using h
  have hQAbs : Tendsto (fun n => ∫ ω, |Q n ω| ∂P) atTop (nhds 0) := by
    have hlim : Tendsto (fun n => (∫ ω, |E n ω| ∂P) + ∫ ω, |Qb n ω| ∂P) atTop (nhds 0) := by
      simpa only [zero_add] using hEAbs.add hQbAbs
    apply squeeze_zero (fun _ => integral_nonneg (fun _ => abs_nonneg _)) _ hlim
    intro n
    have hEi : Integrable (fun ω => |E n ω|) P := by simpa only [Real.norm_eq_abs] using (hEInt n).norm
    have hBi : Integrable (fun ω => |Qb n ω|) P := by simpa only [Real.norm_eq_abs] using (hQbInt n).norm
    rw [← integral_add hEi hBi]
    apply integral_mono_ae (by simpa only [Real.norm_eq_abs] using (hQInt n).norm) (hEi.add hBi)
    exact Filter.Eventually.of_forall fun ω => by
      change |Q n ω| ≤ |Q n ω - Qb n ω| + |Qb n ω|
      simpa only [sub_add_cancel] using abs_add_le (Q n ω - Qb n ω) (Qb n ω)
  refine ⟨hQAbs, ?_⟩
  exact real_tendstoInMeasure_of_mean_abs_tendsto Q (fun _ => 0)
    (fun n => by simpa only [sub_zero] using hQInt n) (by simpa only [sub_zero] using hQAbs)

end LaguerreGeneral.Internal
