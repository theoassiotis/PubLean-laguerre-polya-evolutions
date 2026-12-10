module

public import LaguerreEvolution.Internal.BoundedItoCrossVariation









@[expose] public section

open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal

namespace MatrixBougerol.SameDriverItoCovariation

/-- Literal compensated bilinear increment sum of two processes. -/
noncomputable def weightedSameDriverCovariationError {Ω : Type*}
    (M N K H : ℝ≥0 → Ω → ℝ) (t : ℕ → ℝ≥0) (ξ : ℕ → Ω → ℝ)
    (m : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range m, ξ i ω *
    ((M (t (i + 1)) ω - M (t i) ω) * (N (t (i + 1)) ω - N (t i) ω) -
      K (t i) ω * H (t i) ω * ((t (i + 1) : ℝ) - t i))

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
  (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
  (hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
  (K H : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K) (hHa : StronglyAdapted ℱ H)
  (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
  (hHc : ∀ᵐ ω ∂P, Continuous (fun t => H t ω)) (CK CH : ℝ≥0)
  (hKb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (CK : ℝ))
  (hHb : ∀ᵐ ω ∂P, ∀ t, ‖H t ω‖ ≤ (CH : ℝ)) (M N : ℝ≥0 → Ω → ℝ)
  (hMI : ∀ S, ∃ G : predictableL2Closure ℱ P,
    (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand K S ∧
      M S =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind G)
  (hNI : ∀ S, ∃ G : predictableL2Closure ℱ P,
    (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand H S ∧
      N S =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind G)

include hB hBa hind hKa hHa hKc hHc CK CH hKb hHb hMI hNI in
set_option backward.isDefEq.respectTransparency false in
/-- Actual same-driver compensated covariation: integrability, L¹ and measure limits. -/
lemma bounded_same_driver_ito_covariation_limits (T : ℝ≥0)
    (ξ : ℕ → ℕ → Ω → ℝ)
    (hξ : ∀ n i, StronglyMeasurable[ℱ (uniformItoTime T n i)] (ξ n i)) (A : ℝ≥0)
    (hξb : ∀ n i, ∀ᵐ ω ∂P, ‖ξ n i ω‖ ≤ (A : ℝ)) :
    (∀ n, Integrable
      (weightedSameDriverCovariationError M N K H (uniformItoTime T n) (ξ n) (n + 1)) P) ∧
    (Tendsto (fun n => ∫ ω,
      |weightedSameDriverCovariationError M N K H (uniformItoTime T n) (ξ n) (n + 1) ω| ∂P)
      atTop (nhds 0)) ∧
    TendstoInMeasure P
      (fun n => weightedSameDriverCovariationError M N K H (uniformItoTime T n) (ξ n) (n + 1))
      atTop (fun _ => 0) := by
  let a := fun n i ω => M (uniformItoTime T n (i + 1)) ω - M (uniformItoTime T n i) ω
  let b := fun n i ω => N (uniformItoTime T n (i + 1)) ω - N (uniformItoTime T n i) ω
  let c := fun n i ω => K (uniformItoTime T n i) ω *
    (B (uniformItoTime T n (i + 1)) ω - B (uniformItoTime T n i) ω)
  let d := fun n i ω => H (uniformItoTime T n i) ω *
    (B (uniformItoTime T n (i + 1)) ω - B (uniformItoTime T n i) ω)
  let η := fun n i ω => ξ n i ω * K (uniformItoTime T n i) ω * H (uniformItoTime T n i) ω
  let Q := fun n => weightedSameDriverCovariationError M N K H
    (uniformItoTime T n) (ξ n) (n + 1)
  let W := fun n => weightedCenteredQuadraticSum B (uniformItoTime T n) (η n) (n + 1)
  let E := fun n ω => ∑ i ∈ Finset.range (n + 1),
    ξ n i ω * (a n i ω * b n i ω - c n i ω * d n i ω)
  have hM2 (s) : MemLp (M s) 2 P := by
    obtain ⟨G, _, hMG⟩ := hMI s
    exact (Lp.memLp (itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind G)).ae_eq hMG.symm
  have hN2 (s) : MemLp (N s) 2 P := by
    obtain ⟨G, _, hNG⟩ := hNI s
    exact (Lp.memLp (itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind G)).ae_eq hNG.symm
  have ha (n i) : MemLp (a n i) 2 P := (hM2 _).sub (hM2 _)
  have hb (n i) : MemLp (b n i) 2 P := (hN2 _).sub (hN2 _)
  have hc (n i) : MemLp (c n i) 2 P := predictable_brownian_step_memLp_two
    hB.toIsPreBrownianReal ℱ _ _ _ (hKa _)
    (boundedAdapted_memLp_two ℱ K hKa CK hKb _)
    (hind _ _ (uniformItoTime_mono T n i.le_succ))
  have hd (n i) : MemLp (d n i) 2 P := predictable_brownian_step_memLp_two
    hB.toIsPreBrownianReal ℱ _ _ _ (hHa _)
    (boundedAdapted_memLp_two ℱ H hHa CH hHb _)
    (hind _ _ (uniformItoTime_mono T n i.le_succ))
  have hηa (n i) : StronglyMeasurable[ℱ (uniformItoTime T n i)] (η n i) :=
    ((hξ n i).mul (hKa _)).mul (hHa _)
  have hηb (n i) : ∀ᵐ ω ∂P, ‖η n i ω‖ ≤ ((A * CK * CH : ℝ≥0) : ℝ) := by
    filter_upwards [hξb n i, hKb, hHb] with ω hξω hKω hHω
    simp only [η, norm_mul, NNReal.coe_mul]
    exact mul_le_mul (mul_le_mul hξω (hKω _) (norm_nonneg _) A.coe_nonneg)
      (hHω _) (norm_nonneg _) (mul_nonneg A.coe_nonneg CK.coe_nonneg)
  have hη2 (n i) : MemLp (η n i) 2 P := MemLp.of_bound
    ((hηa n i).mono (ℱ.le _)).aestronglyMeasurable ((A * CK * CH : ℝ≥0) : ℝ) (hηb n i)
  have hW2 (n) : MemLp (W n) 2 P := weightedCenteredQuadraticSum_memLp_two
    hB.toIsPreBrownianReal ℱ hind (uniformItoTime T n)
    (uniformItoTime_mono T n) (η n) (hηa n) (hη2 n) (n + 1)
  have hWInt (n) : Integrable (W n) P := (hW2 n).integrable (by norm_num)
  have hEInt (n) : Integrable (E n) P := by
    apply integrable_finsetSum
    intro i _
    have hab : Integrable (fun ω => a n i ω * b n i ω) P := by
      simpa only [Pi.mul_def] using (ha n i).integrable_mul (hb n i)
    have hcd : Integrable (fun ω => c n i ω * d n i ω) P := by
      simpa only [Pi.mul_def] using (hc n i).integrable_mul (hd n i)
    exact (hab.sub hcd).bdd_mul ((hξ n i).mono (ℱ.le _)).aestronglyMeasurable (hξb n i)
  have hQEq (n) (ω : Ω) : Q n ω = E n ω + W n ω := by
    dsimp only [Q, E, W, weightedSameDriverCovariationError,
      weightedCenteredQuadraticSum, centeredBrownianSquare]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [a, b, c, d, η]
    ring
  have hQInt (n) : Integrable (Q n) P := by
    apply ((hEInt n).add (hWInt n)).congr
    exact Filter.Eventually.of_forall (fun ω => (hQEq n ω).symm)
  have hComp := bounded_ito_bilinear_comparison_tendsto hB hB ℱ hBa hBa hind hind
    K H hKa hHa hKc hHc CK CH hKb hHb M N hMI hNI T
  have hEAbs : Tendsto (fun n => ∫ ω, |E n ω| ∂P) atTop (nhds 0) := by
    have hlim : Tendsto (fun n => (A : ℝ) * ∫ ω, ∑ i ∈ Finset.range (n + 1),
        |a n i ω * b n i ω - c n i ω * d n i ω| ∂P) atTop (nhds 0) := by
      simpa only [mul_zero] using hComp.const_mul (A : ℝ)
    apply squeeze_zero (fun _ => integral_nonneg (fun _ => abs_nonneg _)) _ hlim
    intro n
    rw [← integral_const_mul]
    apply integral_mono_ae (by simpa only [Real.norm_eq_abs] using (hEInt n).norm)
      ((finite_bilinear_error_integrable (a n) (b n) (c n) (d n)
        (ha n) (hb n) (hc n) (hd n) (n + 1)).const_mul (A : ℝ))
    filter_upwards [ae_all_iff.mpr (fun i => hξb n i)] with ω hξω
    change |∑ i ∈ Finset.range (n + 1), ξ n i ω *
      (a n i ω * b n i ω - c n i ω * d n i ω)| ≤ _
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ i ∈ Finset.range (n + 1),
          |ξ n i ω * (a n i ω * b n i ω - c n i ω * d n i ω)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hξω i) (abs_nonneg _)
  have hWAbs : Tendsto (fun n => ∫ ω, |W n ω| ∂P) atTop (nhds 0) := by
    have hms := brownian_uniform_weighted_quadratic_mean_square_tendsto
      hB.toIsPreBrownianReal ℱ hBa hind T η hηa
      ((A * CK * CH : ℝ≥0) : ℝ) (A * CK * CH).coe_nonneg hηb
    have hlim : Tendsto (fun n => Real.sqrt (∫ ω, W n ω ^ 2 ∂P)) atTop (nhds 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hms
    apply squeeze_zero (fun _ => integral_nonneg (fun _ => abs_nonneg _)) _ hlim
    intro n
    have h := real_integral_abs_mul_le_sqrt (hW2 n) (memLp_const (1 : ℝ))
    simpa only [mul_one, one_pow, integral_const, probReal_univ, one_smul,
      Real.sqrt_one] using h
  have hQAbs : Tendsto (fun n => ∫ ω, |Q n ω| ∂P) atTop (nhds 0) := by
    have hlim : Tendsto (fun n => (∫ ω, |E n ω| ∂P) + ∫ ω, |W n ω| ∂P)
        atTop (nhds 0) := by
      simpa only [zero_add] using hEAbs.add hWAbs
    apply squeeze_zero (fun _ => integral_nonneg (fun _ => abs_nonneg _)) _ hlim
    intro n
    have hEi : Integrable (fun ω => |E n ω|) P := by
      simpa only [Real.norm_eq_abs] using (hEInt n).norm
    have hWi : Integrable (fun ω => |W n ω|) P := by
      simpa only [Real.norm_eq_abs] using (hWInt n).norm
    rw [← integral_add hEi hWi]
    apply integral_mono_ae (by simpa only [Real.norm_eq_abs] using (hQInt n).norm)
      (hEi.add hWi)
    exact Filter.Eventually.of_forall fun ω => by
      change |Q n ω| ≤ |E n ω| + |W n ω|
      rw [hQEq]
      exact abs_add_le _ _
  refine ⟨hQInt, hQAbs, ?_⟩
  exact real_tendstoInMeasure_of_mean_abs_tendsto Q (fun _ => 0)
    (fun n => by simpa only [sub_zero] using hQInt n) (by simpa only [sub_zero] using hQAbs)

end MatrixBougerol.SameDriverItoCovariation
