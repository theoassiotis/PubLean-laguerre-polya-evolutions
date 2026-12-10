module

public import LaguerreEvolution.Internal.ItoQuadraticEnergy
import Mathlib.Tactic

/-! Actual quadratic-variation convergence for the constructed bounded Itô integral. -/

public section

open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma exists_bounded_ito_quadratic_variation {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (K : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted ℱ K)
    (hp : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (C : ℝ≥0)
    (hb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ)) :
    ∃ M : ℝ≥0 → Ω → ℝ, StronglyAdapted ℱ M ∧ Martingale M ℱ P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => M t ω)) ∧ (∀ t, MemLp (M t) 2 P) ∧
        (∀ T, ∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand K T ∧
            M T =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H) ∧
        ∀ T,
          (Tendsto (fun n => ∫ ω, ∑ i ∈ Finset.range (n + 1),
            |(M (uniformItoTime T n (i + 1)) ω - M (uniformItoTime T n i) ω) ^ 2 -
              (K (uniformItoTime T n i) ω *
                (B (uniformItoTime T n (i + 1)) ω - B (uniformItoTime T n i) ω)) ^ 2| ∂P)
            atTop (nhds 0)) ∧
          TendstoInMeasure P (fun n ω => ∑ i ∈ Finset.range (n + 1),
            (M (uniformItoTime T n (i + 1)) ω - M (uniformItoTime T n i) ω) ^ 2) atTop
            (fun ω => ∫ s in Ioc (0 : ℝ) (T : ℝ), K s.toNNReal ω ^ 2) := by
  obtain ⟨M, hMa, hMm, hMc, hM2, hMI, hApprox⟩ :=
    exists_bounded_ito_uniform_increment_approximation hB ℱ hBa hind K ha hp C hb
  have hMBound (S : ℝ≥0) : (∫ ω, M S ω ^ 2 ∂P) ≤ (C : ℝ) ^ 2 * (S : ℝ) := by
    obtain ⟨H, hH, hMH⟩ := hMI S
    calc
      _ = ∫ ω, itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H ω ^ 2 ∂P := by
        apply integral_congr_ae
        filter_upwards [hMH] with ω hω
        exact congrArg (fun r : ℝ => r ^ 2) hω
      _ ≤ _ := bounded_cutoff_terminal_energy_le hB.toIsPreBrownianReal ℱ hBa hind K C S hb H hH
  refine ⟨M, hMa, hMm, hMc, hM2, hMI, ?_⟩
  intro T
  let a : ℕ → ℕ → Ω → ℝ := fun n i ω => M (uniformItoTime T n (i + 1)) ω - M (uniformItoTime T n i) ω
  let b : ℕ → ℕ → Ω → ℝ := fun n i ω => K (uniformItoTime T n i) ω *
    (B (uniformItoTime T n (i + 1)) ω - B (uniformItoTime T n i) ω)
  have hA (n i) : MemLp (a n i) 2 P := (hM2 _).sub (hM2 _)
  have hK2 (s) : MemLp (K s) 2 P := boundedAdapted_memLp_two ℱ K ha C hb s
  have hBb (n i) : MemLp (b n i) 2 P := predictable_brownian_step_memLp_two hB.toIsPreBrownianReal ℱ
    (uniformItoTime T n i) (uniformItoTime T n (i + 1)) (K (uniformItoTime T n i)) (ha _) (hK2 _)
    (hind _ _ (uniformItoTime_mono T n i.le_succ))
  have hIntA (n) : Integrable (fun ω => ∑ i ∈ Finset.range (n + 1), a n i ω ^ 2) P :=
    integrable_finsetSum _ (fun i _ => (hA n i).integrable_sq)
  have hIntB (n) : Integrable (fun ω => ∑ i ∈ Finset.range (n + 1), b n i ω ^ 2) P :=
    integrable_finsetSum _ (fun i _ => (hBb n i).integrable_sq)
  have hAEnergy (n) : (∫ ω, ∑ i ∈ Finset.range (n + 1), a n i ω ^ 2 ∂P) ≤ (C : ℝ) ^ 2 * (T : ℝ) := by
    have h := l2Martingale_mesh_energy ℱ M hMm hM2 (uniformItoTime T n) (uniformItoTime_mono T n) (n + 1)
    simp only [uniformItoTime_last, uniformItoTime_zero] at h
    calc
      _ = (∫ ω, M T ω ^ 2 ∂P) - ∫ ω, M 0 ω ^ 2 ∂P := h
      _ ≤ ∫ ω, M T ω ^ 2 ∂P := sub_le_self _ (integral_nonneg (fun _ => sq_nonneg _))
      _ ≤ _ := hMBound T
  have hBEnergy (n) : (∫ ω, ∑ i ∈ Finset.range (n + 1), b n i ω ^ 2 ∂P) ≤ (C : ℝ) ^ 2 * (T : ℝ) := by
    rw [integral_finsetSum _ (fun i _ => (hBb n i).integrable_sq)]
    have hs (i) : (∫ ω, b n i ω ^ 2 ∂P) =
        ((uniformItoTime T n (i + 1) : ℝ) - uniformItoTime T n i) *
          ∫ ω, K (uniformItoTime T n i) ω ^ 2 ∂P :=
      predictable_brownian_step_isometry hB.toIsPreBrownianReal ℱ _ _
        (uniformItoTime_mono T n i.le_succ) (K (uniformItoTime T n i)) (ha _) (hK2 _)
        (hind _ _ (uniformItoTime_mono T n i.le_succ))
    simp_rw [hs]
    calc
      _ ≤ ∑ i ∈ Finset.range (n + 1),
          ((uniformItoTime T n (i + 1) : ℝ) - uniformItoTime T n i) * (C : ℝ) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left
          (integral_sq_le_of_ae_bound (hK2 _) C C.coe_nonneg (hb.mono fun _ h => h _))
          (sub_nonneg.mpr (show (uniformItoTime T n i : ℝ) ≤ uniformItoTime T n (i + 1) from
            uniformItoTime_mono T n i.le_succ))
      _ = _ := by
        rw [← Finset.sum_mul]
        have ht := Finset.sum_range_sub (fun i => (uniformItoTime T n i : ℝ)) (n + 1)
        simp only [uniformItoTime_last, uniformItoTime_zero, NNReal.coe_zero, sub_zero] at ht
        rw [ht, mul_comm]
  have hPlusEnergy (n) : (∫ ω, ∑ i ∈ Finset.range (n + 1), (a n i ω + b n i ω) ^ 2 ∂P) ≤
      ((4 * C ^ 2 * T : ℝ≥0) : ℝ) := by
    have hInt : Integrable (fun ω => ∑ i ∈ Finset.range (n + 1), (a n i ω + b n i ω) ^ 2) P :=
      integrable_finsetSum _ (fun i _ => ((hA n i).add (hBb n i)).integrable_sq)
    have hIntR : Integrable (fun ω => 2 * ((∑ i ∈ Finset.range (n + 1), a n i ω ^ 2) +
        ∑ i ∈ Finset.range (n + 1), b n i ω ^ 2)) P := ((hIntA n).add (hIntB n)).const_mul 2
    have hpnt (ω) : (∑ i ∈ Finset.range (n + 1), (a n i ω + b n i ω) ^ 2) ≤
        2 * ((∑ i ∈ Finset.range (n + 1), a n i ω ^ 2) + ∑ i ∈ Finset.range (n + 1), b n i ω ^ 2) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      nlinarith only [sq_nonneg (a n i ω - b n i ω)]
    have h := integral_mono_ae hInt hIntR (Filter.Eventually.of_forall hpnt)
    rw [integral_const_mul] at h
    have hadd := integral_add (hIntA n) (hIntB n)
    rw [hadd] at h
    change _ ≤ 4 * (C : ℝ) ^ 2 * (T : ℝ)
    nlinarith only [h, hAEnergy n, hBEnergy n]
  have hAbs : Tendsto (fun n => ∫ ω, ∑ i ∈ Finset.range (n + 1),
      |a n i ω ^ 2 - b n i ω ^ 2| ∂P) atTop (nhds 0) :=
    finite_quadratic_error_tendsto_of_energy a b hA hBb (fun n => n + 1) (4 * C ^ 2 * T)
      (hApprox T) hPlusEnergy
  refine ⟨hAbs, ?_⟩
  let Q : ℕ → Ω → ℝ := fun n ω => ∑ i ∈ Finset.range (n + 1), a n i ω ^ 2
  let Qb : ℕ → Ω → ℝ := fun n ω => ∑ i ∈ Finset.range (n + 1), b n i ω ^ 2
  let E : ℕ → Ω → ℝ := fun n ω => Q n ω - Qb n ω
  have hEInt (n) : Integrable (E n) P := (hIntA n).sub (hIntB n)
  have hEAbs : Tendsto (fun n => ∫ ω, |E n ω| ∂P) atTop (nhds 0) := by
    apply squeeze_zero (fun _ => integral_nonneg (fun _ => abs_nonneg _)) _ hAbs
    intro n
    apply integral_mono_ae (by simpa only [Real.norm_eq_abs] using (hEInt n).norm)
      (finite_quadratic_difference_integrable (a n) (b n) (hA n) (hBb n) (n + 1))
    exact Filter.Eventually.of_forall fun ω => by
      change |(∑ i ∈ Finset.range (n + 1), a n i ω ^ 2) - ∑ i ∈ Finset.range (n + 1), b n i ω ^ 2| ≤ _
      rw [← Finset.sum_sub_distrib]
      exact Finset.abs_sum_le_sum_abs _ _
  have hEConv : TendstoInMeasure P E atTop (fun _ => 0) :=
    real_tendstoInMeasure_of_mean_abs_tendsto E (fun _ => 0)
      (fun n => by simpa only [sub_zero] using hEInt n) (by simpa only [sub_zero] using hEAbs)
  let ρ : ℝ≥0 → Ω → ℝ := fun s ω => K s ω ^ 2
  have hρa : StronglyAdapted ℱ ρ := fun s => (ha s).pow 2
  have hρp : ∀ᵐ ω ∂P, Continuous (fun s => ρ s ω) := hp.mono fun _ h => h.pow 2
  have hρb : ∀ᵐ ω ∂P, ∀ s, ‖ρ s ω‖ ≤ ((C ^ 2 : ℝ≥0) : ℝ) := by
    filter_upwards [hb] with ω hω
    intro s
    change ‖K s ω ^ 2‖ ≤ (C : ℝ) ^ 2
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hω s) 2
  let W : ℕ → Ω → ℝ := fun n => weightedCenteredQuadraticSum B (uniformItoTime T n)
    (fun i => ρ (uniformItoTime T n i)) (n + 1)
  let V : ℕ → Ω → ℝ := fun n => uniformTimeWeightSum ρ T n
  let D : Ω → ℝ := fun ω => ∫ s in Ioc (0 : ℝ) (T : ℝ), ρ s.toNNReal ω
  have hWConv : TendstoInMeasure P W atTop (fun _ => 0) := by
    apply real_tendstoInMeasure_of_mean_square_tendsto W (fun _ => 0)
    · intro n
      simpa only [sub_zero] using weightedCenteredQuadraticSum_memLp_two hB.toIsPreBrownianReal ℱ hind
        (uniformItoTime T n) (uniformItoTime_mono T n) (fun i => ρ (uniformItoTime T n i))
        (fun _ => hρa _) (fun _ => boundedAdapted_memLp_two ℱ ρ hρa (C ^ 2) hρb _) (n + 1)
    · simpa only [sub_zero] using brownian_uniform_weighted_quadratic_mean_square_tendsto
        hB.toIsPreBrownianReal ℱ hBa hind T (fun n i => ρ (uniformItoTime T n i)) (fun _ _ => hρa _)
        ((C ^ 2 : ℝ≥0) : ℝ) (C ^ 2).coe_nonneg (fun n i => hρb.mono fun _ h => h (uniformItoTime T n i))
  have hV : ∀ᵐ ω ∂P, Tendsto (fun n => V n ω) atTop (nhds (D ω)) :=
    uniformTimeWeightSum_tendsto_ae ρ T hρp
  have hWV (n : ℕ) (ω : Ω) : W n ω + V n ω = Qb n ω := by
    have h := congrFun (weightedCenteredQuadraticSum_eq_error (B := B) (uniformItoTime T n)
      (fun i => ρ (uniformItoTime T n i)) (n + 1)) ω
    have hpow : (∑ i ∈ Finset.range (n + 1), ρ (uniformItoTime T n i) ω *
        (B (uniformItoTime T n (i + 1)) ω - B (uniformItoTime T n i) ω) ^ 2) = Qb n ω := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [ρ, b]
      ring
    change W n ω = _ - V n ω at h
    rw [hpow] at h
    linarith only [h]
  have hQmeas (n) : AEStronglyMeasurable (Q n) P := (hIntA n).aestronglyMeasurable
  apply (exists_seq_tendstoInMeasure_atTop_iff hQmeas).mpr
  intro ns hns
  obtain ⟨φ, hφ, hE⟩ := (hEConv.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨ψ, hψ, hW⟩ := (hWConv.comp (hns.comp hφ).tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨φ ∘ ψ, hφ.comp hψ, ?_⟩
  filter_upwards [hE, hW, hV] with ω hEω hWω hVω
  have he' := hEω.comp hψ.tendsto_atTop
  have hv' := hVω.comp ((hns.comp hφ).comp hψ).tendsto_atTop
  have h := he'.add (hWω.add hv')
  have heq (n) : E n ω + (W n ω + V n ω) = Q n ω := by
    rw [hWV]
    exact sub_add_cancel _ _
  have hc := h.congr' (Filter.Eventually.of_forall fun n => heq (ns (φ (ψ n))))
  simpa only [Function.comp_def, zero_add] using hc

set_option backward.isDefEq.respectTransparency false in
lemma bounded_ito_quadratic_variation_of_terminal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (K : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted ℱ K)
    (hp : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (C : ℝ≥0)
    (hb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ)) (M : ℝ≥0 → Ω → ℝ)
    (hMI : ∀ T, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand K T ∧
        M T =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H) (T : ℝ≥0) :
    TendstoInMeasure P (fun n ω => ∑ i ∈ Finset.range (n + 1),
      (M (uniformItoTime T n (i + 1)) ω - M (uniformItoTime T n i) ω) ^ 2) atTop
      (fun ω => ∫ s in Ioc (0 : ℝ) (T : ℝ), K s.toNNReal ω ^ 2) := by
  obtain ⟨N, _, _, _, _, hNI, hNQ⟩ := exists_bounded_ito_quadratic_variation hB ℱ hBa hind K ha hp C hb
  have hNM (s) : N s =ᵐ[P] M s := by
    obtain ⟨G, hG, hNG⟩ := hNI s
    obtain ⟨H, hH, hMH⟩ := hMI s
    have he : G = H := Subtype.ext (Lp.ext (hG.trans hH.symm))
    rw [he] at hNG
    exact hNG.trans hMH.symm
  have heq (n) : (fun ω => ∑ i ∈ Finset.range (n + 1),
      (N (uniformItoTime T n (i + 1)) ω - N (uniformItoTime T n i) ω) ^ 2) =ᵐ[P]
      fun ω => ∑ i ∈ Finset.range (n + 1),
        (M (uniformItoTime T n (i + 1)) ω - M (uniformItoTime T n i) ω) ^ 2 := by
    filter_upwards [ae_all_iff.mpr (fun i : ℕ => hNM (uniformItoTime T n i))] with ω hω
    apply Finset.sum_congr rfl
    intro i _
    rw [hω (i + 1), hω i]
  exact TendstoInMeasure.congr heq ae_eq_rfl (hNQ T).2

set_option backward.isDefEq.respectTransparency false in
lemma bounded_ito_quadratic_comparison_of_terminal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (K : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted ℱ K)
    (hp : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (C : ℝ≥0)
    (hb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ)) (M : ℝ≥0 → Ω → ℝ)
    (hMI : ∀ T, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand K T ∧
        M T =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H) (T : ℝ≥0) :
    Tendsto (fun n => ∫ ω, ∑ i ∈ Finset.range (n + 1),
      |(M (uniformItoTime T n (i + 1)) ω - M (uniformItoTime T n i) ω) ^ 2 -
        (K (uniformItoTime T n i) ω *
          (B (uniformItoTime T n (i + 1)) ω - B (uniformItoTime T n i) ω)) ^ 2| ∂P)
      atTop (nhds 0) := by
  obtain ⟨N, _, _, _, _, hNI, hNQ⟩ := exists_bounded_ito_quadratic_variation hB ℱ hBa hind K ha hp C hb
  have hNM (s) : N s =ᵐ[P] M s := by
    obtain ⟨G, hG, hNG⟩ := hNI s
    obtain ⟨H, hH, hMH⟩ := hMI s
    have he : G = H := Subtype.ext (Lp.ext (hG.trans hH.symm))
    rw [he] at hNG
    exact hNG.trans hMH.symm
  have heq (n) :
      (∫ ω, ∑ i ∈ Finset.range (n + 1),
        |(M (uniformItoTime T n (i + 1)) ω - M (uniformItoTime T n i) ω) ^ 2 -
          (K (uniformItoTime T n i) ω *
            (B (uniformItoTime T n (i + 1)) ω - B (uniformItoTime T n i) ω)) ^ 2| ∂P) =
      ∫ ω, ∑ i ∈ Finset.range (n + 1),
        |(N (uniformItoTime T n (i + 1)) ω - N (uniformItoTime T n i) ω) ^ 2 -
          (K (uniformItoTime T n i) ω *
            (B (uniformItoTime T n (i + 1)) ω - B (uniformItoTime T n i) ω)) ^ 2| ∂P := by
    symm
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr (fun i : ℕ => hNM (uniformItoTime T n i))] with ω hω
    apply Finset.sum_congr rfl
    intro i _
    rw [hω (i + 1), hω i]
  simpa only [heq] using (hNQ T).1

end LaguerreGeneral.Internal
