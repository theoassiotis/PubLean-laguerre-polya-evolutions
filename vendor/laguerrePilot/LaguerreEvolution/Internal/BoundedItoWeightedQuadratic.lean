module

public import LaguerreEvolution.Internal.BoundedItoQuadraticVariation
import Mathlib.Tactic

/-! Actual bounded continuous predictable weights in the quadratic sums of an
actual bounded stochastic integral. All comparison and Riemann limits are produced. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma bounded_ito_weighted_quadratic_tendsto {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (L K : ℝ≥0 → Ω → ℝ) (haL : StronglyAdapted ℱ L) (haK : StronglyAdapted ℱ K)
    (hpL : ∀ᵐ ω ∂P, Continuous (fun t => L t ω))
    (hpK : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (C D T : ℝ≥0)
    (hbL : ∀ᵐ ω ∂P, ∀ t, ‖L t ω‖ ≤ (C : ℝ))
    (hbK : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (D : ℝ))
    (M : ℝ≥0 → Ω → ℝ)
    (hMI : ∀ S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand K S ∧
        M S =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H) :
    TendstoInMeasure P (fun n ω => ∑ i ∈ Finset.range (n + 1), L (uniformItoTime T n i) ω *
      (M (uniformItoTime T n (i + 1)) ω - M (uniformItoTime T n i) ω) ^ 2) atTop
      (fun ω => ∫ s in Ioc (0 : ℝ) (T : ℝ), L s.toNNReal ω * K s.toNNReal ω ^ 2) := by
  let a := fun n i ω => M (uniformItoTime T n (i + 1)) ω - M (uniformItoTime T n i) ω
  let b := fun n i ω => K (uniformItoTime T n i) ω *
    (B (uniformItoTime T n (i + 1)) ω - B (uniformItoTime T n i) ω)
  let l := fun n i => L (uniformItoTime T n i)
  let Q := fun n ω => ∑ i ∈ Finset.range (n + 1), l n i ω * a n i ω ^ 2
  let Qb := fun n ω => ∑ i ∈ Finset.range (n + 1), l n i ω * b n i ω ^ 2
  let E := fun n ω => Q n ω - Qb n ω
  have hM2 (s : ℝ≥0) : MemLp (M s) 2 P := by
    obtain ⟨H, _, hMH⟩ := hMI s
    exact (Lp.memLp (itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H)).ae_eq hMH.symm
  have ha (n i) : MemLp (a n i) 2 P := (hM2 _).sub (hM2 _)
  have hb (n i) : MemLp (b n i) 2 P := predictable_brownian_step_memLp_two hB.toIsPreBrownianReal ℱ
    _ _ _ (haK _) (boundedAdapted_memLp_two ℱ K haK D hbK _)
    (hind _ _ (uniformItoTime_mono T n i.le_succ))
  have hlm (n i) : AEStronglyMeasurable (l n i) P := ((haL _).mono (ℱ.le _)).aestronglyMeasurable
  have hlb (n i) : ∀ᵐ ω ∂P, ‖l n i ω‖ ≤ (C : ℝ) := hbL.mono fun _ h => h _
  have hQInt (n) : Integrable (Q n) P :=
    integrable_finsetSum _ (fun i _ => (ha n i).integrable_sq.bdd_mul (hlm n i) (hlb n i))
  have hQbInt (n) : Integrable (Qb n) P :=
    integrable_finsetSum _ (fun i _ => (hb n i).integrable_sq.bdd_mul (hlm n i) (hlb n i))
  have hEInt (n) : Integrable (E n) P := (hQInt n).sub (hQbInt n)
  have hAbs := bounded_ito_quadratic_comparison_of_terminal hB ℱ hBa hind K haK hpK D hbK M hMI T
  have hEAbs : Tendsto (fun n => ∫ ω, |E n ω| ∂P) atTop (nhds 0) := by
    have hlim : Tendsto (fun n => (C : ℝ) * ∫ ω, ∑ i ∈ Finset.range (n + 1),
        |a n i ω ^ 2 - b n i ω ^ 2| ∂P) atTop (nhds 0) := by
      simpa only [mul_zero] using hAbs.const_mul (C : ℝ)
    apply squeeze_zero (fun _ => integral_nonneg (fun _ => abs_nonneg _)) _ hlim
    intro n
    rw [← integral_const_mul]
    apply integral_mono_ae (by simpa only [Real.norm_eq_abs] using (hEInt n).norm)
      ((finite_quadratic_difference_integrable (a n) (b n) (ha n) (hb n) (n + 1)).const_mul (C : ℝ))
    filter_upwards [hbL] with ω hL
    change |(∑ i ∈ Finset.range (n + 1), l n i ω * a n i ω ^ 2) -
      ∑ i ∈ Finset.range (n + 1), l n i ω * b n i ω ^ 2| ≤ _
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    calc
      _ ≤ ∑ i ∈ Finset.range (n + 1), |l n i ω * a n i ω ^ 2 - l n i ω * b n i ω ^ 2| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        rw [← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_right (hL (uniformItoTime T n i)) (abs_nonneg _)
  have hEConv : TendstoInMeasure P E atTop (fun _ => 0) :=
    real_tendstoInMeasure_of_mean_abs_tendsto E (fun _ => 0)
      (fun n => by simpa only [sub_zero] using hEInt n) (by simpa only [sub_zero] using hEAbs)
  let ρ : ℝ≥0 → Ω → ℝ := fun s ω => L s ω * K s ω ^ 2
  have hρa : StronglyAdapted ℱ ρ := fun s => (haL s).mul ((haK s).pow 2)
  have hρp : ∀ᵐ ω ∂P, Continuous (fun s => ρ s ω) := by
    filter_upwards [hpL, hpK] with ω hL hK
    exact hL.mul (hK.pow 2)
  have hρb : ∀ᵐ ω ∂P, ∀ s, ‖ρ s ω‖ ≤ ((C * D ^ 2 : ℝ≥0) : ℝ) := by
    filter_upwards [hbL, hbK] with ω hL hK
    intro s
    change ‖L s ω * K s ω ^ 2‖ ≤ (C : ℝ) * (D : ℝ) ^ 2
    rw [norm_mul, norm_pow]
    exact mul_le_mul (hL s) (pow_le_pow_left₀ (norm_nonneg _) (hK s) 2) (sq_nonneg _) C.coe_nonneg
  let W := fun n => weightedCenteredQuadraticSum B (uniformItoTime T n)
    (fun i => ρ (uniformItoTime T n i)) (n + 1)
  let V := fun n => uniformTimeWeightSum ρ T n
  let J := fun ω => ∫ s in Ioc (0 : ℝ) (T : ℝ), ρ s.toNNReal ω
  have hWConv : TendstoInMeasure P W atTop (fun _ => 0) := by
    apply real_tendstoInMeasure_of_mean_square_tendsto W (fun _ => 0)
    · intro n
      simpa only [sub_zero] using weightedCenteredQuadraticSum_memLp_two hB.toIsPreBrownianReal ℱ hind
        (uniformItoTime T n) (uniformItoTime_mono T n) (fun i => ρ (uniformItoTime T n i))
        (fun _ => hρa _) (fun _ => boundedAdapted_memLp_two ℱ ρ hρa (C * D ^ 2) hρb _) (n + 1)
    · simpa only [sub_zero] using brownian_uniform_weighted_quadratic_mean_square_tendsto
        hB.toIsPreBrownianReal ℱ hBa hind T (fun n i => ρ (uniformItoTime T n i)) (fun _ _ => hρa _)
        ((C * D ^ 2 : ℝ≥0) : ℝ) (C * D ^ 2).coe_nonneg
        (fun n i => hρb.mono fun _ h => h (uniformItoTime T n i))
  have hV : ∀ᵐ ω ∂P, Tendsto (fun n => V n ω) atTop (nhds (J ω)) :=
    uniformTimeWeightSum_tendsto_ae ρ T hρp
  have hWV (n : ℕ) (ω : Ω) : W n ω + V n ω = Qb n ω := by
    have h := congrFun (weightedCenteredQuadraticSum_eq_error (B := B) (uniformItoTime T n)
      (fun i => ρ (uniformItoTime T n i)) (n + 1)) ω
    have hpow : (∑ i ∈ Finset.range (n + 1), ρ (uniformItoTime T n i) ω *
        (B (uniformItoTime T n (i + 1)) ω - B (uniformItoTime T n i) ω) ^ 2) = Qb n ω := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [ρ, b, l]
      ring
    change W n ω = _ - V n ω at h
    rw [hpow] at h
    linarith only [h]
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (hQInt n).aestronglyMeasurable)).mpr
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

end LaguerreGeneral.Internal
