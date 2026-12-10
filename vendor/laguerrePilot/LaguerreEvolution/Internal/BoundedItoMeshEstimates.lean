module

public import LaguerreEvolution.Internal.ItoQuadraticEnergy
import Mathlib.Tactic

/-! Actual mesh-energy and increment-approximation producers for any raw
version carrying the literal bounded-integral marginal characterization. -/

public section

open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma bounded_ito_uniform_mesh_estimates_of_terminal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (C : ℝ≥0)
    (hKb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ)) (M : ℝ≥0 → Ω → ℝ)
    (hMI : ∀ S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand K S ∧
        M S =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H) (T : ℝ≥0) :
    (∀ n, (∫ ω, ∑ i ∈ Finset.range (n + 1),
      (M (uniformItoTime T n (i + 1)) ω - M (uniformItoTime T n i) ω) ^ 2 ∂P) ≤
        (C : ℝ) ^ 2 * (T : ℝ)) ∧
    Tendsto (fun n => ∫ ω, ∑ i ∈ Finset.range (n + 1),
      ((M (uniformItoTime T n (i + 1)) ω - M (uniformItoTime T n i) ω) -
        K (uniformItoTime T n i) ω *
          (B (uniformItoTime T n (i + 1)) ω - B (uniformItoTime T n i) ω)) ^ 2 ∂P)
      atTop (nhds 0) := by
  obtain ⟨N, _, hNm, _, hN2, hNI, hApprox⟩ :=
    exists_bounded_ito_uniform_increment_approximation hB ℱ hBa hind K hKa hKc C hKb
  have hNM (s : ℝ≥0) : N s =ᵐ[P] M s := by
    obtain ⟨G, hG, hNG⟩ := hNI s
    obtain ⟨H, hH, hMH⟩ := hMI s
    have he : G = H := Subtype.ext (Lp.ext (hG.trans hH.symm))
    rw [he] at hNG
    exact hNG.trans hMH.symm
  have hnodes (n : ℕ) : ∀ᵐ ω ∂P, ∀ i : ℕ,
      N (uniformItoTime T n i) ω = M (uniformItoTime T n i) ω :=
    ae_all_iff.mpr (fun i => hNM (uniformItoTime T n i))
  constructor
  · intro n
    obtain ⟨H, hH, hNH⟩ := hNI T
    have hcap : (∫ ω, N T ω ^ 2 ∂P) ≤ (C : ℝ) ^ 2 * (T : ℝ) := by
      calc
        _ = ∫ ω, itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H ω ^ 2 ∂P := by
          apply integral_congr_ae
          filter_upwards [hNH] with ω hω
          exact congrArg (fun x : ℝ => x ^ 2) hω
        _ ≤ _ := bounded_cutoff_terminal_energy_le hB.toIsPreBrownianReal ℱ hBa hind K C T hKb H hH
    have henergy := l2Martingale_mesh_energy ℱ N hNm hN2 (uniformItoTime T n)
      (uniformItoTime_mono T n) (n + 1)
    simp only [uniformItoTime_last, uniformItoTime_zero] at henergy
    calc
      _ = ∫ ω, ∑ i ∈ Finset.range (n + 1),
          (N (uniformItoTime T n (i + 1)) ω - N (uniformItoTime T n i) ω) ^ 2 ∂P := by
        apply integral_congr_ae
        filter_upwards [hnodes n] with ω hω
        exact Finset.sum_congr rfl (fun i _ => by rw [hω (i + 1), hω i])
      _ = (∫ ω, N T ω ^ 2 ∂P) - ∫ ω, N 0 ω ^ 2 ∂P := henergy
      _ ≤ ∫ ω, N T ω ^ 2 ∂P := sub_le_self _ (integral_nonneg (fun _ => sq_nonneg _))
      _ ≤ _ := hcap
  · have heq (n : ℕ) :
        (∫ ω, ∑ i ∈ Finset.range (n + 1),
          ((M (uniformItoTime T n (i + 1)) ω - M (uniformItoTime T n i) ω) -
            K (uniformItoTime T n i) ω *
              (B (uniformItoTime T n (i + 1)) ω - B (uniformItoTime T n i) ω)) ^ 2 ∂P) =
        ∫ ω, ∑ i ∈ Finset.range (n + 1),
          ((N (uniformItoTime T n (i + 1)) ω - N (uniformItoTime T n i) ω) -
            K (uniformItoTime T n i) ω *
              (B (uniformItoTime T n (i + 1)) ω - B (uniformItoTime T n i) ω)) ^ 2 ∂P := by
      apply integral_congr_ae
      filter_upwards [hnodes n] with ω hω
      exact Finset.sum_congr rfl (fun i _ => by rw [hω (i + 1), hω i])
    simpa only [heq] using hApprox T

set_option backward.isDefEq.respectTransparency false in
lemma predictable_brownian_mesh_energy_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K) (C : ℝ≥0)
    (hKb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ)) (t : ℕ → ℝ≥0)
    (ht : Monotone t) (N : ℕ) :
    (∫ ω, ∑ i ∈ Finset.range N,
      (K (t i) ω * (B (t (i + 1)) ω - B (t i) ω)) ^ 2 ∂P) ≤
        (C : ℝ) ^ 2 * ((t N : ℝ) - t 0) := by
  have hK2 (s) := boundedAdapted_memLp_two ℱ K hKa C hKb s
  have hstep (i) : MemLp (fun ω => K (t i) ω * (B (t (i + 1)) ω - B (t i) ω)) 2 P :=
    predictable_brownian_step_memLp_two hB ℱ _ _ _ (hKa _) (hK2 _) (hind _ _ (ht i.le_succ))
  rw [integral_finsetSum _ (fun i _ => (hstep i).integrable_sq)]
  simp_rw [predictable_brownian_step_isometry hB ℱ _ _ (ht (Nat.le_succ _))
    (K _) (hKa _) (hK2 _) (hind _ _ (ht (Nat.le_succ _)))]
  calc
    _ ≤ ∑ i ∈ Finset.range N, ((t (i + 1) : ℝ) - t i) * (C : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left
        (integral_sq_le_of_ae_bound (hK2 _) C C.coe_nonneg (hKb.mono fun _ h => h _))
        (sub_nonneg.mpr (show (t i : ℝ) ≤ t (i + 1) from ht i.le_succ))
    _ = _ := by rw [← Finset.sum_mul, Finset.sum_range_sub (fun i => (t i : ℝ)) N, mul_comm]

end LaguerreGeneral.Internal
