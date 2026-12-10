module

public import LaguerreEvolution.Internal.L2MartingaleMesh
public import LaguerreEvolution.Internal.ContinuousBoundedBrownianItoFormula
import Mathlib.Tactic

/-! Actual uniform-mesh increment approximation for the constructed bounded Itô integral. -/

public section

open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma simpleItoProcess_at_mesh {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (t : ℕ → ℝ≥0)
    (ht : Monotone t) (ξ : ℕ → Ω → ℝ) (N k : ℕ) (hk : k ≤ N) :
    simpleItoProcess B t ξ N (t k) = simpleItoSum B t ξ k := by
  funext ω
  change (∑ i ∈ Finset.range N, ξ i ω * (B (min (t k) (t (i + 1))) ω - B (min (t k) (t i)) ω)) = _
  calc
    _ = ∑ i ∈ Finset.range k, ξ i ω * (B (min (t k) (t (i + 1))) ω - B (min (t k) (t i)) ω) := by
      symm
      apply Finset.sum_subset (Finset.range_mono hk)
      intro i _ hik
      have hki : k ≤ i := by simpa only [Finset.mem_range, not_lt] using hik
      rw [min_eq_left (ht (hki.trans i.le_succ)), min_eq_left (ht hki), sub_self, mul_zero]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      have hik := Finset.mem_range.mp hi
      rw [min_eq_right (ht (Nat.succ_le_of_lt hik)), min_eq_right (ht hik.le)]

lemma simpleItoProcess_mesh_increment {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (t : ℕ → ℝ≥0)
    (ht : Monotone t) (ξ : ℕ → Ω → ℝ) (N i : ℕ) (hi : i < N) :
    (fun ω => simpleItoProcess B t ξ N (t (i + 1)) ω - simpleItoProcess B t ξ N (t i) ω) =
      fun ω => ξ i ω * (B (t (i + 1)) ω - B (t i) ω) := by
  funext ω
  rw [simpleItoProcess_at_mesh B t ht ξ N (i + 1) (Nat.succ_le_of_lt hi),
    simpleItoProcess_at_mesh B t ht ξ N i hi.le, simpleItoSum_succ]
  ring

lemma ito_terminal_cutoff_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (K : ℝ≥0 → Ω → ℝ) (H : predictableL2Closure ℱ P)
    (hH : (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand K 0) :
    itoTerminalIsometry hB ℱ hBa hind H =ᵐ[P] 0 := by
  have hz : horizonIntegrand K 0 = 0 := by
    funext z
    simp only [horizonIntegrand, itoTimeWindow, NNReal.coe_zero, Ioc_self,
      preimage_empty, indicator_empty, Pi.zero_apply]
  rw [hz] at hH
  have he : H = 0 := Subtype.ext (Lp.ext (hH.trans
    (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := volume.prod P)).symm))
  rw [he, map_zero]
  exact Lp.coeFn_zero ℝ 2 P

set_option backward.isDefEq.respectTransparency false in
lemma exists_bounded_ito_uniform_increment_approximation {Ω : Type*} {mΩ : MeasurableSpace Ω}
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
        ∀ T, Tendsto (fun n => ∫ ω, ∑ i ∈ Finset.range (n + 1),
          ((M (uniformItoTime T n (i + 1)) ω - M (uniformItoTime T n i) ω) -
            K (uniformItoTime T n i) ω *
              (B (uniformItoTime T n (i + 1)) ω - B (uniformItoTime T n i) ω)) ^ 2 ∂P)
          atTop (nhds 0) := by
  obtain ⟨M, hMa, hMm, hMc, hM2, hMI⟩ := exists_global_bounded_ito_terminal hB ℱ hBa hind K ha hp C hb
  have hM0 : M 0 =ᵐ[P] 0 := by
    obtain ⟨G, hG, hMG⟩ := hMI 0
    exact hMG.trans (ito_terminal_cutoff_zero hB.toIsPreBrownianReal ℱ hBa hind K G hG)
  refine ⟨M, hMa, hMm, hMc, hM2, hMI, ?_⟩
  intro T
  let HT := continuousAdaptedInput ℱ K ha hp C T hb
  have hMT : M T =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind HT := by
    obtain ⟨G, hG, hMG⟩ := hMI T
    have he : G = HT := Subtype.ext (Lp.ext (hG.trans
      (continuousAdaptedInput_coeFn ℱ K ha hp C T hb).symm))
    rwa [he] at hMG
  let ξ := fun n i => K (uniformItoTime T n i)
  let F := fun n => simpleItoProcess B (uniformItoTime T n) (ξ n) (n + 1)
  have hξ (n i) : StronglyMeasurable[ℱ (uniformItoTime T n i)] (ξ n i) := ha _
  have hξ2 (n i) : MemLp (ξ n i) 2 P := boundedAdapted_memLp_two ℱ K ha C hb _
  have hFm (n) : Martingale (F n) ℱ P := simpleItoProcess_martingale hB.toIsPreBrownianReal ℱ hBa
    (uniformItoTime T n) (uniformItoTime_mono T n) (ξ n) (hξ n) (hξ2 n) hind (n + 1)
  have hF2 (n r) : MemLp (F n r) 2 P := simpleItoProcess_memLp_two hB.toIsPreBrownianReal ℱ
    (uniformItoTime T n) (uniformItoTime_mono T n) (ξ n) (hξ n) (hξ2 n) hind (n + 1) r
  have heq (n : ℕ) :
      (∫ ω, ∑ i ∈ Finset.range (n + 1),
        ((M (uniformItoTime T n (i + 1)) ω - M (uniformItoTime T n i) ω) -
          K (uniformItoTime T n i) ω *
            (B (uniformItoTime T n (i + 1)) ω - B (uniformItoTime T n i) ω)) ^ 2 ∂P) =
      ∫ ω, (simpleItoSum B (uniformItoTime T n) (ξ n) (n + 1) ω -
        itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind HT ω) ^ 2 ∂P := by
    have hD0 : (M - F n) (uniformItoTime T n 0) =ᵐ[P] 0 := by
      simpa only [uniformItoTime_zero, Pi.sub_apply, F, simpleItoProcess_zero_time,
        Pi.zero_apply, sub_zero] using hM0
    have hDE := l2Martingale_mesh_energy_zero_initial ℱ (M - F n) (hMm.sub (hFm n))
      (fun r => (hM2 r).sub (hF2 n r)) (uniformItoTime T n) (uniformItoTime_mono T n) (n + 1) hD0
    have hFT : F n T = simpleItoSum B (uniformItoTime T n) (ξ n) (n + 1) :=
      simpleItoProcess_terminal B (uniformItoTime T n) (uniformItoTime_mono T n) (ξ n) (n + 1) T
        (by rw [uniformItoTime_last])
    calc
      _ = ∫ ω, ∑ i ∈ Finset.range (n + 1),
          ((M - F n) (uniformItoTime T n (i + 1)) ω - (M - F n) (uniformItoTime T n i) ω) ^ 2 ∂P := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun ω => by
          apply Finset.sum_congr rfl
          intro i hi
          have hs := congrFun (simpleItoProcess_mesh_increment B (uniformItoTime T n)
            (uniformItoTime_mono T n) (ξ n) (n + 1) i (Finset.mem_range.mp hi)) ω
          change F n (uniformItoTime T n (i + 1)) ω - F n (uniformItoTime T n i) ω = _ at hs
          change ((M _ ω - M _ ω) - ξ n i ω * (B _ ω - B _ ω)) ^ 2 =
            ((M _ ω - F n _ ω) - (M _ ω - F n _ ω)) ^ 2
          rw [← hs]
          ring
      _ = ∫ ω, (M - F n) (uniformItoTime T n (n + 1)) ω ^ 2 ∂P := hDE
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hMT] with ω hω
        simp only [uniformItoTime_last, Pi.sub_apply]
        rw [hFT, hω]
        ring
  simpa only [heq] using continuousAdapted_uniformItoSum_mean_square_tendsto
    hB.toIsPreBrownianReal ℱ hBa hind K ha hp C T hb

end LaguerreGeneral.Internal
