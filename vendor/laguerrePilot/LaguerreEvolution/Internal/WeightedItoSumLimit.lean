module

public import LaguerreEvolution.Internal.BoundedItoPullout
public import LaguerreEvolution.Internal.ContinuousAdaptedDensity
public import LaguerreEvolution.Internal.DeterministicItoLocalization
public import LaguerreEvolution.Internal.RealL2DominatedConvergence
public import LaguerreEvolution.Internal.BrownianTaylorRemainderLimit
import Mathlib.Tactic

/-! Actual first-order sums against a completed stochastic integral converge
to the completed Brownian integral of the product integrand. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

namespace LaguerreGeneral.Internal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

noncomputable def weightedItoStepInput (ℱ : Filtration ℝ≥0 mΩ)
    (L : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted ℱ L) (C T : ℝ≥0)
    (hb : ∀ᵐ ω ∂P, ∀ t, ‖L t ω‖ ≤ (C : ℝ)) (n : ℕ) (H : predictableL2Closure ℱ P) :
    predictableL2Closure ℱ P :=
  ∑ i ∈ Finset.range (n + 1), predictableL2Multiply ℱ
    (uniformItoTime T n i) (uniformItoTime T n (i + 1)) (L (uniformItoTime T n i)) (ha _) C
    (hb.mono fun _ h => h _) H

lemma weightedItoStepInput_coeFn (ℱ : Filtration ℝ≥0 mΩ)
    (L : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted ℱ L) (C T : ℝ≥0)
    (hb : ∀ᵐ ω ∂P, ∀ t, ‖L t ω‖ ≤ (C : ℝ)) (n : ℕ) (H : predictableL2Closure ℱ P) :
    ((weightedItoStepInput ℱ L ha C T hb n H).val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
      fun z => predictableStepFunction L T n z * H.val z := by
  classical
  let Q := fun i => predictableL2Multiply ℱ (uniformItoTime T n i)
    (uniformItoTime T n (i + 1)) (L (uniformItoTime T n i)) (ha _) C
    (hb.mono fun _ h => h _) H
  have hsum : (weightedItoStepInput ℱ L ha C T hb n H).val =
      ∑ i ∈ Finset.range (n + 1), (Q i).val := by
    simp only [weightedItoStepInput, Q, Submodule.coe_sum]
  rw [hsum]
  filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range (n + 1)) (fun i => (Q i).val),
    ae_all_iff.mpr (fun i => predictableL2Multiply_coeFn ℱ (uniformItoTime T n i)
      (uniformItoTime T n (i + 1)) (L (uniformItoTime T n i)) (ha _) C
      (hb.mono fun _ h => h _) H)] with z hsum hmul
  rw [hsum]
  change (∑ i ∈ Finset.range (n + 1), (Q i).val z) = _
  simp only [Q, hmul, predictableStepFunction, predictableWindowMultiplier, Finset.sum_mul]

set_option backward.isDefEq.respectTransparency false in
lemma weightedItoStepInput_terminal_coeFn {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (L : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted ℱ L) (C T : ℝ≥0)
    (hb : ∀ᵐ ω ∂P, ∀ t, ‖L t ω‖ ≤ (C : ℝ)) (n : ℕ) (H : predictableL2Closure ℱ P) :
    (itoTerminalIsometry hB ℱ hBa hind (weightedItoStepInput ℱ L ha C T hb n H) : Ω → ℝ) =ᵐ[P]
      fun ω => ∑ i ∈ Finset.range (n + 1), L (uniformItoTime T n i) ω *
        (itoL2Value hB ℱ hBa hind (uniformItoTime T n (i + 1)) H ω -
          itoL2Value hB ℱ hBa hind (uniformItoTime T n i) H ω) := by
  classical
  simp only [weightedItoStepInput, map_sum]
  filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range (n + 1)) (fun i => itoTerminalIsometry hB ℱ hBa hind
      (predictableL2Multiply ℱ (uniformItoTime T n i) (uniformItoTime T n (i + 1))
        (L (uniformItoTime T n i)) (ha _) C (hb.mono fun _ h => h _) H)),
    ae_all_iff.mpr (fun i => itoTerminalIsometry_bounded_pullout_coeFn hB ℱ hBa hind
      (uniformItoTime T n i) (uniformItoTime T n (i + 1)) (uniformItoTime_mono T n i.le_succ)
      (L (uniformItoTime T n i)) (ha _) C (hb.mono fun _ h => h _) H)] with ω hsum hmul
  rw [hsum]
  simp only [hmul]

lemma weightedItoStepInput_tendsto (ℱ : Filtration ℝ≥0 mΩ)
    (L K : ℝ≥0 → Ω → ℝ) (haL : StronglyAdapted ℱ L) (haK : StronglyAdapted ℱ K)
    (hpL : ∀ᵐ ω ∂P, Continuous (fun t => L t ω))
    (hpK : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (C D T : ℝ≥0)
    (hbL : ∀ᵐ ω ∂P, ∀ t, ‖L t ω‖ ≤ (C : ℝ))
    (hbK : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (D : ℝ))
    (H G : predictableL2Closure ℱ P)
    (hH : (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand K T)
    (hG : (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => L t ω * K t ω) T) :
    Tendsto (fun n => weightedItoStepInput ℱ L haL C T hbL n H) atTop (nhds G) := by
  let F := fun n z => predictableStepFunction L T n z * horizonIntegrand K T z
  have hf (n) : MemLp (F n) 2 (volume.prod P) := by
    apply bounded_mul_memLp_two (predictableStepFunction L T n)
      (predictableStepFunction_memLp_two ℱ L haL (boundedAdapted_memLp_two ℱ L haL C hbL) T n).aestronglyMeasurable C
      ?_ (horizonIntegrand_memLp_two ℱ K haK hpK D T hbK)
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := volume) (ν := P)).ae hbL] with z hz
    have h := predictableStepFunction_bound L T C n z hz
    exact h.trans (by
      by_cases hw : z ∈ itoTimeWindow T
      · simp only [indicator_of_mem hw, le_rfl]
      · simp only [indicator_of_notMem hw, NNReal.coe_nonneg])
  have hdom (n) : ∀ᵐ z ∂volume.prod P,
      ‖F n z‖ ≤ ‖(itoTimeWindow T).indicator (fun _ => ((C * D : ℝ≥0) : ℝ)) z‖ := by
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := volume) (ν := P)).ae hbL,
      (Measure.quasiMeasurePreserving_snd (μ := volume) (ν := P)).ae hbK] with z hL hK
    have hs := predictableStepFunction_bound L T C n z hL
    by_cases hz : z ∈ itoTimeWindow T
    · simp only [indicator_of_mem hz] at hs
      simp only [F, horizonIntegrand, indicator_of_mem hz, NNReal.coe_mul]
      rw [Real.norm_of_nonneg (mul_nonneg C.coe_nonneg D.coe_nonneg), norm_mul]
      exact mul_le_mul hs (hK z.1.toNNReal) (norm_nonneg _) C.coe_nonneg
    · simp only [F, horizonIntegrand, indicator_of_notMem hz, mul_zero, norm_zero, le_rfl]
  have hlim : ∀ᵐ z ∂volume.prod P, Tendsto (fun n => F n z) atTop
      (nhds (horizonIntegrand (fun t ω => L t ω * K t ω) T z)) := by
    filter_upwards [predictableStepFunction_tendsto_ae L T hpL] with z hz
    have h := hz.mul_const (horizonIntegrand K T z)
    convert h using 1
    by_cases hw : z ∈ itoTimeWindow T <;> simp [horizonIntegrand, hw]
  obtain ⟨hg, hconv⟩ := realL2_dominated_limit F (horizonIntegrand (fun t ω => L t ω * K t ω) T)
    ((itoTimeWindow T).indicator (fun _ => ((C * D : ℝ≥0) : ℝ))) hf (horizonBound_memLp_two T (C * D))
    hdom hlim
  have hGclass : hg.toLp (horizonIntegrand (fun t ω => L t ω * K t ω) T) = G.val :=
    Lp.ext (hg.coeFn_toLp.trans hG.symm)
  rw [hGclass] at hconv
  have hclasses (n) : (hf n).toLp (F n) = (weightedItoStepInput ℱ L haL C T hbL n H).val := by
    apply Lp.ext
    filter_upwards [(hf n).coeFn_toLp, weightedItoStepInput_coeFn ℱ L haL C T hbL n H, hH]
      with z hfz hstep hHz
    rw [hfz, hstep, hHz]
  simp only [hclasses] at hconv
  exact tendsto_subtype_rng.mpr hconv

set_option backward.isDefEq.respectTransparency false in
lemma itoL2Value_of_terminal_cutoff {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (K M : ℝ≥0 → Ω → ℝ)
    (hMI : ∀ S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand K S ∧
        M S =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind H)
    (T t : ℝ≥0) (ht : t ≤ T) (H : predictableL2Closure ℱ P)
    (hH : (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand K T) :
    (itoL2Value hB ℱ hBa hind t H : Ω → ℝ) =ᵐ[P] M t := by
  obtain ⟨G, hG, hMG⟩ := hMI t
  have he : G = predictableL2Truncate ℱ P t H := by
    apply predictableL2Truncate_eq_of_cutoff
    filter_upwards [hH, hG] with z hHz hGz
    rw [hGz]
    by_cases hz : z ∈ itoTimeWindow t
    · have hzT : z ∈ itoTimeWindow T := ⟨hz.1, hz.2.trans ht⟩
      simp only [indicator_of_mem hz, hHz, horizonIntegrand, indicator_of_mem hzT]
    · simp only [horizonIntegrand, indicator_of_notMem hz]
  rw [he] at hMG
  exact hMG.symm

set_option backward.isDefEq.respectTransparency false in
lemma weightedItoSum_memLp_two {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (L K M : ℝ≥0 → Ω → ℝ) (haL : StronglyAdapted ℱ L) (C T : ℝ≥0)
    (hbL : ∀ᵐ ω ∂P, ∀ t, ‖L t ω‖ ≤ (C : ℝ))
    (hMI : ∀ S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand K S ∧
        M S =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind H) (n : ℕ) :
    MemLp (fun ω => ∑ i ∈ Finset.range (n + 1), L (uniformItoTime T n i) ω *
      (M (uniformItoTime T n (i + 1)) ω - M (uniformItoTime T n i) ω)) 2 P := by
  have hM2 (t : ℝ≥0) : MemLp (M t) 2 P := by
    obtain ⟨H, _, hMH⟩ := hMI t
    exact (Lp.memLp (itoTerminalIsometry hB ℱ hBa hind H)).ae_eq hMH.symm
  apply memLp_finsetSum
  intro i _
  exact bounded_mul_memLp_two (L (uniformItoTime T n i))
    ((haL _).mono (ℱ.le _)).aestronglyMeasurable C (hbL.mono fun _ h => h _)
    ((hM2 _).sub (hM2 _))

set_option backward.isDefEq.respectTransparency false in
lemma weightedItoSum_mean_square_tendsto {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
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
        M S =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind H) :
    ∃ G : predictableL2Closure ℱ P,
      (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => L t ω * K t ω) T ∧
        Tendsto (fun n => ∫ ω,
          ((∑ i ∈ Finset.range (n + 1), L (uniformItoTime T n i) ω *
            (M (uniformItoTime T n (i + 1)) ω - M (uniformItoTime T n i) ω)) -
              itoTerminalIsometry hB ℱ hBa hind G ω) ^ 2 ∂P) atTop (nhds 0) := by
  have haLK : StronglyAdapted ℱ (fun t ω => L t ω * K t ω) := fun t => (haL t).mul (haK t)
  have hpLK : ∀ᵐ ω ∂P, Continuous (fun t => L t ω * K t ω) := by
    filter_upwards [hpL, hpK] with ω hL hK
    exact hL.mul hK
  have hbLK : ∀ᵐ ω ∂P, ∀ t, ‖L t ω * K t ω‖ ≤ ((C * D : ℝ≥0) : ℝ) := by
    filter_upwards [hbL, hbK] with ω hL hK
    intro t
    simpa only [norm_mul, NNReal.coe_mul] using
      mul_le_mul (hL t) (hK t) (norm_nonneg _) C.coe_nonneg
  let G := continuousAdaptedInput ℱ (fun t ω => L t ω * K t ω) haLK hpLK (C * D) T hbLK
  have hG := continuousAdaptedInput_coeFn ℱ (fun t ω => L t ω * K t ω) haLK hpLK (C * D) T hbLK
  obtain ⟨H, hH, _⟩ := hMI T
  let S := fun n => itoTerminalIsometry hB ℱ hBa hind (weightedItoStepInput ℱ L haL C T hbL n H)
  let I := itoTerminalIsometry hB ℱ hBa hind G
  have hconv : Tendsto S atTop (nhds I) := itoTerminalIsometry_tendsto hB ℱ hBa hind atTop _ _
    (weightedItoStepInput_tendsto ℱ L K haL haK hpL hpK C D T hbL hbK H G hH hG)
  have hraw (n) : (S n : Ω → ℝ) =ᵐ[P] fun ω => ∑ i ∈ Finset.range (n + 1),
      L (uniformItoTime T n i) ω * (M (uniformItoTime T n (i + 1)) ω - M (uniformItoTime T n i) ω) := by
    filter_upwards [weightedItoStepInput_terminal_coeFn hB ℱ hBa hind L haL C T hbL n H,
      ae_all_iff.mpr (fun i : Fin (n + 2) => itoL2Value_of_terminal_cutoff hB ℱ hBa hind K M hMI
        T (uniformItoTime T n i) (uniformItoTime_le T n i (by omega)) H hH)] with ω hS hnodes
    rw [hS]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i < n + 1 := Finset.mem_range.mp hi
    rw [hnodes ⟨i + 1, by omega⟩, hnodes ⟨i, by omega⟩]
  refine ⟨G, hG, ?_⟩
  have heq (n) : (∫ ω,
      ((∑ i ∈ Finset.range (n + 1), L (uniformItoTime T n i) ω *
        (M (uniformItoTime T n (i + 1)) ω - M (uniformItoTime T n i) ω)) - I ω) ^ 2 ∂P) =
      ‖S n - I‖ ^ 2 := by
    rw [realL2_norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (S n) I, hraw n] with ω hsub hS
    simp only [Pi.sub_apply] at hsub
    rw [hsub, hS]
  change Tendsto (fun n => ∫ ω,
    ((∑ i ∈ Finset.range (n + 1), L (uniformItoTime T n i) ω *
      (M (uniformItoTime T n (i + 1)) ω - M (uniformItoTime T n i) ω)) - I ω) ^ 2 ∂P)
    atTop (nhds 0)
  simp only [heq]
  simpa only [zero_pow (by decide : 2 ≠ 0)] using
    (tendsto_iff_norm_sub_tendsto_zero.mp hconv).pow 2

set_option backward.isDefEq.respectTransparency false in
lemma weightedItoSum_tendstoInMeasure {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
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
        M S =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind H) :
    ∃ G : predictableL2Closure ℱ P,
      (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => L t ω * K t ω) T ∧
        TendstoInMeasure P (fun n ω => ∑ i ∈ Finset.range (n + 1), L (uniformItoTime T n i) ω *
          (M (uniformItoTime T n (i + 1)) ω - M (uniformItoTime T n i) ω)) atTop
          (itoTerminalIsometry hB ℱ hBa hind G) := by
  obtain ⟨G, hG, hlim⟩ := weightedItoSum_mean_square_tendsto hB ℱ hBa hind L K haL haK hpL hpK
    C D T hbL hbK M hMI
  refine ⟨G, hG, real_tendstoInMeasure_of_mean_square_tendsto _ _ ?_ hlim⟩
  intro n
  exact (weightedItoSum_memLp_two hB ℱ hBa hind L K M haL C T hbL hMI n).sub
    (Lp.memLp (itoTerminalIsometry hB ℱ hBa hind G))

end LaguerreGeneral.Internal
