module

public import MatrixBougerol.DeterministicItoReversal
public import MatrixBougerol.ContinuousPredictableL2

/-!
Reversal for continuous random integrands already measurable at time zero in
both genuine Brownian filtrations. The bounded case uses the actual isometry
and dominated convergence. Actual prefix locality removes the bound in the
final theorem; no anticipating-integral interpretation or moment premise is used.
-/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal MatrixBougerol.DeterministicItoReversal
open MatrixBougerol.ContinuousPredictableL2 MatrixBougerol.ExtendedBrownianReversal

namespace MatrixBougerol.InitiallyKnownItoReversal

noncomputable def randomLeftSum {Ω : Type*} (B F : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (n : ℕ) : Ω → ℝ :=
  simpleItoSum B (uniformItoTime T n) (fun i => F (uniformItoTime T n i)) (n + 1)

noncomputable def randomRightSum {Ω : Type*} (B F : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (n : ℕ) : Ω → ℝ :=
  simpleItoSum B (uniformItoTime T n) (fun i => F (uniformItoTime T n (i + 1))) (n + 1)

lemma random_right_sub_left {Ω : Type*} (B F : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (n : ℕ) (ω : Ω) :
    randomRightSum B F T n ω - randomLeftSum B F T n ω =
      simpleItoSum B (uniformItoTime T n)
        (fun i ω => F (uniformItoTime T n (i + 1)) ω - F (uniformItoTime T n i) ω) (n + 1) ω := by
  exact rightSum_sub_leftSum B (fun t => F t ω) T n ω

lemma random_reversed_left_eq_neg_right {Ω : Type*} (B F : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (n : ℕ) (ω : Ω) :
    randomLeftSum (extendedReversal B T) (fun t ω => F (T - t) ω) T n ω =
      -randomRightSum B F T n ω :=
  reversed_leftSum_eq_neg_rightSum B (fun t => F t ω) T n ω

lemma initiallyKnown_adapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (F : ℝ≥0 → Ω → ℝ)
    (hF0 : ∀ t, StronglyMeasurable[ℱ 0] (F t)) : StronglyAdapted ℱ F :=
  fun t => (hF0 t).mono (ℱ.mono (bot_le : 0 ≤ t))

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ)
  (hBa : StronglyAdapted ℱ B)
  (hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)

include hB hBa hind in
theorem bounded_left_tendsto_canonical (F : ℝ≥0 → Ω → ℝ) (hFa : StronglyAdapted ℱ F)
    (hFc : ∀ᵐ ω ∂P, Continuous (fun t => F t ω)) (C : ℝ≥0)
    (hFb : ∀ᵐ ω ∂P, ∀ t, ‖F t ω‖ ≤ (C : ℝ)) (T : ℝ≥0) :
    TendstoInMeasure P (randomLeftSum B F T) atTop
      (continuousLocalIto hB ℱ hBa hind F hFa hFc T) := by
  have hK := horizonIntegrand_memLp_two ℱ F hFa hFc C T hFb
  have hcan := continuousLocalIto_terminal_of_memLp hB ℱ hBa hind F hFa hFc T hK
  have heq : continuousPredictableL2Input ℱ F hFa hFc T hK =
      continuousAdaptedInput ℱ F hFa hFc C T hFb :=
    Subtype.ext (Lp.ext ((continuousPredictableL2Input_coeFn ℱ F hFa hFc T hK).trans
      (continuousAdaptedInput_coeFn ℱ F hFa hFc C T hFb).symm))
  rw [heq] at hcan
  have hs := tendstoInMeasure_of_tendsto_Lp
    (continuousAdapted_uniformItoSum_tendsto hB.toIsPreBrownianReal ℱ hBa hind F hFa hFc C T hFb)
  exact TendstoInMeasure.congr
    (fun n => uniformItoSumLp_coeFn hB.toIsPreBrownianReal ℱ hind F hFa
      (boundedAdapted_memLp_two ℱ F hFa C hFb) T n) hcan.symm hs

include hB hBa hind in
set_option backward.isDefEq.respectTransparency false in
theorem initiallyKnown_right_left_mean_square (F : ℝ≥0 → Ω → ℝ)
    (hF0 : ∀ t, StronglyMeasurable[ℱ 0] (F t))
    (hFc : ∀ᵐ ω ∂P, Continuous (fun t => F t ω)) (C : ℝ≥0)
    (hFb : ∀ᵐ ω ∂P, ∀ t, ‖F t ω‖ ≤ (C : ℝ)) (T : ℝ≥0) :
    Tendsto (fun n => ∫ ω, (randomRightSum B F T n ω - randomLeftSum B F T n ω) ^ 2 ∂P)
      atTop (nhds 0) := by
  let t := fun n => uniformItoTime T n
  let ξ := fun n i ω => F (t n (i + 1)) ω - F (t n i) ω
  let Q := fun n ω => ∑ i ∈ Finset.range (n + 1),
    ((t n (i + 1) : ℝ) - t n i) * ξ n i ω ^ 2
  have hF2 (s) : MemLp (F s) 2 P :=
    MemLp.of_bound ((hF0 s).mono (ℱ.le 0)).aestronglyMeasurable C (hFb.mono fun _ h => h s)
  have hξ2 (n i) : MemLp (ξ n i) 2 P := (hF2 _).sub (hF2 _)
  have hξa (n i) : StronglyMeasurable[ℱ (t n i)] (ξ n i) :=
    ((hF0 _).sub (hF0 _)).mono (ℱ.mono bot_le)
  have hQInt (n) : Integrable (Q n) P :=
    integrable_finsetSum _ (fun i _ => (hξ2 n i).integrable_sq.const_mul _)
  have hQE (n) : (∫ ω, (randomRightSum B F T n ω - randomLeftSum B F T n ω) ^ 2 ∂P) =
      ∫ ω, Q n ω ∂P := by
    simp only [random_right_sub_left]
    rw [simpleItoSum_isometry hB.toIsPreBrownianReal ℱ hBa (t n) (uniformItoTime_mono T n)
      (ξ n) (hξa n) (hξ2 n) (fun i => hind _ _ (uniformItoTime_mono T n i.le_succ)) (n + 1)]
    rw [integral_finsetSum _ (fun i _ => (hξ2 n i).integrable_sq.const_mul _)]
    simp only [integral_const_mul]
  have hpoint : ∀ᵐ ω ∂P, Tendsto (fun n => Q n ω) atTop (nhds 0) := by
    filter_upwards [hFc] with ω hω
    have h := right_left_error_mean_square_tendsto hB.toIsPreBrownianReal ℱ hBa hind
      (fun s => F s ω) hω T
    simpa only [right_left_error_energy hB.toIsPreBrownianReal ℱ hBa hind] using h
  have hbound (n) : ∀ᵐ ω ∂P, ‖Q n ω‖ ≤ 4 * (C : ℝ) ^ 2 * (T : ℝ) := by
    filter_upwards [hFb] with ω hω
    have hnonneg : 0 ≤ Q n ω := Finset.sum_nonneg (fun i _ =>
      mul_nonneg (sub_nonneg.mpr (uniformItoTime_mono T n i.le_succ)) (sq_nonneg _))
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    calc
      _ ≤ ∑ i ∈ Finset.range (n + 1), ((t n (i + 1) : ℝ) - t n i) * (2 * (C : ℝ)) ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        have hab : |ξ n i ω| ≤ 2 * (C : ℝ) := by
          exact (abs_sub _ _).trans (by
            simpa only [two_mul, Real.norm_eq_abs] using add_le_add (hω _) (hω _))
        have hw : 0 ≤ ((t n (i + 1) : ℝ) - t n i) :=
          sub_nonneg.mpr (show (t n i : ℝ) ≤ t n (i + 1) from uniformItoTime_mono T n i.le_succ)
        apply mul_le_mul_of_nonneg_left _ hw
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hab
      _ = _ := by
        have htel := Finset.sum_range_sub (fun i => (t n i : ℝ)) (n + 1)
        simp only [t, uniformItoTime_last, uniformItoTime_zero, NNReal.coe_zero, sub_zero] at htel
        rw [← Finset.sum_mul, htel]
        ring
  have hconv := tendsto_integral_of_dominated_convergence
    (fun _ : Ω => 4 * (C : ℝ) ^ 2 * (T : ℝ)) (fun n => (hQInt n).aestronglyMeasurable)
    (integrable_const _) hbound hpoint
  simpa only [hQE, integral_zero] using hconv

include hB hind in
lemma initiallyKnown_sums_memLp_two (F : ℝ≥0 → Ω → ℝ)
    (hF0 : ∀ t, StronglyMeasurable[ℱ 0] (F t)) (C : ℝ≥0)
    (hFb : ∀ᵐ ω ∂P, ∀ t, ‖F t ω‖ ≤ (C : ℝ)) (T : ℝ≥0) (n : ℕ) :
    MemLp (randomRightSum B F T n) 2 P ∧
      MemLp (fun ω => randomRightSum B F T n ω - randomLeftSum B F T n ω) 2 P := by
  have hF2 (s) : MemLp (F s) 2 P :=
    MemLp.of_bound ((hF0 s).mono (ℱ.le 0)).aestronglyMeasurable C (hFb.mono fun _ h => h s)
  constructor
  · exact simpleItoSum_memLp_two hB.toIsPreBrownianReal ℱ (uniformItoTime T n)
      (fun i => F (uniformItoTime T n (i + 1)))
      (fun i => (hF0 _).mono (ℱ.mono bot_le)) (fun _ => hF2 _)
      (fun i => hind _ _ (uniformItoTime_mono T n i.le_succ)) (n + 1)
  · have h := simpleItoSum_memLp_two hB.toIsPreBrownianReal ℱ (uniformItoTime T n)
      (fun i ω => F (uniformItoTime T n (i + 1)) ω - F (uniformItoTime T n i) ω)
      (fun i => ((hF0 _).sub (hF0 _)).mono (ℱ.mono bot_le))
      (fun _ => (hF2 _).sub (hF2 _))
      (fun i => hind _ _ (uniformItoTime_mono T n i.le_succ)) (n + 1)
    exact h.ae_eq (Eventually.of_forall fun ω => (random_right_sub_left B F T n ω).symm)

include hB hBa hind in
set_option backward.isDefEq.respectTransparency false in
theorem bounded_initiallyKnown_right_tendsto (F : ℝ≥0 → Ω → ℝ)
    (hF0 : ∀ t, StronglyMeasurable[ℱ 0] (F t))
    (hFc : ∀ᵐ ω ∂P, Continuous (fun t => F t ω)) (C : ℝ≥0)
    (hFb : ∀ᵐ ω ∂P, ∀ t, ‖F t ω‖ ≤ (C : ℝ)) (T : ℝ≥0) :
    TendstoInMeasure P (randomRightSum B F T) atTop
      (continuousLocalIto hB ℱ hBa hind F (initiallyKnown_adapted ℱ F hF0) hFc T) := by
  have hL := bounded_left_tendsto_canonical hB ℱ hBa hind F
    (initiallyKnown_adapted ℱ F hF0) hFc C hFb T
  let E := fun n ω => randomRightSum B F T n ω - randomLeftSum B F T n ω
  have hE : TendstoInMeasure P E atTop (fun _ => 0) := by
    apply real_tendstoInMeasure_of_mean_square_tendsto
    · intro n
      simpa only [sub_zero] using (initiallyKnown_sums_memLp_two hB ℱ hind F hF0 C hFb T n).2
    · simpa only [sub_zero] using initiallyKnown_right_left_mean_square hB ℱ hBa hind F hF0 hFc C hFb T
  apply (exists_seq_tendstoInMeasure_atTop_iff
    (fun n => (initiallyKnown_sums_memLp_two hB ℱ hind F hF0 C hFb T n).1.aestronglyMeasurable)).mpr
  intro ns hns
  obtain ⟨φ, hφ, hEω⟩ := (hE.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨ψ, hψ, hLω⟩ := (hL.comp (hns.comp hφ).tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨φ ∘ ψ, hφ.comp hψ, ?_⟩
  filter_upwards [hEω, hLω] with ω he hl
  have h := (he.comp hψ.tendsto_atTop).add hl
  have hc := h.congr' (Eventually.of_forall (fun n =>
    sub_add_cancel (randomRightSum B F T (ns (φ (ψ n))) ω)
      (randomLeftSum B F T (ns (φ (ψ n))) ω)))
  simpa only [Function.comp_def, zero_add] using hc

include hB hBa hind in
/-- Bounded initially-known random integrands reverse in two genuine Brownian filtrations. -/
theorem bounded_initiallyKnown_ito_reversal (T : ℝ≥0) (𝒢 : Filtration ℝ≥0 mΩ)
    (hRa : StronglyAdapted 𝒢 (extendedReversal B T))
    (hindR : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => extendedReversal B T t ω - extendedReversal B T s ω) inferInstance) (𝒢 s) P)
    (F : ℝ≥0 → Ω → ℝ) (hF0 : ∀ t, StronglyMeasurable[ℱ 0] (F t))
    (hG0 : ∀ t, StronglyMeasurable[𝒢 0] (F t))
    (hFc : ∀ᵐ ω ∂P, Continuous (fun t => F t ω)) (C : ℝ≥0)
    (hFb : ∀ᵐ ω ∂P, ∀ t, ‖F t ω‖ ≤ (C : ℝ)) :
    continuousLocalIto hB ℱ hBa hind F (initiallyKnown_adapted ℱ F hF0) hFc T =ᵐ[P]
      fun ω => -continuousLocalIto (extendedReversal_isBrownianReal hB T) 𝒢 hRa hindR
        (fun t ω => F (T - t) ω)
        (initiallyKnown_adapted 𝒢 (fun t ω => F (T - t) ω) (fun t => hG0 (T - t)))
        (hFc.mono fun _ h => h.comp (by fun_prop)) T ω := by
  have hO := bounded_initiallyKnown_right_tendsto hB ℱ hBa hind F hF0 hFc C hFb T
  have hR := bounded_left_tendsto_canonical (extendedReversal_isBrownianReal hB T) 𝒢 hRa hindR
    (fun t ω => F (T - t) ω)
    (initiallyKnown_adapted 𝒢 (fun t ω => F (T - t) ω) (fun t => hG0 (T - t)))
    (hFc.mono fun _ h => h.comp (by fun_prop)) C (hFb.mono fun _ h t => h (T - t)) T
  obtain ⟨φ, hφ, hOω⟩ := hO.exists_seq_tendsto_ae
  obtain ⟨ψ, hψ, hRω⟩ := (hR.comp hφ.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [hOω, hRω] with ω ho hr
  have hn := (ho.comp hψ.tendsto_atTop).neg
  have hr' := hr.congr' (Eventually.of_forall (fun n =>
    random_reversed_left_eq_neg_right B F T (φ (ψ n)) ω))
  have heq := tendsto_nhds_unique hn hr'
  linarith only [heq]

include hB hBa hind in
set_option backward.isDefEq.respectTransparency false in
/-- Continuous initially-known random integrands reverse without amplitude or moment bounds. -/
theorem initiallyKnown_ito_reversal (T : ℝ≥0) (𝒢 : Filtration ℝ≥0 mΩ)
    (hRa : StronglyAdapted 𝒢 (extendedReversal B T))
    (hindR : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => extendedReversal B T t ω - extendedReversal B T s ω) inferInstance) (𝒢 s) P)
    (F : ℝ≥0 → Ω → ℝ) (hF0 : ∀ t, StronglyMeasurable[ℱ 0] (F t))
    (hG0 : ∀ t, StronglyMeasurable[𝒢 0] (F t))
    (hFc : ∀ᵐ ω ∂P, Continuous (fun t => F t ω)) :
    continuousLocalIto hB ℱ hBa hind F (initiallyKnown_adapted ℱ F hF0) hFc T =ᵐ[P]
      fun ω => -continuousLocalIto (extendedReversal_isBrownianReal hB T) 𝒢 hRa hindR
        (fun t ω => F (T - t) ω)
        (initiallyKnown_adapted 𝒢 (fun t ω => F (T - t) ω) (fun t => hG0 (T - t)))
        (hFc.mono fun _ h => h.comp (by fun_prop)) T ω := by
  let Fn := fun (n : ℕ) t ω => realAmplitudeClip n (F t ω)
  have hnF (n t) : StronglyMeasurable[ℱ 0] (Fn n t) :=
    (realAmplitudeClip_continuous n).comp_stronglyMeasurable (hF0 t)
  have hnG (n t) : StronglyMeasurable[𝒢 0] (Fn n t) :=
    (realAmplitudeClip_continuous n).comp_stronglyMeasurable (hG0 t)
  have hnc (n) : ∀ᵐ ω ∂P, Continuous (fun t => Fn n t ω) :=
    hFc.mono fun _ h => (realAmplitudeClip_continuous n).comp h
  have hnb (n) : ∀ᵐ ω ∂P, ∀ t, ‖Fn n t ω‖ ≤ ((n : ℝ≥0) : ℝ) :=
    Eventually.of_forall fun ω t => realAmplitudeClip_bound n (F t ω)
  have hbounded (n : ℕ) := bounded_initiallyKnown_ito_reversal hB ℱ hBa hind T 𝒢 hRa hindR
    (Fn n) (hnF n) (hnG n) (hnc n) n (hnb n)
  have hlocF (n : ℕ) := MatrixBougerol.ContinuousLocalItoLocality.continuousLocalIto_prefix_locality
    hB ℱ hBa hind F (Fn n) (initiallyKnown_adapted ℱ F hF0)
    (initiallyKnown_adapted ℱ (Fn n) (hnF n)) hFc (hnc n)
  have hlocR (n : ℕ) := MatrixBougerol.ContinuousLocalItoLocality.continuousLocalIto_prefix_locality
    (extendedReversal_isBrownianReal hB T) 𝒢 hRa hindR
    (fun t ω => F (T - t) ω) (fun t ω => Fn n (T - t) ω)
    (initiallyKnown_adapted 𝒢 (fun t ω => F (T - t) ω) (fun t => hG0 (T - t)))
    (initiallyKnown_adapted 𝒢 (fun t ω => Fn n (T - t) ω) (fun t => hnG n (T - t)))
    (hFc.mono fun _ h => h.comp (by fun_prop)) ((hnc n).mono fun _ h => h.comp (by fun_prop))
  filter_upwards [hFc, ae_all_iff.mpr hbounded, ae_all_iff.mpr hlocF, ae_all_iff.mpr hlocR]
    with ω hc hb hl hr
  obtain ⟨D, hD⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_bound_of_continuousOn
    hc.continuousOn
  let n : ℕ := ⌈D⌉₊
  have hcap (s : ℝ≥0) (hs : s ≤ T) : ‖F s ω‖ ≤ (n : ℝ) :=
    (hD s ⟨bot_le, hs⟩).trans (Nat.le_ceil D)
  have hFprefix (s : ℝ≥0) (hs : s ≤ T) : F s ω = Fn n s ω :=
    (realAmplitudeClip_eq_of_bound n _ (hcap s hs)).symm
  have hRprefix (s : ℝ≥0) (_hs : s ≤ T) : F (T - s) ω = Fn n (T - s) ω :=
    (realAmplitudeClip_eq_of_bound n _ (hcap (T - s) (tsub_le_self : T - s ≤ T))).symm
  have h₁ := hl n T hFprefix T le_rfl
  have h₂ := hr n T hRprefix T le_rfl
  have h₃ := hb n
  linarith only [h₁, h₂, h₃]

end MatrixBougerol.InitiallyKnownItoReversal
