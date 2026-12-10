module

public import MatrixBougerol.ExtendedBrownianReversal
public import MatrixBougerol.ContinuousLocalItoLocality
public import LaguerreEvolution.Internal.UniformItoSumLimit
public import LaguerreEvolution.Internal.TaylorMeshPathLimit

/-!
Finite-horizon reversal of actual deterministic Brownian Itô integrals.
The reversal convention is R(u)=B(T-u)-B(T). The reversed natural filtration
and its Brownian increment independence are produced. No reversal for random
or anticipating integrands, or for a matrix SDE, is asserted here.
-/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal MatrixBougerol.ExtendedBrownianReversal

namespace MatrixBougerol.DeterministicItoReversal

noncomputable def leftSum {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (f : ℝ≥0 → ℝ)
    (T : ℝ≥0) (n : ℕ) : Ω → ℝ :=
  simpleItoSum B (uniformItoTime T n) (fun i _ => f (uniformItoTime T n i)) (n + 1)

noncomputable def rightSum {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (f : ℝ≥0 → ℝ)
    (T : ℝ≥0) (n : ℕ) : Ω → ℝ :=
  simpleItoSum B (uniformItoTime T n) (fun i _ => f (uniformItoTime T n (i + 1))) (n + 1)

lemma rightSum_sub_leftSum {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (f : ℝ≥0 → ℝ)
    (T : ℝ≥0) (n : ℕ) (ω : Ω) :
    rightSum B f T n ω - leftSum B f T n ω =
      simpleItoSum B (uniformItoTime T n)
        (fun i _ => f (uniformItoTime T n (i + 1)) - f (uniformItoTime T n i)) (n + 1) ω := by
  simp only [rightSum, leftSum, simpleItoSum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

lemma uniformItoTime_reflect (T : ℝ≥0) (n i : ℕ) (hi : i ≤ n + 1) :
    T - uniformItoTime T n i = uniformItoTime T n (n + 1 - i) := by
  apply NNReal.eq
  rw [NNReal.coe_sub (uniformItoTime_le T n i hi)]
  simp only [uniformItoTime, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast,
    Nat.cast_add, Nat.cast_one, Nat.cast_sub hi]
  push_cast
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

lemma reversed_leftSum_eq_neg_rightSum {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (f : ℝ≥0 → ℝ) (T : ℝ≥0) (n : ℕ) (ω : Ω) :
    leftSum (extendedReversal B T) (fun t => f (T - t)) T n ω = -rightSum B f T n ω := by
  simp only [leftSum, rightSum, simpleItoSum]
  rw [← Finset.sum_neg_distrib, ← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro i hi
  have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hni : n + 1 - 1 - i = n - i := by omega
  simp only [hni]
  have hk : n - i ≤ n := Nat.sub_le n i
  rw [extendedReversal_of_le T (uniformItoTime_le T n (n - i + 1) (Nat.succ_le_succ hk)),
    extendedReversal_of_le T (uniformItoTime_le T n (n - i) hk.step)]
  rw [uniformItoTime_reflect T n (n - i) hk.step,
    uniformItoTime_reflect T n (n - i + 1) (Nat.succ_le_succ hk)]
  have h₁ : n + 1 - (n - i) = i + 1 := by omega
  have h₂ : n + 1 - (n - i + 1) = i := by omega
  rw [h₁, h₂]
  ring

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
  (hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)

include hB hBa hind in
lemma right_left_error_energy (f : ℝ≥0 → ℝ) (T : ℝ≥0) (n : ℕ) :
    (∫ ω, (rightSum B f T n ω - leftSum B f T n ω) ^ 2 ∂P) =
      ∑ i ∈ Finset.range (n + 1),
        ((uniformItoTime T n (i + 1) : ℝ) - uniformItoTime T n i) *
          (f (uniformItoTime T n (i + 1)) - f (uniformItoTime T n i)) ^ 2 := by
  simp only [rightSum_sub_leftSum]
  rw [simpleItoSum_isometry hB ℱ hBa (uniformItoTime T n) (uniformItoTime_mono T n)
    _ (fun _ => stronglyMeasurable_const) (fun _ => memLp_const _)
    (fun i => hind _ _ (uniformItoTime_mono T n i.le_succ)) (n + 1)]
  simp only [integral_const, probReal_univ, one_smul]

include hB hBa hind in
lemma right_left_error_mean_square_tendsto (f : ℝ≥0 → ℝ) (hf : Continuous f) (T : ℝ≥0) :
    Tendsto (fun n => ∫ ω, (rightSum B f T n ω - leftSum B f T n ω) ^ 2 ∂P)
      atTop (nhds 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := Real.sqrt (ε / ((T : ℝ) + 1))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hs := uniformPathIncrements_eventually_small (fun t (_ : Unit) => f t) T () hf δ hδ
  filter_upwards [hs] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (fun _ => sq_nonneg _)),
    right_left_error_energy hB ℱ hBa hind]
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1),
        ((uniformItoTime T n (i + 1) : ℝ) - uniformItoTime T n i) * δ ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left
      · have h := (hn i (Finset.mem_range.mp hi)).le
        rw [Real.dist_eq, abs_sub_comm] at h
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hδ.le).mpr h
      · exact sub_nonneg.mpr (uniformItoTime_mono T n i.le_succ)
    _ = (T : ℝ) * δ ^ 2 := by
      have htel := Finset.sum_range_sub (fun i => (uniformItoTime T n i : ℝ)) (n + 1)
      simp only [uniformItoTime_last, uniformItoTime_zero, NNReal.coe_zero, sub_zero] at htel
      rw [← Finset.sum_mul, htel]
    _ < ε := by
      rw [show δ ^ 2 = ε / ((T : ℝ) + 1) from Real.sq_sqrt (by positivity)]
      have hpos : 0 < (T : ℝ) + 1 := by positivity
      rw [← mul_div_assoc, div_lt_iff₀ hpos]
      nlinarith

lemma deterministic_adapted (ℱ : Filtration ℝ≥0 mΩ) (f : ℝ≥0 → ℝ) :
    StronglyAdapted ℱ (fun t (_ : Ω) => f t) := fun _ => stronglyMeasurable_const

omit [IsProbabilityMeasure P] in
lemma deterministic_continuous (f : ℝ≥0 → ℝ) (hf : Continuous f) :
    ∀ᵐ _ω ∂P, Continuous (fun t => f t) := Filter.Eventually.of_forall (fun _ => hf)

include hBa hind in
set_option backward.isDefEq.respectTransparency false in
lemma leftSum_tendsto_canonical (hBrownian : IsBrownianReal B P)
    (f : ℝ≥0 → ℝ) (hf : Continuous f) (T : ℝ≥0) :
    TendstoInMeasure P (leftSum B f T) atTop
      (continuousLocalIto hBrownian ℱ hBa hind (fun t (_ : Ω) => f t)
        (deterministic_adapted ℱ f) (deterministic_continuous f hf) T) := by
  obtain ⟨D, hD⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_bound_of_continuousOn
    hf.continuousOn
  have hDn : 0 ≤ D := (norm_nonneg (f 0)).trans (hD 0 ⟨le_rfl, bot_le⟩)
  let C : ℝ≥0 := ⟨D, hDn⟩
  let K : ℝ≥0 → Ω → ℝ := fun t _ => f (min t T)
  have hKa : StronglyAdapted ℱ K := fun _ => stronglyMeasurable_const
  have hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω) :=
    Filter.Eventually.of_forall (fun _ => hf.comp (continuous_id.min continuous_const))
  have hKb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ) :=
    Filter.Eventually.of_forall (fun _ t => hD (min t T) ⟨bot_le, min_le_right t T⟩)
  obtain ⟨I, hIa, hIm, hIc, hI2, hIH⟩ :=
    exists_global_bounded_ito_terminal hBrownian ℱ hBa hind K hKa hKc C hKb
  have hloc := continuousLocalIto_prefix_bounded_agreement hBrownian ℱ hBa hind
    (fun t (_ : Ω) => f t) (deterministic_adapted ℱ f) (deterministic_continuous f hf)
    K hKa hKc C hKb I hIc hIH
  have hOI : continuousLocalIto hBrownian ℱ hBa hind (fun t (_ : Ω) => f t)
      (deterministic_adapted ℱ f) (deterministic_continuous f hf) T =ᵐ[P] I T := by
    filter_upwards [hloc] with ω hω
    apply hω T _ T le_rfl
    intro s hs
    simp only [K, min_eq_left hs]
  obtain ⟨G, hG, hIG⟩ := hIH T
  let F := continuousAdaptedInput ℱ K hKa hKc C T hKb
  have hGF : G = F := Subtype.ext (Lp.ext (hG.trans
    (continuousAdaptedInput_coeFn ℱ K hKa hKc C T hKb).symm))
  rw [hGF] at hIG
  have hs := tendstoInMeasure_of_tendsto_Lp
    (continuousAdapted_uniformItoSum_tendsto hBrownian.toIsPreBrownianReal ℱ hBa hind
      K hKa hKc C T hKb)
  have hleft : TendstoInMeasure P (leftSum B f T) atTop
      (itoTerminalIsometry hBrownian.toIsPreBrownianReal ℱ hBa hind F) := by
    apply TendstoInMeasure.congr _ ae_eq_rfl hs
    intro n
    apply (uniformItoSumLp_coeFn hBrownian.toIsPreBrownianReal ℱ hind K hKa
      (boundedAdapted_memLp_two ℱ K hKa C hKb) T n).trans
    apply Filter.Eventually.of_forall
    intro ω
    apply Finset.sum_congr rfl
    intro i hi
    have hiT := uniformItoTime_le T n i (Nat.le_of_lt (Finset.mem_range.mp hi))
    simp only [K, min_eq_left hiT]
  exact TendstoInMeasure.congr (fun _ => ae_eq_rfl) (hOI.trans hIG).symm hleft

include hB hind in
lemma right_left_error_memLp_two (f : ℝ≥0 → ℝ) (T : ℝ≥0) (n : ℕ) :
    MemLp (fun ω => rightSum B f T n ω - leftSum B f T n ω) 2 P := by
  have h := simpleItoSum_memLp_two hB ℱ (uniformItoTime T n)
    (fun i (_ : Ω) => f (uniformItoTime T n (i + 1)) - f (uniformItoTime T n i))
    (fun _ => stronglyMeasurable_const) (fun _ => memLp_const _)
    (fun i => hind _ _ (uniformItoTime_mono T n i.le_succ)) (n + 1)
  exact h.ae_eq (Filter.Eventually.of_forall (fun ω => (rightSum_sub_leftSum B f T n ω).symm))

include hBa hind in
set_option backward.isDefEq.respectTransparency false in
lemma rightSum_tendsto_canonical (hBrownian : IsBrownianReal B P)
    (f : ℝ≥0 → ℝ) (hf : Continuous f) (T : ℝ≥0) :
    TendstoInMeasure P (rightSum B f T) atTop
      (continuousLocalIto hBrownian ℱ hBa hind (fun t (_ : Ω) => f t)
        (deterministic_adapted ℱ f) (deterministic_continuous f hf) T) := by
  have hL := leftSum_tendsto_canonical ℱ hBa hind hBrownian f hf T
  let E := fun n ω => rightSum B f T n ω - leftSum B f T n ω
  have hE : TendstoInMeasure P E atTop (fun _ => 0) := by
    apply real_tendstoInMeasure_of_mean_square_tendsto
    · intro n
      simpa only [sub_zero] using right_left_error_memLp_two hBrownian.toIsPreBrownianReal ℱ hind f T n
    · simpa only [sub_zero] using
        right_left_error_mean_square_tendsto hBrownian.toIsPreBrownianReal ℱ hBa hind f hf T
  have hR2 (n) : MemLp (rightSum B f T n) 2 P :=
    simpleItoSum_memLp_two hBrownian.toIsPreBrownianReal ℱ (uniformItoTime T n)
      (fun i (_ : Ω) => f (uniformItoTime T n (i + 1)))
      (fun _ => stronglyMeasurable_const) (fun _ => memLp_const _)
      (fun i => hind _ _ (uniformItoTime_mono T n i.le_succ)) (n + 1)
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (hR2 n).aestronglyMeasurable)).mpr
  intro ns hns
  obtain ⟨φ, hφ, hEω⟩ := (hE.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨ψ, hψ, hLω⟩ := (hL.comp (hns.comp hφ).tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨φ ∘ ψ, hφ.comp hψ, ?_⟩
  filter_upwards [hEω, hLω] with ω he hl
  have h := (he.comp hψ.tendsto_atTop).add hl
  have hc := h.congr' (Filter.Eventually.of_forall (fun n =>
    sub_add_cancel (rightSum B f T (ns (φ (ψ n))) ω) (leftSum B f T (ns (φ (ψ n))) ω)))
  simpa only [Function.comp_def, zero_add] using hc

include hBa hind in
/-- Deterministic continuous-integrand reversal for genuine original and reverse filtrations. -/
theorem deterministic_ito_reversal (hBrownian : IsBrownianReal B P) (T : ℝ≥0)
    (𝒢 : Filtration ℝ≥0 mΩ) (hRa : StronglyAdapted 𝒢 (extendedReversal B T))
    (hindR : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => extendedReversal B T t ω - extendedReversal B T s ω) inferInstance) (𝒢 s) P)
    (f : ℝ≥0 → ℝ) (hf : Continuous f) :
    continuousLocalIto hBrownian ℱ hBa hind (fun t (_ : Ω) => f t)
      (deterministic_adapted ℱ f) (deterministic_continuous f hf) T =ᵐ[P]
    fun ω => -continuousLocalIto (extendedReversal_isBrownianReal hBrownian T) 𝒢 hRa hindR
      (fun t (_ : Ω) => f (T - t)) (deterministic_adapted 𝒢 (fun t => f (T - t)))
      (deterministic_continuous (fun t => f (T - t)) (hf.comp (by fun_prop))) T ω := by
  have hO := rightSum_tendsto_canonical ℱ hBa hind hBrownian f hf T
  have hR := leftSum_tendsto_canonical 𝒢 hRa hindR
    (extendedReversal_isBrownianReal hBrownian T) (fun t => f (T - t))
    (hf.comp (by fun_prop)) T
  obtain ⟨φ, hφ, hOω⟩ := hO.exists_seq_tendsto_ae
  obtain ⟨ψ, hψ, hRω⟩ := (hR.comp hφ.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [hOω, hRω] with ω ho hr
  have hn := (ho.comp hψ.tendsto_atTop).neg
  have hr' := hr.congr' (Filter.Eventually.of_forall (fun n =>
    reversed_leftSum_eq_neg_rightSum B f T (φ (ψ n)) ω))
  have heq := tendsto_nhds_unique hn hr'
  linarith only [heq]

noncomputable def reversedFiltration (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : StronglyAdapted ℱ B) (T : ℝ≥0) : Filtration ℝ≥0 mΩ :=
  Filtration.natural (extendedReversal B T) (fun t =>
    (measurable_extendedReversal_eval (fun s => ((hBa s).mono (ℱ.le s)).measurable) T t).stronglyMeasurable)

lemma reversed_stronglyAdapted (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : StronglyAdapted ℱ B) (T : ℝ≥0) :
    StronglyAdapted (reversedFiltration ℱ hBa T) (extendedReversal B T) := by
  intro t
  exact Filtration.stronglyAdapted_natural (fun u =>
    (measurable_extendedReversal_eval (fun s => ((hBa s).mono (ℱ.le s)).measurable) T u).stronglyMeasurable) t

include hB hBa in
omit [IsProbabilityMeasure P] in
lemma reversed_increment_indep_past (T s t : ℝ≥0) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap
      (fun ω => extendedReversal B T t ω - extendedReversal B T s ω) inferInstance)
      (reversedFiltration ℱ hBa T s) P := by
  have h := ((extendedReversal_isPreBrownianReal hB T).indepFun_shift s).comp
    (measurable_pi_apply (t - s)) measurable_id
  simp only [Function.comp_def, id_eq, add_tsub_cancel_of_le hst] at h
  rw [reversedFiltration, Filtration.natural_eq_comap]
  exact h

include hBa hind in
/-- The reverse filtration and all of its Brownian increment independence are produced. -/
theorem deterministic_ito_reversal_natural (hBrownian : IsBrownianReal B P)
    (f : ℝ≥0 → ℝ) (hf : Continuous f) (T : ℝ≥0) :
    continuousLocalIto hBrownian ℱ hBa hind (fun t (_ : Ω) => f t)
      (deterministic_adapted ℱ f) (deterministic_continuous f hf) T =ᵐ[P]
    fun ω => -continuousLocalIto (extendedReversal_isBrownianReal hBrownian T)
      (reversedFiltration ℱ hBa T) (reversed_stronglyAdapted ℱ hBa T)
      (fun s t hst => reversed_increment_indep_past hBrownian.toIsPreBrownianReal ℱ hBa T s t hst)
      (fun t (_ : Ω) => f (T - t))
      (deterministic_adapted (reversedFiltration ℱ hBa T) (fun t => f (T - t)))
      (deterministic_continuous (fun t => f (T - t)) (hf.comp (by fun_prop))) T ω :=
  deterministic_ito_reversal ℱ hBa hind hBrownian T (reversedFiltration ℱ hBa T)
    (reversed_stronglyAdapted ℱ hBa T)
    (fun s t hst => reversed_increment_indep_past hBrownian.toIsPreBrownianReal ℱ hBa T s t hst) f hf

end MatrixBougerol.DeterministicItoReversal
