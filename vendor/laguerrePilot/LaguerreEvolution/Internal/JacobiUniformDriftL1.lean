module

public import LaguerreEvolution.Internal.JacobiWeightedTraceAlgebra
public import LaguerreEvolution.Internal.BoundedItoMomentBounds
public import LaguerreEvolution.Internal.UniformTimeWeightSum
import Mathlib.Tactic

/-! Uniform expected time-L¹ control produced from the actual source equation
and its mean-zero noise. Integrability of the singular drift is a conclusion,
not an input. Strict continuous paths supply pathwise time integrability. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

noncomputable def jacobiUniformDriftConstant (n : ℕ) (a b θ : ℝ) : ℝ :=
  2 * θ * ((n : ℝ) + 2 * ∑ i : Fin n, jacobiTraceWeight i) * (|a| + |a + b| + n)

lemma jacobiItoDrift_measurable (n : ℕ) (a b θ : ℝ) (i : Fin n) :
    Measurable (fun x : Fin n → ℝ => jacobiItoDrift n a b θ x i) := by
  unfold jacobiItoDrift
  fun_prop

lemma jacobiItoDrift_continuous_along {α : Type*} [TopologicalSpace α]
    (n : ℕ) (a b θ : ℝ) (X : α → Fin n → ℝ) (hXc : Continuous X)
    (hXs : ∀ t, Function.Injective (X t)) (i : Fin n) :
    Continuous (fun t => jacobiItoDrift n a b θ (X t) i) := by
  have hcoord (j : Fin n) : Continuous (fun t => X t j) := (continuous_apply j).comp hXc
  unfold jacobiItoDrift
  apply continuous_const.mul
  apply (continuous_const.sub (continuous_const.mul (hcoord i))).add
  apply continuous_finsetSum
  intro j hj
  exact ((continuous_const.mul (hcoord i)).mul (continuous_const.sub (hcoord i))).div
    ((hcoord i).sub (hcoord j)) (fun t => sub_ne_zero.mpr
      ((hXs t).ne (Finset.mem_erase.mp hj).1.symm))

lemma continuous_process_time_integral_aestronglyMeasurable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (H : ℝ≥0 → Ω → ℝ)
    (hHm : ∀ t, AEStronglyMeasurable (H t) P)
    (hHc : ∀ᵐ ω ∂P, Continuous (fun t => H t ω)) (T : ℝ≥0) :
    AEStronglyMeasurable (fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ), H r.toNNReal ω) P := by
  have hSm (m : ℕ) : AEStronglyMeasurable (uniformTimeWeightSum H T m) P :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ => (hHm _).mul_const _
  exact aestronglyMeasurable_of_tendsto_ae atTop hSm (uniformTimeWeightSum_tendsto_ae H T hHc)

lemma continuous_process_horizon_aestronglyMeasurable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (H : ℝ≥0 → Ω → ℝ)
    (hHm : ∀ t, AEStronglyMeasurable (H t) P)
    (hHc : ∀ᵐ ω ∂P, Continuous (fun t => H t ω)) (T : ℝ≥0) :
    AEStronglyMeasurable (horizonIntegrand H T) (volume.prod P) := by
  have hSm (m : ℕ) : AEStronglyMeasurable (predictableStepFunction H T m) (volume.prod P) := by
    unfold predictableStepFunction
    apply Finset.aestronglyMeasurable_fun_sum
    intro i _
    have hm := (hHm (uniformItoTime T m i)).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := P))
    have hscalar : StronglyMeasurable (fun z : ℝ × Ω =>
        (Ioc (uniformItoTime T m i : ℝ) (uniformItoTime T m (i + 1) : ℝ)).indicator
          (fun _ : ℝ => (1 : ℝ)) z.1) :=
      (stronglyMeasurable_const.indicator measurableSet_Ioc).comp_measurable measurable_fst
    convert hscalar.aestronglyMeasurable.mul hm using 1
    funext z
    by_cases hz : z.1 ∈ Ioc (uniformItoTime T m i : ℝ) (uniformItoTime T m (i + 1) : ℝ)
    · simp only [Pi.mul_apply, Function.comp_apply, indicator_of_mem hz, one_mul]
    · simp only [Pi.mul_apply, Function.comp_apply, indicator_of_notMem hz, zero_mul]
  exact aestronglyMeasurable_of_tendsto_ae atTop hSm (predictableStepFunction_tendsto_ae H T hHc)

set_option backward.isDefEq.respectTransparency false in
lemma jacobi_source_uniform_drift_L1 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ) (a b θ : ℝ) (hθ : 0 ≤ θ)
    (X J : ℝ≥0 → Ω → Fin n → ℝ)
    (hXm : ∀ t, AEStronglyMeasurable (X t) P)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hXcube : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (hXstrict : ∀ᵐ ω ∂P, ∀ t, StrictMono (X t ω))
    (hJi : ∀ i t, Integrable (fun ω => J t ω i) P)
    (hJmean : ∀ i t, (∫ ω, J t ω i ∂P) = 0)
    (hEq : ∀ᵐ ω ∂P, ∀ t i, X t ω i = X 0 ω i + J t ω i +
      ∫ r in Ioc (0 : ℝ) (t : ℝ), jacobiItoDrift n a b θ (X r.toNNReal ω) i)
    (T : ℝ≥0) :
    Integrable (fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ),
      ∑ i, |jacobiItoDrift n a b θ (X r.toNNReal ω) i|) P ∧
      (∫ ω, (∫ r in Ioc (0 : ℝ) (T : ℝ),
        ∑ i, |jacobiItoDrift n a b θ (X r.toNNReal ω) i|) ∂P) ≤
          2 * (∑ i : Fin n, jacobiTraceWeight i) + jacobiUniformDriftConstant n a b θ * T := by
  let H := fun t ω => ∑ i, |jacobiItoDrift n a b θ (X t ω) i|
  let A := fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ), H r.toNNReal ω
  let W := ∑ i : Fin n, jacobiTraceWeight i
  let C := jacobiUniformDriftConstant n a b θ
  let M := fun ω => ∑ i, jacobiTraceWeight i * J T ω i
  let R := fun ω => 2 * W - 2 * M ω + C * T
  have hHc : ∀ᵐ ω ∂P, Continuous (fun t => H t ω) := by
    filter_upwards [hXc, hXstrict] with ω hc hs
    exact continuous_finsetSum _ fun i _ =>
      (jacobiItoDrift_continuous_along n a b θ _ hc (fun t => (hs t).injective) i).abs
  have hHm (t) : AEStronglyMeasurable (H t) P := by
    apply Finset.aestronglyMeasurable_fun_sum
    intro i _
    exact continuous_abs.comp_aestronglyMeasurable
      ((jacobiItoDrift_measurable n a b θ i).comp_aemeasurable (hXm t).aemeasurable).aestronglyMeasurable
  have hAm : AEStronglyMeasurable A P :=
    continuous_process_time_integral_aestronglyMeasurable P H hHm hHc T
  have hAn : ∀ ω, 0 ≤ A ω := fun ω => integral_nonneg fun r =>
    Finset.sum_nonneg fun i _ => abs_nonneg _
  have hMi : Integrable M P := integrable_finsetSum _ fun i _ => (hJi i T).const_mul _
  have hRi : Integrable R P := ((integrable_const _).sub (hMi.const_mul _)).add (integrable_const _)
  have hbound : ∀ᵐ ω ∂P, A ω ≤ R ω := by
    filter_upwards [hXc, hXcube, hXstrict, hEq] with ω hc hcube hs heq
    have hbc (i : Fin n) : Continuous (fun r : ℝ => jacobiItoDrift n a b θ (X r.toNNReal ω) i) :=
      (jacobiItoDrift_continuous_along n a b θ _ hc (fun t => (hs t).injective) i).comp
        continuous_real_toNNReal
    have hbi (i : Fin n) : IntegrableOn (fun r : ℝ => jacobiItoDrift n a b θ (X r.toNNReal ω) i)
        (Ioc (0 : ℝ) (T : ℝ)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp ((hbc i).intervalIntegrable 0 T)
    have hHi : IntegrableOn (fun r : ℝ => H r.toNNReal ω) (Ioc (0 : ℝ) (T : ℝ)) :=
      integrable_finsetSum _ fun i _ => (hbi i).abs
    have hDi : IntegrableOn (fun r : ℝ => ∑ i, jacobiTraceWeight i *
        jacobiItoDrift n a b θ (X r.toNNReal ω) i) (Ioc (0 : ℝ) (T : ℝ)) :=
      integrable_finsetSum _ fun i _ => (hbi i).const_mul _
    have hint : A ω ≤ 2 * (∫ r in Ioc (0 : ℝ) (T : ℝ),
        ∑ i, jacobiTraceWeight i * jacobiItoDrift n a b θ (X r.toNNReal ω) i) + C * T := by
      have hh := integral_mono_ae hHi ((hDi.const_mul 2).add (integrableOn_const measure_Ioc_lt_top.ne))
        (Eventually.of_forall fun r => jacobiItoDrift_sum_abs_le_weighted_trace n a b θ hθ
          (X r.toNNReal ω) (hs _) (hcube _))
      simp only [Pi.add_apply] at hh
      rw [integral_add (hDi.const_mul 2) (integrableOn_const measure_Ioc_lt_top.ne),
        integral_const_mul, setIntegral_const, Real.volume_real_Ioc_of_le T.coe_nonneg] at hh
      simpa only [sub_zero, smul_eq_mul, mul_comm, C, jacobiUniformDriftConstant, A, H] using hh
    have htrace : (∫ r in Ioc (0 : ℝ) (T : ℝ),
        ∑ i, jacobiTraceWeight i * jacobiItoDrift n a b θ (X r.toNNReal ω) i) =
        (∑ i, jacobiTraceWeight i * X T ω i) - (∑ i, jacobiTraceWeight i * X 0 ω i) - M ω := by
      rw [integral_finsetSum _ (fun i _ => (hbi i).const_mul _)]
      simp_rw [integral_const_mul]
      have hid (i : Fin n) : (∫ r in Ioc (0 : ℝ) (T : ℝ),
          jacobiItoDrift n a b θ (X r.toNNReal ω) i) = X T ω i - X 0 ω i - J T ω i := by
        linarith only [heq T i]
      simp_rw [hid, mul_sub, Finset.sum_sub_distrib]
      rfl
    rw [htrace] at hint
    have htop := (jacobi_weighted_trace_cube_bounds n (X T ω) (hcube T)).2
    have hbot := (jacobi_weighted_trace_cube_bounds n (X 0 ω) (hcube 0)).1
    dsimp only [R, W]
    linarith only [hint, htop, hbot]
  have hAi : Integrable A P := hRi.mono' hAm (hbound.mono fun ω h => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hAn ω)]
    exact h)
  refine ⟨hAi, ?_⟩
  have hmeanM : (∫ ω, M ω ∂P) = 0 := by
    rw [integral_finsetSum _ (fun i _ => (hJi i T).const_mul _)]
    simp only [integral_const_mul, hJmean, mul_zero, Finset.sum_const_zero]
  have he := integral_mono_ae hAi hRi hbound
  dsimp only [R] at he
  have h01 : Integrable (fun ω => 2 * W - 2 * M ω) P :=
    (integrable_const (2 * W)).sub (hMi.const_mul 2)
  rw [integral_add h01 (integrable_const (C * (T : ℝ))),
    integral_sub (integrable_const (2 * W)) (hMi.const_mul 2)] at he
  simpa only [integral_const_mul, hmeanM, integral_const, probReal_univ, one_smul,
    mul_zero, sub_zero, R, A, H, W, C] using he

lemma jacobi_actual_source_uniform_drift_L1 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ)
    (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (a b θ : ℝ) (hθ : 0 ≤ θ) (X J : ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hXcube : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (hXstrict : ∀ᵐ ω ∂P, ∀ t, StrictMono (X t ω))
    (hJmart : ∀ i, Martingale (fun t ω => J t ω i) ℱ P)
    (hJI : ∀ i T, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiItoDiffusion (X t ω i)) T ∧
      (fun ω => J T ω i) =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (hEq : ∀ᵐ ω ∂P, ∀ t i, X t ω i = X 0 ω i + J t ω i +
      ∫ r in Ioc (0 : ℝ) (t : ℝ), jacobiItoDrift n a b θ (X r.toNNReal ω) i)
    (T : ℝ≥0) :
    Integrable (fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ),
      ∑ i, |jacobiItoDrift n a b θ (X r.toNNReal ω) i|) P ∧
      (∫ ω, (∫ r in Ioc (0 : ℝ) (T : ℝ),
        ∑ i, |jacobiItoDrift n a b θ (X r.toNNReal ω) i|) ∂P) ≤
          2 * (∑ i : Fin n, jacobiTraceWeight i) + jacobiUniformDriftConstant n a b θ * T := by
  apply jacobi_source_uniform_drift_L1 P n a b θ hθ X J
    (fun t => ((hXa t).mono (ℱ.le t)).aestronglyMeasurable) hXc hXcube hXstrict
    (fun i t => (hJmart i).integrable t) _ hEq T
  intro i t
  exact ito_terminal_characterization_zero_mean (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i)
    (fun t ω => jacobiItoDiffusion (X t ω i)) (fun t ω => J t ω i) (hJmart i) (hJI i) t

lemma jacobiPairTrace_measurable (n : ℕ) :
    Measurable (jacobiPairTrace n) := by
  unfold jacobiPairTrace jacobiPositivePairRatio
  fun_prop

lemma jacobiPairTrace_continuous_along {α : Type*} [TopologicalSpace α]
    (n : ℕ) (X : α → Fin n → ℝ) (hXc : Continuous X)
    (hXs : ∀ t, Function.Injective (X t)) :
    Continuous (fun t => jacobiPairTrace n (X t)) := by
  have hcoord (j : Fin n) : Continuous (fun t => X t j) := (continuous_apply j).comp hXc
  unfold jacobiPairTrace jacobiPositivePairRatio
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j hj
  exact (((hcoord i).mul (continuous_const.sub (hcoord i))).add
    ((hcoord j).mul (continuous_const.sub (hcoord j)))).div
    (((hcoord i).sub (hcoord j)).abs) (fun t => abs_ne_zero.mpr
      (sub_ne_zero.mpr ((hXs t).ne (Finset.mem_filter.mp hj).2.ne)))

lemma jacobiPairTrace_le_drift_abs (n : ℕ) (a b θ : ℝ) (hθ : (1 / 2 : ℝ) ≤ θ)
    (x : Fin n → ℝ) (hx : StrictMono x) (hxcube : x ∈ Icc (0 : Fin n → ℝ) 1) :
    jacobiPairTrace n x ≤ (n : ℝ) * (∑ i, |jacobiItoDrift n a b θ x i|) +
      2 * θ * (∑ i : Fin n, jacobiTraceWeight i) * (|a| + |a + b| + n) := by
  have hθn : 0 ≤ θ := by linarith
  have hθone : 1 ≤ 2 * θ := by linarith
  have hpair := le_mul_of_one_le_left (jacobiPairTrace_nonneg n x hxcube) hθone
  have hsource := jacobi_positive_pair_trace_le_source_trace n a b θ hθn x hx hxcube
  have hw (i : Fin n) : jacobiTraceWeight i ≤ n := by
    have hi : i.val + 1 ≤ n := i.isLt
    dsimp only [jacobiTraceWeight]
    exact_mod_cast hi
  have hsum : (∑ i, jacobiTraceWeight i * jacobiItoDrift n a b θ x i) ≤
      (n : ℝ) * ∑ i, |jacobiItoDrift n a b θ x i| := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (jacobiTraceWeight_nonneg i)).trans
      (mul_le_mul_of_nonneg_right (hw i) (abs_nonneg _))
  exact hpair.trans (hsource.trans (add_le_add hsum (le_refl _)))

set_option backward.isDefEq.respectTransparency false in
lemma jacobi_source_uniform_pair_L1 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ) (a b θ : ℝ) (hθ : (1 / 2 : ℝ) ≤ θ)
    (X J : ℝ≥0 → Ω → Fin n → ℝ)
    (hXm : ∀ t, AEStronglyMeasurable (X t) P)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hXcube : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (hXstrict : ∀ᵐ ω ∂P, ∀ t, StrictMono (X t ω))
    (hJi : ∀ i t, Integrable (fun ω => J t ω i) P)
    (hJmean : ∀ i t, (∫ ω, J t ω i ∂P) = 0)
    (hEq : ∀ᵐ ω ∂P, ∀ t i, X t ω i = X 0 ω i + J t ω i +
      ∫ r in Ioc (0 : ℝ) (t : ℝ), jacobiItoDrift n a b θ (X r.toNNReal ω) i)
    (T : ℝ≥0) :
    Integrable (fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ), jacobiPairTrace n (X r.toNNReal ω)) P ∧
      (∫ ω, (∫ r in Ioc (0 : ℝ) (T : ℝ), jacobiPairTrace n (X r.toNNReal ω)) ∂P) ≤
        (n : ℝ) * (2 * (∑ i : Fin n, jacobiTraceWeight i) + jacobiUniformDriftConstant n a b θ * T) +
          (2 * θ * (∑ i : Fin n, jacobiTraceWeight i) * (|a| + |a + b| + n)) * T := by
  have hθn : 0 ≤ θ := by linarith
  obtain ⟨hAi, hAb⟩ := jacobi_source_uniform_drift_L1 P n a b θ hθn X J hXm
    hXc hXcube hXstrict hJi hJmean hEq T
  let A := fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ), ∑ i, |jacobiItoDrift n a b θ (X r.toNNReal ω) i|
  let Q := fun t ω => jacobiPairTrace n (X t ω)
  let D := fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ), Q r.toNNReal ω
  let K := 2 * θ * (∑ i : Fin n, jacobiTraceWeight i) * (|a| + |a + b| + n)
  have hQc : ∀ᵐ ω ∂P, Continuous (fun t => Q t ω) := by
    filter_upwards [hXc, hXstrict] with ω hc hs
    exact jacobiPairTrace_continuous_along n _ hc (fun t => (hs t).injective)
  have hQm (t) : AEStronglyMeasurable (Q t) P :=
    ((jacobiPairTrace_measurable n).comp_aemeasurable (hXm t).aemeasurable).aestronglyMeasurable
  have hDm := continuous_process_time_integral_aestronglyMeasurable P Q hQm hQc T
  have hDn : ∀ᵐ ω ∂P, 0 ≤ D ω := by
    filter_upwards [hXcube] with ω hc
    exact integral_nonneg fun r => jacobiPairTrace_nonneg n _ (hc _)
  have hbound : ∀ᵐ ω ∂P, D ω ≤ (n : ℝ) * A ω + K * T := by
    filter_upwards [hXc, hXcube, hXstrict] with ω hc hcube hs
    have hQcont := (jacobiPairTrace_continuous_along n _ hc (fun t => (hs t).injective)).comp
      continuous_real_toNNReal
    have hQi := (intervalIntegrable_iff_integrableOn_Ioc_of_le (μ := volume) T.coe_nonneg).mp
      (hQcont.intervalIntegrable 0 T)
    have hbi (i : Fin n) : IntegrableOn (fun r : ℝ => |jacobiItoDrift n a b θ (X r.toNNReal ω) i|)
        (Ioc (0 : ℝ) (T : ℝ)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
        ((((jacobiItoDrift_continuous_along n a b θ _ hc (fun t => (hs t).injective) i).comp
          continuous_real_toNNReal).abs).intervalIntegrable 0 T)
    have hHi := integrable_finsetSum Finset.univ fun i _ => hbi i
    have hh := integral_mono_ae hQi ((hHi.const_mul (n : ℝ)).add
      (integrableOn_const (C := K) measure_Ioc_lt_top.ne))
      (Eventually.of_forall fun r => jacobiPairTrace_le_drift_abs n a b θ hθ
        (X r.toNNReal ω) (hs _) (hcube _))
    simp only [Pi.add_apply] at hh
    rw [integral_add (hHi.const_mul (n : ℝ)) (integrableOn_const (C := K) measure_Ioc_lt_top.ne),
      integral_const_mul, setIntegral_const, Real.volume_real_Ioc_of_le T.coe_nonneg] at hh
    simpa only [sub_zero, smul_eq_mul, mul_comm, D, Q, A, Function.comp_apply] using hh
  have hRi : Integrable (fun ω => (n : ℝ) * A ω + K * T) P :=
    (hAi.const_mul (n : ℝ)).add (integrable_const (K * T))
  have hDi : Integrable D P := hRi.mono' hDm (by
    filter_upwards [hDn, hbound] with ω hn hb
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    exact hb)
  refine ⟨hDi, ?_⟩
  have he := integral_mono_ae hDi hRi hbound
  rw [integral_add (hAi.const_mul (n : ℝ)) (integrable_const (K * (T : ℝ))),
    integral_const_mul] at he
  have hh := mul_le_mul_of_nonneg_left hAb (show (0 : ℝ) ≤ n by positivity)
  simp only [integral_const, probReal_univ, one_smul] at he
  exact he.trans (add_le_add hh (le_refl _))

end LaguerreGeneral.Internal
