module

public import LaguerreEvolution.Internal.PredictableStepApproximation
public import LaguerreEvolution.Internal.RealL2DominatedConvergence
import Mathlib.Tactic

/-! Actual finite-horizon predictable step density for bounded, a.s. continuous,
strongly adapted real integrands. No joint measurability premise is needed. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

namespace LaguerreGeneral.Internal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

lemma boundedAdapted_memLp_two (ℱ : Filtration ℝ≥0 mΩ) (H : ℝ≥0 → Ω → ℝ)
    (hadp : StronglyAdapted ℱ H) (C : ℝ≥0)
    (hbound : ∀ᵐ ω ∂P, ∀ t, ‖H t ω‖ ≤ (C : ℝ)) (t : ℝ≥0) : MemLp (H t) 2 P :=
  MemLp.of_bound ((hadp t).mono (ℱ.le t)).aestronglyMeasurable C
    (hbound.mono fun _ h => h t)

noncomputable def predictableStepInterval (ℱ : Filtration ℝ≥0 mΩ) (H : ℝ≥0 → Ω → ℝ)
    (hadp : StronglyAdapted ℱ H) (h2 : ∀ t, MemLp (H t) 2 P)
    (T : ℝ≥0) (n k : ℕ) : PredictableInterval ℱ P :=
  ⟨uniformItoTime T n k, uniformItoTime T n (k + 1),
    uniformItoTime_mono T n k.le_succ, H (uniformItoTime T n k), hadp _, h2 _⟩

noncomputable def predictableStepCombination (ℱ : Filtration ℝ≥0 mΩ) (H : ℝ≥0 → Ω → ℝ)
    (hadp : StronglyAdapted ℱ H) (h2 : ∀ t, MemLp (H t) 2 P) (T : ℝ≥0) (n : ℕ) :
    PredictableInterval ℱ P →₀ ℝ :=
  ∑ k ∈ Finset.range (n + 1), Finsupp.single (predictableStepInterval ℱ H hadp h2 T n k) 1

lemma predictableStepCombination_coeFn (ℱ : Filtration ℝ≥0 mΩ) (H : ℝ≥0 → Ω → ℝ)
    (hadp : StronglyAdapted ℱ H) (h2 : ∀ t, MemLp (H t) 2 P) (T : ℝ≥0) (n : ℕ) :
    (intervalInputCombination ℱ P (predictableStepCombination ℱ H hadp h2 T n) : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
      predictableStepFunction H T n := by
  apply (intervalInputCombination_coeFn ℱ P _).trans
  exact Filter.Eventually.of_forall fun z => by
    simp only [predictableStepCombination, intervalInputFunctionCombination, map_sum,
      Finsupp.linearCombination_single, one_smul, Finset.sum_apply]
    rfl

lemma predictableStepFunction_memLp_two (ℱ : Filtration ℝ≥0 mΩ) (H : ℝ≥0 → Ω → ℝ)
    (hadp : StronglyAdapted ℱ H) (h2 : ∀ t, MemLp (H t) 2 P) (T : ℝ≥0) (n : ℕ) :
    MemLp (predictableStepFunction H T n) 2 (volume.prod P) :=
  (Lp.memLp (intervalInputCombination ℱ P (predictableStepCombination ℱ H hadp h2 T n))).ae_eq
    (predictableStepCombination_coeFn ℱ H hadp h2 T n)

lemma itoTimeWindow_measure_ne_top (T : ℝ≥0) :
    (volume.prod P) (itoTimeWindow T) ≠ ∞ := by
  rw [itoTimeWindow, ← prod_univ, Measure.prod_prod, measure_univ, mul_one, Real.volume_Ioc]
  exact ENNReal.ofReal_ne_top

lemma horizonBound_memLp_two (T C : ℝ≥0) :
    MemLp ((itoTimeWindow (Ω := Ω) T).indicator (fun _ => (C : ℝ))) 2 (volume.prod P) :=
  memLp_indicator_const 2 (itoTimeWindow_measurable T).nullMeasurableSet (C : ℝ)
    (Or.inr (itoTimeWindow_measure_ne_top T))

omit [IsProbabilityMeasure P] in
lemma predictableStepFunction_tendsto_ae (H : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t => H t ω)) :
    ∀ᵐ z ∂volume.prod P, Tendsto (fun n => predictableStepFunction H T n z) atTop
      (nhds (horizonIntegrand H T z)) := by
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := volume) (ν := P)).ae hcont] with z hz
  exact predictableStepFunction_tendsto H T z hz

lemma horizonIntegrand_L2_approximation (ℱ : Filtration ℝ≥0 mΩ) (H : ℝ≥0 → Ω → ℝ)
    (hadp : StronglyAdapted ℱ H) (hcont : ∀ᵐ ω ∂P, Continuous (fun t => H t ω))
    (C T : ℝ≥0) (hbound : ∀ᵐ ω ∂P, ∀ t, ‖H t ω‖ ≤ (C : ℝ)) :
    ∃ hH : MemLp (horizonIntegrand H T) 2 (volume.prod P),
      Tendsto (fun n => intervalInputCombination ℱ P
        (predictableStepCombination ℱ H hadp (boundedAdapted_memLp_two ℱ H hadp C hbound) T n))
        atTop (nhds (hH.toLp (horizonIntegrand H T))) := by
  let h2 := boundedAdapted_memLp_two ℱ H hadp C hbound
  let hs := predictableStepFunction_memLp_two ℱ H hadp h2 T
  obtain ⟨hH, hconv⟩ := realL2_dominated_limit (predictableStepFunction H T)
    (horizonIntegrand H T) ((itoTimeWindow T).indicator (fun _ => (C : ℝ))) hs
    (horizonBound_memLp_two T C) (fun n => by
      filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := volume) (ν := P)).ae hbound] with z hz
      have hb := predictableStepFunction_bound H T C n z hz
      exact hb.trans (le_abs_self _)) (predictableStepFunction_tendsto_ae H T hcont)
  refine ⟨hH, hconv.congr' (Filter.Eventually.of_forall fun n => ?_)⟩
  apply Lp.ext
  exact (hs n).coeFn_toLp.trans (predictableStepCombination_coeFn ℱ H hadp h2 T n).symm

lemma horizonIntegrand_memLp_two (ℱ : Filtration ℝ≥0 mΩ) (H : ℝ≥0 → Ω → ℝ)
    (hadp : StronglyAdapted ℱ H) (hcont : ∀ᵐ ω ∂P, Continuous (fun t => H t ω))
    (C T : ℝ≥0) (hbound : ∀ᵐ ω ∂P, ∀ t, ‖H t ω‖ ≤ (C : ℝ)) :
    MemLp (horizonIntegrand H T) 2 (volume.prod P) :=
  (horizonIntegrand_L2_approximation ℱ H hadp hcont C T hbound).choose

lemma horizonIntegrand_mem_predictableL2Closure (ℱ : Filtration ℝ≥0 mΩ) (H : ℝ≥0 → Ω → ℝ)
    (hadp : StronglyAdapted ℱ H) (hcont : ∀ᵐ ω ∂P, Continuous (fun t => H t ω))
    (C T : ℝ≥0) (hbound : ∀ᵐ ω ∂P, ∀ t, ‖H t ω‖ ≤ (C : ℝ)) :
    (horizonIntegrand_memLp_two ℱ H hadp hcont C T hbound).toLp (horizonIntegrand H T) ∈
      predictableL2Closure ℱ P := by
  obtain ⟨hH, hconv⟩ := horizonIntegrand_L2_approximation ℱ H hadp hcont C T hbound
  exact (predictableL2Closure_isClosed ℱ P).mem_of_tendsto hconv
    (Filter.Eventually.of_forall fun n => Submodule.le_topologicalClosure _ ⟨_, rfl⟩)

noncomputable def continuousAdaptedInput (ℱ : Filtration ℝ≥0 mΩ) (H : ℝ≥0 → Ω → ℝ)
    (hadp : StronglyAdapted ℱ H) (hcont : ∀ᵐ ω ∂P, Continuous (fun t => H t ω))
    (C T : ℝ≥0) (hbound : ∀ᵐ ω ∂P, ∀ t, ‖H t ω‖ ≤ (C : ℝ)) : predictableL2Closure ℱ P :=
  ⟨(horizonIntegrand_memLp_two ℱ H hadp hcont C T hbound).toLp (horizonIntegrand H T),
    horizonIntegrand_mem_predictableL2Closure ℱ H hadp hcont C T hbound⟩

lemma continuousAdaptedInput_coeFn (ℱ : Filtration ℝ≥0 mΩ) (H : ℝ≥0 → Ω → ℝ)
    (hadp : StronglyAdapted ℱ H) (hcont : ∀ᵐ ω ∂P, Continuous (fun t => H t ω))
    (C T : ℝ≥0) (hbound : ∀ᵐ ω ∂P, ∀ t, ‖H t ω‖ ≤ (C : ℝ)) :
    ((continuousAdaptedInput ℱ H hadp hcont C T hbound).val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
      horizonIntegrand H T :=
  (horizonIntegrand_memLp_two ℱ H hadp hcont C T hbound).coeFn_toLp

end LaguerreGeneral.Internal
