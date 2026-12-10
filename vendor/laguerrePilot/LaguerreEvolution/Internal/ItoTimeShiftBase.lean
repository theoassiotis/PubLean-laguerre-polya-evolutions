module

/- The time-shift and locality argument follows MatrixBougerol.CanonicalItoTimeShiftBase.
The bounded terminal bridge uses the bundled LaguerreEvolution primitives
without the full L² extension. 
-/

public import LaguerreEvolution.Internal.ContinuousLocalItoObject
public import LaguerreEvolution.Internal.RealL2DominatedConvergence

import Mathlib.Tactic

/-! Deterministic time shifts of the actual filtered Brownian model and of
actual finite predictable integrals. No SDE or stochastic-integral shift
identity is an assumption. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace LaguerreGeneral.Internal.ItoTimeShift

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Literal shifted filtration t ↦ ℱ(s+t). -/
def shiftedFiltration (ℱ : Filtration ℝ≥0 mΩ) (s : ℝ≥0) : Filtration ℝ≥0 mΩ where
  seq t := ℱ (s+t)
  mono' _ _ h := ℱ.mono (add_le_add le_rfl h)
  le' t := ℱ.le (s+t)

def shiftedBrownian (B : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) : ℝ≥0 → Ω → ℝ :=
  fun t ω => B (s+t) ω - B s ω

def shiftedIntegrand (K : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) : ℝ≥0 → Ω → ℝ :=
  fun t ω => K (s+t) ω

lemma shiftedBrownian_isBrownian {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (s : ℝ≥0) : IsBrownianReal (shiftedBrownian B s) P := hB.shift s

lemma shiftedIntegrand_adapted (ℱ : Filtration ℝ≥0 mΩ) (K : ℝ≥0 → Ω → ℝ)
    (hKa : StronglyAdapted ℱ K) (s : ℝ≥0) :
    StronglyAdapted (shiftedFiltration ℱ s) (shiftedIntegrand K s) := fun t => hKa (s+t)

lemma shiftedIntegrand_continuous {P : Measure Ω} (K : ℝ≥0 → Ω → ℝ)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (s : ℝ≥0) :
    ∀ᵐ ω ∂P, Continuous (fun t => shiftedIntegrand K s t ω) :=
  hKc.mono fun _ hc => hc.comp (continuous_const.add continuous_id)

lemma shiftedBrownian_adapted (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ)
    (hBa : StronglyAdapted ℱ B) (s : ℝ≥0) :
    StronglyAdapted (shiftedFiltration ℱ s) (shiftedBrownian B s) := fun t =>
  (hBa (s+t)).sub ((hBa s).mono (ℱ.mono (le_add_of_nonneg_right t.coe_nonneg)))

lemma shiftedBrownian_increment_indep {P : Measure Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (B : ℝ≥0 → Ω → ℝ)
    (hind : ∀ u v, u ≤ v → Indep
      (MeasurableSpace.comap (fun ω => B v ω - B u ω) inferInstance) (ℱ u) P)
    (s : ℝ≥0) (u v : ℝ≥0) (huv : u ≤ v) :
    Indep (MeasurableSpace.comap
      (fun ω => shiftedBrownian B s v ω - shiftedBrownian B s u ω) inferInstance)
      (shiftedFiltration ℱ s u) P := by
  have he : (fun ω => shiftedBrownian B s v ω - shiftedBrownian B s u ω) =
      (fun ω => B (s+v) ω - B (s+u) ω) := by funext ω; unfold shiftedBrownian; ring
  rw [he]
  exact hind (s+u) (s+v) (add_le_add le_rfl huv)

/-- Translate a genuine predictable interval; its coefficient is unchanged. -/
def translateInterval {P : Measure Ω} (ℱ : Filtration ℝ≥0 mΩ) (s : ℝ≥0)
    (q : PredictableInterval (shiftedFiltration ℱ s) P) : PredictableInterval ℱ P where
  start := s+q.start
  stop := s+q.stop
  ordered := add_le_add le_rfl q.ordered
  coefficient := q.coefficient
  measurable := q.measurable
  squareIntegrable := q.squareIntegrable

lemma translateInterval_function {P : Measure Ω} (ℱ : Filtration ℝ≥0 mΩ) (s : ℝ≥0)
    (q : PredictableInterval (shiftedFiltration ℱ s) P) (z : ℝ × Ω) :
    predictableIntervalFunction (translateInterval ℱ s q) z =
      predictableIntervalFunction q (z.1-(s:ℝ), z.2) := by
  have hm : z.1 ∈ Ioc ((s+q.start : ℝ≥0) : ℝ) ((s+q.stop : ℝ≥0) : ℝ) ↔
      z.1-(s:ℝ) ∈ Ioc (q.start : ℝ) (q.stop : ℝ) := by
    simp only [mem_Ioc, NNReal.coe_add]
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  by_cases hz : z.1-(s:ℝ) ∈ Ioc (q.start : ℝ) (q.stop : ℝ)
  · simp only [predictableIntervalFunction, translateInterval, indicator_of_mem hz,
      indicator_of_mem (hm.mpr hz)]
  · simp only [predictableIntervalFunction, translateInterval, indicator_of_notMem hz,
      indicator_of_notMem (mt hm.mp hz)]

noncomputable def translateCombination {P : Measure Ω} (ℱ : Filtration ℝ≥0 mΩ) (s : ℝ≥0) :
    (PredictableInterval (shiftedFiltration ℱ s) P →₀ ℝ) →ₗ[ℝ] (PredictableInterval ℱ P →₀ ℝ) :=
  Finsupp.linearCombination ℝ (fun q => Finsupp.single (translateInterval ℱ s q) 1)

lemma translateCombination_input {P : Measure Ω} (ℱ : Filtration ℝ≥0 mΩ) (s : ℝ≥0)
    (x : PredictableInterval (shiftedFiltration ℱ s) P →₀ ℝ) (z : ℝ × Ω) :
    intervalInputFunctionCombination ℱ P (translateCombination ℱ s x) z =
      intervalInputFunctionCombination (shiftedFiltration ℱ s) P x (z.1-(s:ℝ),z.2) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero, Pi.zero_apply]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | single q c =>
      simp only [translateCombination, intervalInputFunctionCombination,
        Finsupp.linearCombination_single, map_smul,
        Pi.smul_apply, smul_eq_mul, one_mul]
      rw [translateInterval_function]

lemma translateCombination_integral {P : Measure Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (B : ℝ≥0 → Ω → ℝ) (s : ℝ≥0)
    (x : PredictableInterval (shiftedFiltration ℱ s) P →₀ ℝ) :
    intervalIntegralFunctionCombination B ℱ P (translateCombination ℱ s x) =
      intervalIntegralFunctionCombination (shiftedBrownian B s) (shiftedFiltration ℱ s) P x := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single q c =>
      simp only [translateCombination, intervalIntegralFunctionCombination,
        Finsupp.linearCombination_single, map_smul]
      funext ω
      simp only [translateInterval, shiftedBrownian, Pi.smul_apply, smul_eq_mul, one_mul]
      ring

/-- Exact shift identity for the actual terminal isometry on finite inputs. -/
theorem translated_terminal_finite {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ u v, u ≤ v → Indep
      (MeasurableSpace.comap (fun ω => B v ω - B u ω) inferInstance) (ℱ u) P)
    (s : ℝ≥0) (x : PredictableInterval (shiftedFiltration ℱ s) P →₀ ℝ) :
    itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind
        (intervalInputInClosure ℱ P (translateCombination ℱ s x)) =ᵐ[P]
      itoTerminalIsometry (shiftedBrownian_isBrownian hB s).toIsPreBrownianReal
        (shiftedFiltration ℱ s) (shiftedBrownian_adapted ℱ B hBa s)
        (shiftedBrownian_increment_indep ℱ B hind s)
        (intervalInputInClosure (shiftedFiltration ℱ s) P x) := by
  rw [itoTerminalIsometry_on_finite, itoTerminalIsometry_on_finite]
  have he : intervalIntegralFunctionCombination B ℱ P (translateCombination ℱ s x) =ᵐ[P]
      intervalIntegralFunctionCombination (shiftedBrownian B s) (shiftedFiltration ℱ s) P x :=
    Filter.Eventually.of_forall fun ω => congrFun (translateCombination_integral ℱ B s x) ω
  exact (intervalIntegralCombination_coeFn hB.toIsPreBrownianReal ℱ hind _).trans
    (he.trans (intervalIntegralCombination_coeFn (shiftedBrownian_isBrownian hB s).toIsPreBrownianReal
      (shiftedFiltration ℱ s) (shiftedBrownian_increment_indep ℱ B hind s) x).symm)

/-- Translation of the actual horizon integrand is exactly an original-time increment. -/
lemma horizon_difference_shift (K : ℝ≥0 → Ω → ℝ) (s T : ℝ≥0) (z : ℝ × Ω) :
    horizonIntegrand K (s+T) z - horizonIntegrand K s z =
      horizonIntegrand (shiftedIntegrand K s) T (z.1-(s:ℝ),z.2) := by
  by_cases h0 : 0 < z.1
  · by_cases hs : z.1 ≤ (s : ℝ)
    · have hst : z.1 ≤ ((s+T : ℝ≥0) : ℝ) := by exact_mod_cast hs.trans (le_add_of_nonneg_right T.coe_nonneg)
      have hd : ¬(0 < z.1-(s:ℝ) ∧ z.1-(s:ℝ) ≤ T) := by intro h; linarith [h.1]
      have hstSet : z ∈ itoTimeWindow (s+T) := ⟨h0,hst⟩
      have hsSet : z ∈ itoTimeWindow s := ⟨h0,hs⟩
      have hdSet : (z.1-(s:ℝ),z.2) ∉ itoTimeWindow T := hd
      simp only [horizonIntegrand, indicator_of_mem hstSet, indicator_of_mem hsSet,
        indicator_of_notMem hdSet, sub_self]
    · have hs' : (s : ℝ) < z.1 := lt_of_not_ge hs
      by_cases ht : z.1 ≤ ((s+T : ℝ≥0) : ℝ)
      · have hu : 0 ≤ z.1-(s:ℝ) := by linarith
        have hm : 0 < z.1-(s:ℝ) ∧ z.1-(s:ℝ) ≤ T := by
          simp only [NNReal.coe_add] at ht; constructor <;> linarith
        have hns : ¬(0 < z.1 ∧ z.1 ≤ s) := by intro h; exact hs h.2
        have htime : s + (z.1-(s:ℝ)).toNNReal = z.1.toNNReal := by
          apply NNReal.coe_injective
          simp only [NNReal.coe_add, Real.coe_toNNReal _ hu, Real.coe_toNNReal _ h0.le]
          ring
        have htSet : z ∈ itoTimeWindow (s+T) := ⟨h0,ht⟩
        have hsSet : z ∉ itoTimeWindow s := hns
        have hmSet : (z.1-(s:ℝ),z.2) ∈ itoTimeWindow T := hm
        simp only [horizonIntegrand, indicator_of_mem htSet, indicator_of_notMem hsSet,
          indicator_of_mem hmSet, sub_zero, shiftedIntegrand, htime]
      · have hns : ¬(0 < z.1 ∧ z.1 ≤ s) := by intro h; exact hs h.2
        have hnt : ¬(0 < z.1 ∧ z.1 ≤ ((s+T : ℝ≥0) : ℝ)) := by intro h; exact ht h.2
        have hnd : ¬(0 < z.1-(s:ℝ) ∧ z.1-(s:ℝ) ≤ T) := by
          intro h; apply ht; simp only [NNReal.coe_add]; linarith [h.2]
        have hsSet : z ∉ itoTimeWindow s := hns
        have htSet : z ∉ itoTimeWindow (s+T) := hnt
        have hdSet : (z.1-(s:ℝ),z.2) ∉ itoTimeWindow T := hnd
        simp only [horizonIntegrand, indicator_of_notMem hsSet, indicator_of_notMem htSet,
          indicator_of_notMem hdSet, sub_zero]
  · have hs : ¬(0 < z.1 ∧ z.1 ≤ s) := fun h => h0 h.1
    have ht : ¬(0 < z.1 ∧ z.1 ≤ ((s+T : ℝ≥0) : ℝ)) := fun h => h0 h.1
    have hd : ¬(0 < z.1-(s:ℝ) ∧ z.1-(s:ℝ) ≤ T) := by intro h; have := s.coe_nonneg; linarith [h.1]
    have hsSet : z ∉ itoTimeWindow s := hs
    have htSet : z ∉ itoTimeWindow (s+T) := ht
    have hdSet : (z.1-(s:ℝ),z.2) ∉ itoTimeWindow T := hd
    simp only [horizonIntegrand, indicator_of_notMem hsSet, indicator_of_notMem htSet,
      indicator_of_notMem hdSet, sub_zero]

end LaguerreGeneral.Internal.ItoTimeShift
