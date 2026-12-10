module

public import LaguerreEvolution.Internal.BoundedProcessExpectation
public import LaguerreEvolution.Internal.DriftPrimitiveMesh
public import Mathlib.Probability.Process.Adapted
import Mathlib.Tactic

/-! An original-filtration adapted version of the actual time primitive.
The literal limsup of left sums preserves adaptedness even on exceptional paths. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

noncomputable def adaptedTimePrimitive {Ω : Type*} (K : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  fun T ω => limsup (fun n => uniformTimeWeightSum K T n ω) atTop

lemma adaptedTimePrimitive_stronglyAdapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (K : ℝ≥0 → Ω → ℝ) (hK : StronglyAdapted ℱ K) :
    StronglyAdapted ℱ (adaptedTimePrimitive K) := by
  intro T
  apply Measurable.stronglyMeasurable
  apply Measurable.limsup
  intro n
  apply Finset.measurable_fun_sum
  intro i hi
  exact ((hK _).mono (ℱ.mono (uniformItoTime_le T n i (Finset.mem_range.mp hi).le))).measurable.mul_const _

lemma adaptedTimePrimitive_eq_integral {Ω : Type*} (K : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hc : Continuous (fun t => K t ω)) :
    ∀ T, adaptedTimePrimitive K T ω = ∫ r in Ioc (0 : ℝ) (T : ℝ), K r.toNNReal ω := by
  intro T
  exact (uniformTimeWeightSum_tendsto K T ω hc).limsup_eq

lemma adaptedTimePrimitive_spec {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (K : ℝ≥0 → Ω → ℝ) (hc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) :
    (∀ᵐ ω ∂P, ∀ T, adaptedTimePrimitive K T ω = ∫ r in Ioc (0 : ℝ) (T : ℝ), K r.toNNReal ω) ∧
      (∀ᵐ ω ∂P, Continuous (fun t => adaptedTimePrimitive K t ω)) := by
  constructor
  · exact hc.mono fun ω h => adaptedTimePrimitive_eq_integral K ω h
  · filter_upwards [hc] with ω hω
    have he := funext (adaptedTimePrimitive_eq_integral K ω hω)
    rw [he]
    exact timeIntegralPrimitive_continuous _ (fun s t => (hω.comp continuous_real_toNNReal).intervalIntegrable s t)

lemma adaptedTimePrimitive_zero {Ω : Type*} (K : ℝ≥0 → Ω → ℝ) : adaptedTimePrimitive K 0 = 0 := by
  funext ω
  simp only [adaptedTimePrimitive, uniformTimeWeightSum, uniformItoTime, mul_zero, zero_div,
    NNReal.coe_zero, sub_self, Finset.sum_const_zero]
  exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).limsup_eq

lemma adaptedTimePrimitive_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (K : ℝ≥0 → Ω → ℝ) (hc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (C : ℝ≥0)
    (hb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ)) :
    ∀ᵐ ω ∂P, ∀ T, ‖adaptedTimePrimitive K T ω‖ ≤ (C : ℝ) * T := by
  filter_upwards [hc, hb] with ω hcω hbω
  intro T
  rw [adaptedTimePrimitive_eq_integral K ω hcω T]
  apply le_of_tendsto (uniformTimeWeightSum_tendsto K T ω hcω).norm
  · exact Eventually.of_forall fun n => uniformTimeWeightSum_norm_le K T C ω hbω n

lemma adaptedTimePrimitive_memLp_two {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsFiniteMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (K : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted ℱ K)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (C : ℝ≥0)
    (hb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ)) (T : ℝ≥0) :
    MemLp (adaptedTimePrimitive K T) 2 P := by
  apply (memLp_const ((C : ℝ) * T)).of_le
    (((adaptedTimePrimitive_stronglyAdapted ℱ K ha) T).mono (ℱ.le T)).aestronglyMeasurable
  filter_upwards [adaptedTimePrimitive_bound P K hc C hb] with ω hω
  simpa only [Real.norm_of_nonneg (mul_nonneg C.coe_nonneg T.coe_nonneg)] using hω T

end LaguerreGeneral.Internal
