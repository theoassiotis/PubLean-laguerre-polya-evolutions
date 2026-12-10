module

public import InterlacingDiffusions.Stochastic.ScalarDiscountedLifetimeMeasure
import Mathlib.Tactic

/-! Absolute continuity of actual discounted lifetime occupation passes
through a countable cover by genuine earlier scalar paths. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Function
open scoped NNReal ENNReal

namespace InterlacingDiffusions.Stochastic

/-- Before the actual lifetime, each observation is covered by an actual
earlier path before its own clock. The occupation law is absolutely
continuous if every one of those stopped occupation laws is. -/
theorem scalarDiscountedLifetimeMeasure_ac_of_cover
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (Y : ℝ≥0 → Ω → ℝ) (hY : Measurable (uncurry Y))
    (τ : Ω → WithTop ℝ≥0)
    (X : ℕ → ℝ≥0 → Ω → ℝ) (hX : ∀ n, Measurable (uncurry (X n)))
    (ρ : ℕ → Ω → WithTop ℝ≥0)
    (hCover : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      ∃ n, (t : WithTop ℝ≥0) < ρ n ω ∧ Y t ω = X n t ω)
    (rate : ℝ) (hRate : 0 < rate) (m : Measure ℝ)
    (hAC : ∀ n, scalarDiscountedLifetimeMeasure P (X n) (ρ n) rate ≪ m) :
    scalarDiscountedLifetimeMeasure P Y τ rate ≪ m := by
  apply Measure.AbsolutelyContinuous.mk
  intro A hA hA0
  let μ := scalarResolventTimeMeasure rate
  let : IsFiniteMeasure μ := scalarResolventTimeMeasure_isFinite hRate
  let E := fun T : Ω → WithTop ℝ≥0 => {q : ℝ × Ω | (q.1.toNNReal : WithTop ℝ≥0) < T q.2}
  let U := fun Z : ℝ≥0 → Ω → ℝ => fun q : ℝ × Ω => Z q.1.toNNReal q.2
  have hU {Z : ℝ≥0 → Ω → ℝ} (hZ : Measurable (uncurry Z)) : Measurable (U Z) :=
    hZ.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  let D := fun n => U (X n) ⁻¹' A ∩ E (ρ n)
  have hD0 (n : ℕ) : (μ.prod P) (D n) = 0 := by
    have h := hAC n hA0
    change Measure.map (U (X n)) ((μ.prod P).restrict (E (ρ n))) A = 0 at h
    rw [Measure.map_apply (hU (hX n)) hA, Measure.restrict_apply (hA.preimage (hU (hX n)))] at h
    exact h
  obtain ⟨N,hN,hNm,hN0⟩ := exists_measurable_superset P
    {ω | ¬ ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      ∃ n, (t : WithTop ℝ≥0) < ρ n ω ∧ Y t ω = X n t ω}
  have hmem : P N = 0 := hN0.trans (ae_iff.mp hCover)
  have hProd : (μ.prod P) ((univ : Set ℝ) ×ˢ N) = 0 := by rw [Measure.prod_prod, hmem, mul_zero]
  have hAll : (μ.prod P) ((⋃ n, D n) ∪ ((univ : Set ℝ) ×ˢ N)) = 0 :=
    measure_union_null (measure_iUnion_null hD0) hProd
  change Measure.map (U Y) ((μ.prod P).restrict (E τ)) A = 0
  rw [Measure.map_apply (hU hY) hA, Measure.restrict_apply (hA.preimage (hU hY))]
  apply measure_mono_null _ hAll
  intro q hq
  by_cases hn : q.2 ∈ N
  · exact Or.inr ⟨mem_univ _,hn⟩
  · have hc : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ q.2 →
        ∃ n, (t : WithTop ℝ≥0) < ρ n q.2 ∧ Y t q.2 = X n t q.2 := by
      by_contra hbad
      exact hn (hN hbad)
    obtain ⟨n,ht,he⟩ := hc q.1.toNNReal hq.2
    apply Or.inl
    apply mem_iUnion.mpr
    refine ⟨n, ?_,ht⟩
    change X n q.1.toNNReal q.2 ∈ A
    rw [← he]
    exact hq.1

end InterlacingDiffusions.Stochastic
