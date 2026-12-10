module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianRestartDeterministic
public import Mathlib.Probability.Process.Stopping

/-! Restart at a countable-range stopping clock by disjoint actual clock fibres. -/

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Function

namespace InterlacingDiffusions.Stochastic

/-- Evaluating the recentered path at a measurable countable-range clock is
measurable on the raw path product. -/
theorem brownianFuture_measurable_of_countable_range
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [Sub E] [MeasurableSub₂ E]
    {B : ℝ≥0 → Ω → E} (hBm : ∀ t, Measurable (B t))
    {r : Ω → ℝ≥0} (hr : Measurable r) (hcnt : (range r).Countable) :
    Measurable (brownianFuture B r) := by
  let : Countable (range r) := hcnt.to_subtype
  let recenter : range r × Ω → ℝ≥0 → E :=
    fun p => brownianFuture B (fun _ => p.1.1) p.2
  have hR : Measurable recenter :=
    measurable_from_prod_countable_right fun s => Measurable.of_eval fun t =>
      (hBm (s.1 + t)).sub (hBm s.1)
  have hpair : Measurable (fun ω => ((⟨r ω, mem_range_self ω⟩ : range r), ω)) :=
    hr.subtype_mk.prodMk measurable_id
  exact hR.comp hpair

/-- Stopping at a finite-valued clock gives a measurable nonnegative time. -/
theorem stopping_time_nnreal_measurable
    {Ω : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 m}
    {r : Ω → ℝ≥0} (ht : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0))) :
    Measurable r := by
  refine measurable_of_Iic fun t => ?_
  have h := ℱ.le t _ (ht t)
  simpa only [preimage, mem_Iic, WithTop.coe_le_coe] using h

/-- A process with stationary deterministic future laws and deterministic
future-past independence has the same conditional future law at every
countable-range stopping time. The event belongs to the actual stopped
sigma algebra of the supplied filtration. -/
theorem brownianFuture_map_restrict_countable
    {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace E] [Sub E] [MeasurableSub₂ E]
    {ℱ : Filtration ℝ≥0 m} {B : ℝ≥0 → Ω → E}
    (hBm : ∀ t, Measurable (B t))
    (hLaw : ∀ a : ℝ≥0, IdentDistrib (brownianFuture B (fun _ => a)) (fun ω t => B t ω) P P)
    (hInd : ∀ a : ℝ≥0,
      Indep (MeasurableSpace.comap (brownianFuture B (fun _ => a)) inferInstance) (ℱ a) P)
    {r : Ω → ℝ≥0} (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)))
    (hcnt : (range r).Countable) {A : Set Ω} (hA : MeasurableSet[hr.measurableSpace] A) :
    (P.restrict A).map (brownianFuture B r) = P A • P.map (fun ω t => B t ω) := by
  classical
  let : Countable (range r) := hcnt.to_subtype
  let X := brownianFuture B r
  let Y (a : ℝ≥0) := brownianFuture B (fun _ => a)
  let D (a : range r) : Set Ω := A ∩ {ω | (r ω : WithTop ℝ≥0) = a.1}
  have hD (a : range r) : MeasurableSet[ℱ a.1] (D a) :=
    (hr.measurableSet_inter_eq_iff A a.1).mp (hA.inter (hr.measurableSet_eq' a.1))
  have hDm (a : range r) : MeasurableSet (D a) := ℱ.le _ _ (hD a)
  have hXm : Measurable X :=
    brownianFuture_measurable_of_countable_range hBm (stopping_time_nnreal_measurable hr) hcnt
  have hYm (a : ℝ≥0) : Measurable (Y a) := Measurable.of_eval fun t =>
    (hBm (a + t)).sub (hBm a)
  have hDis : Pairwise (Disjoint on D) := by
    intro a b hab
    refine Set.disjoint_left.mpr fun ω ha hb => ?_
    have h₁ : (r ω : WithTop ℝ≥0) = a.1 := ha.2
    have h₂ : (r ω : WithTop ℝ≥0) = b.1 := hb.2
    exact hab (Subtype.ext (WithTop.coe_injective (h₁.symm.trans h₂)))
  have hUD : (⋃ a, D a) = A := by
    ext ω
    constructor
    · intro h
      obtain ⟨a, ha⟩ := mem_iUnion.mp h
      exact ha.1
    · intro h
      exact mem_iUnion.mpr ⟨⟨r ω, mem_range_self ω⟩, h, rfl⟩
  ext U hU
  have hPiece (a : range r) : (X ⁻¹' U) ∩ D a = (Y a.1 ⁻¹' U) ∩ D a := by
    ext ω
    simp only [mem_inter_iff, mem_preimage, and_congr_left_iff]
    intro h
    have ht : r ω = a.1 := WithTop.coe_injective h.2
    change (fun t => B (r ω + t) ω - B (r ω) ω) ∈ U ↔
      (fun t => B (a.1 + t) ω - B a.1 ω) ∈ U
    rw [ht]
  have hP (a : range r) :
      P ((X ⁻¹' U) ∩ D a) = P (D a) * (P.map (fun ω t => B t ω)) U := by
    rw [hPiece]
    have hmPre : MeasurableSet[MeasurableSpace.comap (Y a.1) inferInstance] (Y a.1 ⁻¹' U) :=
      ⟨U, hU, rfl⟩
    rw [((hInd a.1).indepSet_of_measurableSet hmPre (hD a)).measure_inter_eq_mul,
      ← Measure.map_apply (hYm a.1) hU, (hLaw a.1).map_eq, mul_comm]
  have hInterDis : Pairwise (Disjoint on fun a => (X ⁻¹' U) ∩ D a) :=
    fun a b hab => (hDis hab).mono inter_subset_right inter_subset_right
  change (P.restrict A).map X U = _
  rw [Measure.map_apply hXm hU, Measure.restrict_apply (hXm hU),
    ← hUD, inter_iUnion, measure_iUnion hInterDis (fun a => (hXm hU).inter (hDm a))]
  simp_rw [hP]
  rw [ENNReal.tsum_mul_right, ← measure_iUnion hDis hDm, Measure.smul_apply, smul_eq_mul]

end InterlacingDiffusions.Stochastic
