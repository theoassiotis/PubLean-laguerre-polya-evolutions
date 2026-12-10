module

public import OrbitalBeta.Foundations.OVPointConfiguration
public import Mathlib.MeasureTheory.Integral.CompactlySupported
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Topology.Algebra.Support

/-! Actual signed point counting measures on the punctured real line.
Vague convergence is stated through the defining compactly supported continuous
integral tests; no additional topology on the space of measures is introduced. -/
@[expose] public section
noncomputable section
open Filter Set MeasureTheory
open scoped Topology BigOperators CompactlySupported
namespace OrbitalBeta.Foundations
open Draft

/-- The state space omits zero, where the limiting points may accumulate. -/
abbrev PuncturedReal := {x : ℝ // x ≠ 0}

instance : LocallyCompactSpace PuncturedReal :=
  (isOpen_ne_fun continuous_id continuous_const).locallyCompactSpace

/-- A point contributes one unit of mass unless it is zero. -/
def nonzeroPointAtom (x : ℝ) : Measure PuncturedReal :=
  if hx : x ≠ 0 then Measure.dirac ⟨x, hx⟩ else 0

instance nonzeroPointAtom_finite (x : ℝ) : IsFiniteMeasure (nonzeroPointAtom x) := by
  unfold nonzeroPointAtom
  split <;> infer_instance

/-- Finite rows retain all multiplicities and omit their zero entries. -/
def rowPointMeasure (a : Draft.Array) (n : ℕ) : Measure PuncturedReal :=
  ∑ j : Fin (n+1), nonzeroPointAtom ((a n).val j / (n+1 : ℕ))

instance rowPointMeasure_finite (a : Draft.Array) (n : ℕ) :
    IsFiniteMeasure (rowPointMeasure a n) := by
  unfold rowPointMeasure
  infer_instance

/-- The counting measure of a sequence, with zero entries omitted. -/
def sequencePointMeasure (v : ℕ → ℝ) : Measure PuncturedReal :=
  Measure.sum (fun k => nonzeroPointAtom (v k))

/-- The positive and negative boundary points, with their multiplicities. -/
def boundaryPointMeasure (ω : Omega) : Measure PuncturedReal :=
  sequencePointMeasure ω.alphaPlus + sequencePointMeasure (fun k => -ω.alphaMinus k)

/-- Every compact subset of the punctured line is separated from zero. -/
theorem compact_punctured_away_zero {K : Set PuncturedReal} (hK : IsCompact K) :
    ∃ ε > 0, ∀ x ∈ K, ε ≤ |x.val| := by
  have hclosed := (hK.image continuous_subtype_val).isClosed
  have hzero : (0 : ℝ) ∈ (Subtype.val '' K)ᶜ := by
    rintro ⟨x, _, hx⟩
    exact x.property hx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hclosed.isOpen_compl.mem_nhds hzero)
  refine ⟨ε, hε, fun x hx => le_of_not_gt fun hlt => ?_⟩
  have hxball : x.val ∈ Metric.ball (0 : ℝ) ε := by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hlt
  exact hball hxball ⟨x, hx, rfl⟩

theorem nonzeroPointAtom_apply_eq_zero {x : ℝ} {K : Set PuncturedReal}
    (hx : ∀ y ∈ K, y.val ≠ x) : nonzeroPointAtom x K = 0 := by
  classical
  unfold nonzeroPointAtom
  split_ifs with h
  · rw [Measure.dirac_apply]
    exact Set.indicator_of_notMem (fun hm => hx ⟨x,h⟩ hm rfl) _
  · simp

/-- A sequence tending to zero has only finitely many points on each compact
subset of the punctured line. -/
theorem sequencePointMeasure_finiteOnCompacts {v : ℕ → ℝ}
    (hv : Tendsto v atTop (𝓝 0)) : IsFiniteMeasureOnCompacts (sequencePointMeasure v) := by
  classical
  constructor
  intro K hK
  obtain ⟨ε, hε, hsep⟩ := compact_punctured_away_zero hK
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hv) ε hε)
  have htail : ∀ k, k ∉ Finset.range N → nonzeroPointAtom (v k) K = 0 := by
    intro k hk
    apply nonzeroPointAtom_apply_eq_zero
    intro y hy heq
    have hkN : N ≤ k := Nat.le_of_not_lt (by simpa using hk)
    have hsmall : |v k| < ε := by simpa [Real.dist_eq] using hN k hkN
    exact (not_lt_of_ge (hsep y hy)) (heq ▸ hsmall)
  rw [sequencePointMeasure, Measure.sum_apply_of_countable, tsum_eq_sum htail]
  exact ENNReal.sum_lt_top.mpr (fun k _ => measure_lt_top _ _)

instance boundaryPointMeasure_finiteOnCompacts (ω : Omega) :
    IsFiniteMeasureOnCompacts (boundaryPointMeasure ω) := by
  have hp := sequencePointMeasure_finiteOnCompacts
    (tendsto_zero_of_nonneg_square_summable ω.plus_nonneg ω.plus_sq_summable)
  have hm := sequencePointMeasure_finiteOnCompacts
    (by simpa using (tendsto_zero_of_nonneg_square_summable ω.minus_nonneg ω.minus_sq_summable).neg)
  constructor
  intro K hK
  rw [boundaryPointMeasure, Measure.add_apply]
  exact ENNReal.add_lt_top.mpr ⟨hp.lt_top_of_isCompact hK, hm.lt_top_of_isCompact hK⟩

instance boundaryPointMeasure_locallyFinite (ω : Omega) :
    IsLocallyFiniteMeasure (boundaryPointMeasure ω) := inferInstance

/-- Extension by zero of a test on the punctured line. -/
def puncturedTestExtension (f : C_c(PuncturedReal, ℝ)) : ℝ → ℝ :=
  Function.extend Subtype.val f 0

@[simp] theorem puncturedTestExtension_coe (f : C_c(PuncturedReal, ℝ)) (x : PuncturedReal) :
    puncturedTestExtension f x.val = f x :=
  Subtype.val_injective.extend_apply f 0 x

@[simp] theorem puncturedTestExtension_zero (f : C_c(PuncturedReal, ℝ)) :
    puncturedTestExtension f 0 = 0 := by
  apply Function.extend_apply'
  rintro ⟨x, hx⟩
  exact x.property hx

theorem continuous_puncturedTestExtension (f : C_c(PuncturedReal, ℝ)) :
    Continuous (puncturedTestExtension f) :=
  HasCompactSupport.continuous_extend_zero (isOpen_ne_fun continuous_id continuous_const)
    f.continuous f.hasCompactSupport

theorem puncturedTestExtension_away_zero (f : C_c(PuncturedReal, ℝ)) :
    ∃ ε > 0, ∀ x, |x| < ε → puncturedTestExtension f x = 0 := by
  obtain ⟨ε, hε, hsep⟩ := compact_punctured_away_zero f.hasCompactSupport
  refine ⟨ε, hε, fun x hx => ?_⟩
  by_cases hx0 : x = 0
  · simp [hx0]
  · have hout : (⟨x,hx0⟩ : PuncturedReal) ∉ tsupport f := by
      intro hm
      exact (not_lt_of_ge (hsep ⟨x,hx0⟩ hm)) hx
    rw [show x = (⟨x,hx0⟩ : PuncturedReal).val from rfl, puncturedTestExtension_coe]
    exact image_eq_zero_of_notMem_tsupport hout

theorem integral_nonzeroPointAtom (f : C_c(PuncturedReal, ℝ)) (x : ℝ) :
    ∫ y, f y ∂nonzeroPointAtom x = puncturedTestExtension f x := by
  by_cases hx : x ≠ 0
  · rw [nonzeroPointAtom, dite_eq_left hx, integral_dirac]
    exact (puncturedTestExtension_coe f ⟨x,hx⟩).symm
  · simp [nonzeroPointAtom, not_ne_iff.mp hx]

theorem integral_rowPointMeasure (f : C_c(PuncturedReal, ℝ)) (a : Draft.Array) (n : ℕ) :
    ∫ x, f x ∂rowPointMeasure a n =
      ∑ j : Fin (n+1), puncturedTestExtension f ((a n).val j/(n+1 : ℕ)) := by
  rw [rowPointMeasure, integral_finsetSum_measure (fun _ _ => f.integrable)]
  simp_rw [integral_nonzeroPointAtom]

theorem integral_sequencePointMeasure (f : C_c(PuncturedReal, ℝ)) {v : ℕ → ℝ}
    (hv : Tendsto v atTop (𝓝 0)) :
    ∫ x, f x ∂sequencePointMeasure v = ∑' k, puncturedTestExtension f (v k) := by
  have := sequencePointMeasure_finiteOnCompacts hv
  have hf : Integrable f (sequencePointMeasure v) := f.integrable
  exact (integral_sum_measure hf).trans (by simp_rw [integral_nonzeroPointAtom])

theorem integral_boundaryPointMeasure (f : C_c(PuncturedReal, ℝ)) (ω : Omega) :
    ∫ x, f x ∂boundaryPointMeasure ω =
      (∑' k, puncturedTestExtension f (ω.alphaPlus k)) +
        ∑' k, puncturedTestExtension f (-ω.alphaMinus k) := by
  let hp := tendsto_zero_of_nonneg_square_summable ω.plus_nonneg ω.plus_sq_summable
  have hm : Tendsto (fun k => -ω.alphaMinus k) atTop (𝓝 0) := by
    simpa using (tendsto_zero_of_nonneg_square_summable ω.minus_nonneg ω.minus_sq_summable).neg
  have := sequencePointMeasure_finiteOnCompacts hp
  have := sequencePointMeasure_finiteOnCompacts hm
  rw [boundaryPointMeasure, integral_add_measure f.integrable f.integrable,
    integral_sequencePointMeasure f hp, integral_sequencePointMeasure f hm]

/-- Vague convergence expressed by its actual compactly supported continuous
integral tests on the punctured line. -/
def TendstoPointMeasuresVaguely (μ : ℕ → Measure PuncturedReal) (ν : Measure PuncturedReal) : Prop :=
  ∀ f : C_c(PuncturedReal, ℝ),
    Tendsto (fun n => ∫ x, f x ∂μ n) atTop (𝓝 (∫ x, f x ∂ν))

/-- Deterministic O-V convergence implies vague convergence of the actual
counting measures, retaining all positive and negative multiplicities. -/
theorem tendsto_rowPointMeasure_of_ovLimit {a : Draft.Array} {ω : Omega}
    (hω : OVLimit a ω) :
    TendstoPointMeasuresVaguely (rowPointMeasure a) (boundaryPointMeasure ω) := by
  intro f
  simp_rw [integral_rowPointMeasure, integral_boundaryPointMeasure]
  exact tendsto_normalized_point_test_of_ovLimit hω (puncturedTestExtension f)
    (continuous_puncturedTestExtension f) (puncturedTestExtension_away_zero f)

end OrbitalBeta.Foundations
