import ISDE.Intertwiners.FellerKernel
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.ZeroAtInftyUnitization

/-! Time measurability for the pointwise Feller condition. A countable
approximation from above gives scalar measurability. The one-point
compactification then supplies the Bochner measurability on C₀. -/

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped NNReal OnePoint Topology ZeroAtInfty

namespace ISDE

private theorem secondCountable_onePoint (E : Type*) [TopologicalSpace E] [T2Space E]
    [SecondCountableTopology E] [LocallyCompactSpace E] : SecondCountableTopology (OnePoint E) := by
  let c : E → OnePoint E := (↑)
  let K : CompactExhaustion E := CompactExhaustion.choice E
  let U (n : ℕ) := (c '' K n)ᶜ
  let B := (fun s : Set E => c '' s) '' countableBasis E ∪ range U
  have hBc : B.Countable := ((countable_countableBasis E).image _).union (countable_range _)
  have hB : IsTopologicalBasis B := by
    apply isTopologicalBasis_of_isOpen_of_nhds
    · rintro S (⟨A, hA, rfl⟩ | ⟨n, rfl⟩)
      · exact OnePoint.isOpenEmbedding_coe.isOpenMap A (isOpen_of_mem_countableBasis hA)
      · exact OnePoint.isOpen_compl_image_coe.mpr ⟨(K.isCompact n).isClosed, K.isCompact n⟩
    · intro z O hz hO
      cases z using OnePoint.rec with
      | infty =>
        obtain ⟨A, ⟨hAc, hAk⟩, hAO⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.mp (hO.mem_nhds hz)
        obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact hAk
        refine ⟨U n, Or.inr (mem_range_self n), OnePoint.infty_notMem_image_coe, ?_⟩
        rw [← OnePoint.compl_image_coe] at hAO
        exact (compl_subset_compl.mpr (image_mono hn)).trans hAO
      | coe x =>
        have hx : x ∈ c ⁻¹' O := hz
        obtain ⟨A, hA, hxA, hAO⟩ := (isBasis_countableBasis E).exists_subset_of_mem_open hx
          (hO.preimage OnePoint.continuous_coe)
        exact ⟨c '' A, Or.inl (mem_image_of_mem _ hA), mem_image_of_mem _ hxA, image_subset_iff.mpr hAO⟩
  exact ⟨⟨B, hBc, hB.eq_generateFrom⟩⟩

private theorem norm_toOnePoint {E : Type*} [TopologicalSpace E] [T2Space E] (f : C₀(E, ℝ)) :
    ‖f.toOnePoint‖ = ‖f‖ := by
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro x
    cases x using OnePoint.rec with
    | infty => simp
    | coe x => exact f.toBCF.norm_coe_le_norm x
  · change ‖f.toBCF‖ ≤ ‖f.toOnePoint‖
    exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun x =>
      ContinuousMap.norm_coe_le_norm f.toOnePoint (x : OnePoint E)

private theorem isometry_toOnePoint {E : Type*} [TopologicalSpace E] [T2Space E] :
    Isometry (ZeroAtInftyContinuousMap.toOnePoint : C₀(E, ℝ) → C(OnePoint E, ℝ)) := by
  apply Isometry.of_dist_eq
  intro f g
  rw [dist_eq_norm, dist_eq_norm, ← ZeroAtInftyContinuousMap.toOnePoint_sub, norm_toOnePoint]

private noncomputable def roundUpTime (n : ℕ) (t : Time) : Time :=
  (Nat.ceil (((n : ℝ) + 1) * (t : ℝ)) : Time) / ((n : Time) + 1)

private theorem le_roundUpTime (n : ℕ) (t : Time) : t ≤ roundUpTime n t := by
  change (t : ℝ) ≤ (roundUpTime n t : ℝ)
  simp only [roundUpTime, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one]
  apply (le_div_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
  rw [mul_comm]
  exact Nat.le_ceil _

private theorem tendsto_roundUpTime_sub (t : Time) :
    Tendsto (fun n => roundUpTime n t - t) atTop (𝓝 0) := by
  apply NNReal.tendsto_coe.mp
  simp only [NNReal.coe_zero]
  refine squeeze_zero (fun _ => NNReal.coe_nonneg _) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  rw [NNReal.coe_sub (le_roundUpTime n t), sub_le_iff_le_add]
  simp only [roundUpTime, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one]
  apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
  have hp : 0 < (n : ℝ) + 1 := by positivity
  have hr := (Nat.ceil_lt_add_one (show 0 ≤ (((n : ℝ)+1) * (t : ℝ)) by positivity)).le
  convert hr using 1
  field_simp
  ring

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]

/-- Evaluation of a Feller orbit is Borel in its time variable. -/
theorem IsFeller.measurable_operator_apply_time {P : MarkovSemigroup E}
    (hP : IsFeller P) (f : C₀(E, ℝ)) (x : E) :
    Measurable (fun t : Time => hP.operator t f x) := by
  let a (n : ℕ) (t : Time) := hP.operator (roundUpTime n t) f x
  have hm (n : ℕ) : Measurable (a n) := by
    have he : Measurable (fun j : ℕ => hP.operator ((j : Time) / ((n : Time) + 1)) f x) :=
      measurable_of_countable _
    exact he.comp (Nat.measurable_ceil.comp (measurable_const.mul NNReal.continuous_coe.measurable))
  refine measurable_of_tendsto_metrizable (f := a) hm (tendsto_pi_nhds.mpr fun t => ?_)
  have h := (hP.2 (hP.operator t f) x).comp (tendsto_roundUpTime_sub t)
  refine h.congr fun n => ?_
  change (∫ y, hP.operator t f y ∂P.kernel (roundUpTime n t - t) x) = a n t
  rw [← hP.operator_apply, ← ContinuousLinearMap.comp_apply, ← hP.operator_add,
    tsub_add_cancel_of_le (le_roundUpTime n t)]

/-- The pointwise Feller condition yields a Bochner-measurable C₀ orbit
under every measure on the real time variable. -/
theorem IsFeller.aestronglyMeasurable_operator_toNNReal [T2Space E] [SecondCountableTopology E]
    [LocallyCompactSpace E] {P : MarkovSemigroup E} (hP : IsFeller P) (f : C₀(E, ℝ))
    (μ : Measure ℝ) :
    AEStronglyMeasurable (fun t : ℝ => hP.operator t.toNNReal f) μ := by
  letI := secondCountable_onePoint E
  let a (t : ℝ) : C₀(E, ℝ) := hP.operator t.toNNReal f
  apply isometry_toOnePoint.isEmbedding.aestronglyMeasurable_comp_iff.mp
  have hm : Measurable (fun t => (a t).toOnePoint) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro x
    cases x using OnePoint.rec with
    | infty => exact measurable_const
    | coe x => exact (hP.measurable_operator_apply_time f x).comp continuous_real_toNNReal.measurable
  exact hm.aestronglyMeasurable

end ISDE
