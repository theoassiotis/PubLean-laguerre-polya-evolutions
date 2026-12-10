import ISDE.Probability.SkorokhodTree
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real

/-! The interval construction for the Skorokhod representation theorem.

A continuous uniform draw is assigned recursively to a child of each partition
cell. The children's consecutive half-open intervals have their correct
probability masses. As the cell masses converge, every fixed finite address
stabilizes away from the countable set of limiting interval endpoints.
-/

open Filter Finset Function MeasureTheory Set Topology
open scoped ENNReal

namespace ISDE.Skorokhod

/-- The continuous uniform law from which all laws in the coupling are sampled. -/
noncomputable def uniformMeasure : Measure ℝ := volume.restrict (Set.Ico 0 1)

instance uniformMeasure_isProbabilityMeasure : IsProbabilityMeasure uniformMeasure where
  measure_univ := by simp [uniformMeasure, Real.volume_Ico]

private theorem ae_uniform_mem : ∀ᵐ u ∂uniformMeasure, u ∈ Set.Ico (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Ico

namespace PartitionTree

variable {E : Type*} [MetricSpace E] [MeasurableSpace E]
variable (P : PartitionTree E)

private theorem cell_child_subset (p : List ℕ) (j : ℕ) :
    P.cell (j :: p) ⊆ P.cell p := by
  rw [P.split p]
  exact Set.subset_iUnion (fun j : ℕ => P.cell (j :: p)) j

/-- The left endpoint assigned to a cell. Earlier siblings at each generation
are placed consecutively from their parent's left endpoint. -/
noncomputable def lower (P : PartitionTree E) (μ : Measure E) : List ℕ → ℝ
  | [] => 0
  | j :: p => lower P μ p + ∑ i ∈ Finset.range j, μ.real (P.cell (i :: p))

/-- The interval assigned to a partition cell. -/
noncomputable def interval (μ : Measure E) (p : List ℕ) : Set ℝ :=
  Set.Ico (P.lower μ p) (P.lower μ p + μ.real (P.cell p))

private theorem interval_root (μ : Measure E) [IsProbabilityMeasure μ] :
    P.interval μ [] = Set.Ico (0 : ℝ) 1 := by
  simp [interval, lower, P.root]

private theorem left_sum_mono (μ : Measure E) (p : List ℕ) :
    Monotone (fun n => ∑ j ∈ Finset.range n, μ.real (P.cell (j :: p))) := by
  intro n m hnm
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnm)
    (fun _ _ _ => measureReal_nonneg)

private theorem hasSum_weight (μ : Measure E) [IsProbabilityMeasure μ] (p : List ℕ) :
    HasSum (fun j : ℕ => μ.real (P.cell (j :: p))) (μ.real (P.cell p)) := by
  have hm : μ (P.cell p) = ∑' j : ℕ, μ (P.cell (j :: p)) := by
    rw [P.split p, measure_iUnion (P.disjoint p) (fun j => P.measurableSet_cell (j :: p))]
  rw [measureReal_def, hm, ENNReal.tsum_toReal_eq (fun j => measure_ne_top μ (P.cell (j :: p)))]
  exact ENNReal.hasSum_toReal (hm ▸ measure_ne_top μ (P.cell p))

private theorem upper_child (μ : Measure E) (p : List ℕ) (j : ℕ) :
    P.lower μ (j :: p) + μ.real (P.cell (j :: p)) =
      P.lower μ p + ∑ i ∈ Finset.range (j+1), μ.real (P.cell (i :: p)) := by
  rw [lower, Finset.sum_range_succ, add_assoc]

private theorem interval_child_subset (μ : Measure E) [IsProbabilityMeasure μ]
    (p : List ℕ) (j : ℕ) : P.interval μ (j :: p) ⊆ P.interval μ p := by
  intro u hu
  constructor
  · have hl : P.lower μ p ≤ P.lower μ (j :: p) :=
      le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => measureReal_nonneg))
    exact hl.trans hu.1
  · have hu' : u < P.lower μ (j :: p) + μ.real (P.cell (j :: p)) := hu.2
    rw [P.upper_child] at hu'
    have hsum := (P.hasSum_weight μ p).summable.sum_le_tsum (Finset.range (j+1))
      (fun _ _ => measureReal_nonneg)
    rw [(P.hasSum_weight μ p).tsum_eq] at hsum
    exact hu'.trans_le (add_le_add_right hsum _)

private theorem exists_mem_interval_child (μ : Measure E) [IsProbabilityMeasure μ]
    (p : List ℕ) {u : ℝ} (hu : u ∈ P.interval μ p) :
    ∃ j, u ∈ P.interval μ (j :: p) := by
  have ht : Tendsto (fun n => P.lower μ p + ∑ i ∈ Finset.range n, μ.real (P.cell (i :: p)))
      atTop (𝓝 (P.lower μ p + μ.real (P.cell p))) :=
    tendsto_const_nhds.add (P.hasSum_weight μ p).tendsto_sum_nat
  have hEx : ∃ n, u < P.lower μ p + ∑ i ∈ Finset.range n, μ.real (P.cell (i :: p)) :=
    ((tendsto_const_nhds.eventually_lt ht (show u < _ from hu.2))).exists
  obtain ⟨j, hj⟩ : ∃ j : ℕ, Nat.find hEx = j + 1 := by
    have hpos : 0 < Nat.find hEx := by
      by_contra! h
      have heq : Nat.find hEx = 0 := Nat.le_zero.mp h
      have hlt := Nat.find_spec hEx
      rw [heq, Finset.sum_range_zero, add_zero] at hlt
      exact not_lt_of_ge hu.1 hlt
    exact ⟨(Nat.find hEx).pred, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  refine ⟨j, ?_, ?_⟩
  · have hlt : j < Nat.find hEx := by rw [hj]; exact Nat.lt_succ_self j
    rw [lower]
    exact le_of_not_gt (Nat.find_min hEx hlt)
  · rw [P.upper_child]
    simpa [hj] using Nat.find_spec hEx

private theorem interval_child_unique (μ : Measure E) (p : List ℕ) {i j : ℕ} {u : ℝ}
    (hi : u ∈ P.interval μ (i :: p)) (hj : u ∈ P.interval μ (j :: p)) : i = j := by
  have hBefore : ∀ ⦃k l : ℕ⦄, k < l → u ∈ P.interval μ (k :: p) →
      u ∈ P.interval μ (l :: p) → False := by
    intro k l hkl hk hl
    have hk' := hk.2
    change u < P.lower μ (k :: p) + μ.real (P.cell (k :: p)) at hk'
    rw [P.upper_child] at hk'
    have hle := add_le_add_right (P.left_sum_mono μ p (Nat.succ_le_of_lt hkl)) (P.lower μ p)
    exact (not_lt_of_ge hl.1) (hk'.trans_le hle)
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact (hBefore hij hi hj).elim
  · rfl
  · exact (hBefore hji hj hi).elim

/-- One step of the recursive interval assignment, with an arbitrary value outside
of the parent interval. -/
private noncomputable def selectChild (μ : Measure E) (p : List ℕ) (u : ℝ) : ℕ := by
  classical
  exact if h : ∃ j, u ∈ P.interval μ (j :: p) then h.choose else 0

private theorem selectChild_spec (μ : Measure E) (p : List ℕ) {u : ℝ}
    (h : ∃ j, u ∈ P.interval μ (j :: p)) : u ∈ P.interval μ (P.selectChild μ p u :: p) := by
  classical
  rw [selectChild, dite_eq_left h]
  exact h.choose_spec

/-- The level-`n` cell selected by a point in the uniform interval. -/
private noncomputable def sampleNode (P : PartitionTree E) (μ : Measure E) (u : ℝ) : ℕ → List ℕ
  | 0 => []
  | n+1 => P.selectChild μ (sampleNode P μ u n) u :: sampleNode P μ u n

@[simp] private theorem length_sampleNode (μ : Measure E) (u : ℝ) (n : ℕ) :
    (P.sampleNode μ u n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sampleNode, ih]

private theorem sampleNode_mem_interval (μ : Measure E) [IsProbabilityMeasure μ]
    {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) (n : ℕ) :
    u ∈ P.interval μ (P.sampleNode μ u n) := by
  induction n with
  | zero => simpa [sampleNode, P.interval_root μ] using hu
  | succ n ih =>
    exact P.selectChild_spec μ _ (P.exists_mem_interval_child μ _ ih)

private theorem sampleNode_eq_iff (μ : Measure E) [IsProbabilityMeasure μ]
    {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) (p : List ℕ) :
    P.sampleNode μ u p.length = p ↔ u ∈ P.interval μ p := by
  constructor
  · intro he
    rw [← he]
    exact P.sampleNode_mem_interval μ hu _
  · intro hp
    induction p with
    | nil => rfl
    | cons j p ih =>
      have he := ih (P.interval_child_subset μ p j hp)
      rw [List.length_cons, sampleNode, he]
      congr 1
      exact P.interval_child_unique μ p (P.selectChild_spec μ p ⟨j, hp⟩) hp

private theorem interval_subset_root (μ : Measure E) [IsProbabilityMeasure μ]
    (p : List ℕ) : P.interval μ p ⊆ Set.Ico (0 : ℝ) 1 := by
  induction p with
  | nil => rw [P.interval_root μ]
  | cons j p ih => exact (P.interval_child_subset μ p j).trans ih

private theorem uniformMeasure_interval (μ : Measure E) [IsProbabilityMeasure μ]
    (p : List ℕ) : uniformMeasure (P.interval μ p) = μ (P.cell p) := by
  have hmeas : MeasurableSet (P.interval μ p) := measurableSet_Ico
  rw [uniformMeasure, Measure.restrict_apply hmeas,
    Set.inter_eq_left.mpr (P.interval_subset_root μ p), interval, Real.volume_Ico,
    add_sub_cancel_left, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

private theorem sampleNode_eq_iff_length (μ : Measure E) [IsProbabilityMeasure μ]
    {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) (n : ℕ) (p : List ℕ) :
    P.sampleNode μ u n = p ↔ p.length = n ∧ u ∈ P.interval μ p := by
  constructor
  · rintro rfl
    exact ⟨P.length_sampleNode μ u n, P.sampleNode_mem_interval μ hu n⟩
  · rintro ⟨rfl, hp⟩
    exact (P.sampleNode_eq_iff μ hu p).mpr hp

private noncomputable def uniformNode (μ : Measure E) (n : ℕ) (u : ℝ) : List ℕ := by
  classical
  exact if u ∈ Set.Ico (0 : ℝ) 1 then P.sampleNode μ u n else []

local instance : MeasurableSpace (List ℕ) := ⊤

local instance : MeasurableSingletonClass (List ℕ) := ⟨fun _ => trivial⟩

private theorem measurable_uniformNode (μ : Measure E) [IsProbabilityMeasure μ] (n : ℕ) :
    Measurable (P.uniformNode μ n) := by
  classical
  apply measurable_to_countable'
  intro p
  have hpre : P.uniformNode μ n ⁻¹' {p} =
      (if p.length = n then P.interval μ p else ∅) ∪
        (if p = [] then (Set.Ico (0 : ℝ) 1)ᶜ else ∅) := by
    ext u
    by_cases hu : u ∈ Set.Ico (0 : ℝ) 1
    · by_cases hn : p.length = n <;> by_cases hp : p = [] <;>
        simp [uniformNode, hu, P.sampleNode_eq_iff_length μ hu, hn, hp]
    · have hu' : u ∉ P.interval μ p := fun hp => hu (P.interval_subset_root μ p hp)
      by_cases hn : p.length = n <;> by_cases hp : p = [] <;>
        simp [uniformNode, hu, hu', hn, hp, eq_comm (a := ([] : List ℕ))]
  rw [hpre]
  apply MeasurableSet.union
  · split_ifs
    · exact measurableSet_Ico
    · exact MeasurableSet.empty
  · split_ifs
    · exact measurableSet_Ico.compl
    · exact MeasurableSet.empty

private noncomputable def pointChild (p : List ℕ) (x : E) : ℕ := by
  classical
  exact if h : ∃ j, x ∈ P.cell (j :: p) then h.choose else 0

private theorem pointChild_spec (p : List ℕ) {x : E} (hx : x ∈ P.cell p) :
    x ∈ P.cell (P.pointChild p x :: p) := by
  classical
  have h : ∃ j, x ∈ P.cell (j :: p) := by
    rwa [P.split p, Set.mem_iUnion] at hx
  rw [pointChild, dite_eq_left h]
  exact h.choose_spec

private noncomputable def pointNode (P : PartitionTree E) (x : E) : ℕ → List ℕ
  | 0 => []
  | n+1 => P.pointChild (pointNode P x n) x :: pointNode P x n

private theorem length_pointNode (x : E) (n : ℕ) : (P.pointNode x n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pointNode, ih]

private theorem mem_pointNode (x : E) (n : ℕ) : x ∈ P.cell (P.pointNode x n) := by
  induction n with
  | zero => simp [pointNode, P.root]
  | succ n ih => exact P.pointChild_spec _ ih

private theorem pointNode_eq_iff_length (x : E) (n : ℕ) (p : List ℕ) :
    P.pointNode x n = p ↔ p.length = n ∧ x ∈ P.cell p := by
  constructor
  · rintro rfl
    exact ⟨P.length_pointNode x n, P.mem_pointNode x n⟩
  · rintro ⟨rfl, hp⟩
    induction p with
    | nil => rfl
    | cons j p ih =>
      have hparent := P.cell_child_subset p j hp
      have he := ih hparent
      rw [List.length_cons, pointNode, he]
      congr 1
      by_contra hne
      have hd := P.disjoint p hne
      exact Set.disjoint_left.mp hd (P.pointChild_spec p hparent) hp

private theorem measurable_pointNode (n : ℕ) : Measurable (fun x => P.pointNode x n) := by
  apply measurable_to_countable'
  intro p
  by_cases hn : p.length = n
  · have he : (fun x => P.pointNode x n) ⁻¹' {p} = P.cell p := by
      ext x
      simp [P.pointNode_eq_iff_length, hn]
    rw [he]
    exact P.measurableSet_cell p
  · have he : (fun x => P.pointNode x n) ⁻¹' {p} = ∅ := by
      ext x
      simp [P.pointNode_eq_iff_length, hn]
    rw [he]
    exact MeasurableSet.empty

private theorem map_uniformNode (μ : Measure E) [IsProbabilityMeasure μ] (n : ℕ) :
    uniformMeasure.map (P.uniformNode μ n) = μ.map (fun x => P.pointNode x n) := by
  classical
  apply Measure.ext_of_singleton
  intro p
  rw [Measure.map_apply (P.measurable_uniformNode μ n) (measurableSet_singleton _),
    Measure.map_apply (P.measurable_pointNode n) (measurableSet_singleton _)]
  by_cases hn : p.length = n
  · have hU : P.uniformNode μ n ⁻¹' {p} =ᵐ[uniformMeasure] P.interval μ p := by
      filter_upwards [ae_uniform_mem] with u hu
      simp [uniformNode, hu, P.sampleNode_eq_iff_length μ hu, hn]
    have hP : (fun x => P.pointNode x n) ⁻¹' {p} = P.cell p := by
      ext x
      simp [P.pointNode_eq_iff_length, hn]
    rw [measure_congr hU, hP, P.uniformMeasure_interval μ]
  · have hU : P.uniformNode μ n ⁻¹' {p} =ᵐ[uniformMeasure] ∅ := by
      filter_upwards [ae_uniform_mem] with u hu
      simp [uniformNode, hu, P.sampleNode_eq_iff_length μ hu, hn]
    have hP : (fun x => P.pointNode x n) ⁻¹' {p} = ∅ := by
      ext x
      simp [P.pointNode_eq_iff_length, hn]
    rw [measure_congr hU, hP]
    simp

section Representatives

variable [Nonempty E]

private noncomputable def representative (p : List ℕ) : E := by
  classical
  exact if h : (P.cell p).Nonempty then h.choose else Classical.choice ‹Nonempty E›

private theorem representative_mem (p : List ℕ) (h : (P.cell p).Nonempty) :
    P.representative p ∈ P.cell p := by
  classical
  rw [representative, dite_eq_left h]
  exact h.choose_spec

private noncomputable def sampleApprox (μ : Measure E) (n : ℕ) (u : ℝ) : E :=
  P.representative (P.uniformNode μ n u)

private noncomputable def pointApprox (n : ℕ) (x : E) : E :=
  P.representative (P.pointNode x n)

private theorem measurable_sampleApprox (μ : Measure E) [IsProbabilityMeasure μ] (n : ℕ) :
    Measurable (P.sampleApprox μ n) :=
  (measurable_of_countable P.representative).comp (P.measurable_uniformNode μ n)

private theorem measurable_pointApprox (n : ℕ) : Measurable (P.pointApprox n) :=
  (measurable_of_countable P.representative).comp (P.measurable_pointNode n)

private theorem map_sampleApprox (μ : Measure E) [IsProbabilityMeasure μ] (n : ℕ) :
    uniformMeasure.map (P.sampleApprox μ n) = μ.map (P.pointApprox n) := by
  have hr : Measurable P.representative := measurable_of_countable _
  change uniformMeasure.map (P.representative ∘ P.uniformNode μ n) =
    μ.map (P.representative ∘ fun x => P.pointNode x n)
  rw [← Measure.map_map hr (P.measurable_uniformNode μ n),
    ← Measure.map_map hr (P.measurable_pointNode n), P.map_uniformNode μ n]

private theorem tendsto_diam : Tendsto (fun n : ℕ => (1 / 2 : ℝ)^n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private theorem pointApprox_tendsto (x : E) :
    Tendsto (fun n => P.pointApprox n x) atTop (𝓝 x) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have he : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ)^n < ε :=
    (tendsto_diam.eventually_lt tendsto_const_nhds hε)
  refine eventually_atTop.mp ?_
  filter_upwards [he, eventually_gt_atTop 0] with n hn hn0
  have hx := P.mem_pointNode x n
  have hp : P.pointNode x n ≠ [] := by
    intro h
    have he' := P.length_pointNode x n
    rw [h, List.length_nil] at he'
    exact (Nat.ne_of_gt hn0) he'.symm
  have hd := P.diam _ hp _ (P.representative_mem _ ⟨x, hx⟩) _ hx
  rw [P.length_pointNode] at hd
  exact hd.trans_lt hn

omit [Nonempty E] in
private theorem sampleNode_cell_antitone (μ : Measure E) (u : ℝ) :
    Antitone (fun n => P.cell (P.sampleNode μ u n)) :=
  antitone_nat_of_succ_le fun n =>
    P.cell_child_subset (P.sampleNode μ u n) (P.selectChild μ (P.sampleNode μ u n) u)

private theorem sampleApprox_mem (μ : Measure E) [IsProbabilityMeasure μ]
    {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) (n : ℕ) :
    P.sampleApprox μ n u ∈ P.cell (P.sampleNode μ u n) := by
  simp only [sampleApprox, uniformNode, ite_eq_left hu]
  apply P.representative_mem
  apply nonempty_of_measureReal_ne_zero (μ := μ)
  have h := P.sampleNode_mem_interval μ hu n
  intro h0
  have hlt := h.2
  change u < P.lower μ (P.sampleNode μ u n) + μ.real (P.cell (P.sampleNode μ u n)) at hlt
  rw [h0, add_zero] at hlt
  exact not_lt_of_ge h.1 hlt

private theorem dist_sampleApprox_le (μ : Measure E) [IsProbabilityMeasure μ]
    {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) (m n : ℕ) (hmn : n ≤ m) (hn : 0 < n) :
    dist (P.sampleApprox μ m u) (P.sampleApprox μ n u) ≤ (1 / 2 : ℝ)^n := by
  have hpn : P.sampleNode μ u n ≠ [] := by
    intro h
    have hl := P.length_sampleNode μ u n
    rw [h, List.length_nil] at hl
    exact (Nat.ne_of_gt hn) hl.symm
  have hm := P.sampleNode_cell_antitone μ u hmn (P.sampleApprox_mem μ hu m)
  have hd := P.diam _ hpn _ hm _ (P.sampleApprox_mem μ hu n)
  rwa [P.length_sampleNode] at hd

private theorem sampleApprox_cauchy (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) :
    CauchySeq (fun n => P.sampleApprox μ n u) := by
  by_cases hu : u ∈ Set.Ico (0 : ℝ) 1
  · apply Metric.cauchySeq_iff'.mpr
    intro ε hε
    obtain ⟨n, hn, hn0⟩ := ((tendsto_diam.eventually_lt tendsto_const_nhds hε).and
      (eventually_gt_atTop 0)).exists
    exact ⟨n, fun m hm => (P.dist_sampleApprox_le μ hu m n hm hn0).trans_lt hn⟩
  · simpa [sampleApprox, uniformNode, hu] using
      (cauchySeq_const (P.representative []) : CauchySeq (fun _ : ℕ => P.representative []))

variable [CompleteSpace E]

/-- The limit of the representatives selected by the common uniform draw. -/
noncomputable def sample (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) : E :=
  (cauchySeq_tendsto_of_complete (P.sampleApprox_cauchy μ u)).choose

private theorem sampleApprox_tendsto (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) :
    Tendsto (fun n => P.sampleApprox μ n u) atTop (𝓝 (P.sample μ u)) :=
  (cauchySeq_tendsto_of_complete (P.sampleApprox_cauchy μ u)).choose_spec

theorem measurable_sample [BorelSpace E] (μ : Measure E) [IsProbabilityMeasure μ] :
    Measurable (P.sample μ) :=
  measurable_of_tendsto_metrizable (P.measurable_sampleApprox μ)
    (tendsto_pi_nhds.mpr (P.sampleApprox_tendsto μ))

/-- The construction samples the prescribed measure exactly. -/
theorem map_sample [BorelSpace E] (μ : Measure E) [IsProbabilityMeasure μ] :
    uniformMeasure.map (P.sample μ) = μ := by
  have hU := (tendstoInDistribution_of_ae_tendsto
    (μ' := uniformMeasure) (l := atTop)
    (X := P.sampleApprox μ) (Z := P.sample μ)
    (fun n => (P.measurable_sampleApprox μ n).aemeasurable)
    (P.measurable_sample μ).aemeasurable
    (ae_of_all _ (P.sampleApprox_tendsto μ))).tendsto
  have hP := (tendstoInDistribution_of_ae_tendsto
    (μ' := μ) (l := atTop) (X := P.pointApprox) (Z := id)
    (fun n => (P.measurable_pointApprox n).aemeasurable)
    measurable_id.aemeasurable (ae_of_all _ (P.pointApprox_tendsto))).tendsto
  have he := tendsto_nhds_unique hP (hU.congr (fun n => by
    apply ProbabilityMeasure.toMeasure_injective
    exact P.map_sampleApprox μ n))
  simpa using congrArg (fun p : ProbabilityMeasure E => p.toMeasure) he.symm

private theorem dist_sample_approx_le (μ : Measure E) [IsProbabilityMeasure μ]
    {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) {n : ℕ} (hn : 0 < n) :
    dist (P.sample μ u) (P.sampleApprox μ n u) ≤ (1 / 2 : ℝ)^n := by
  have ht : Tendsto (fun m => dist (P.sampleApprox μ m u) (P.sampleApprox μ n u))
      atTop (𝓝 (dist (P.sample μ u) (P.sampleApprox μ n u))) :=
    (P.sampleApprox_tendsto μ u).dist tendsto_const_nhds
  exact le_of_tendsto ht ((eventually_ge_atTop n).mono
    (fun m hm => P.dist_sampleApprox_le μ hu m n hm hn))

end Representatives

section Convergence

variable (μs : ℕ → Measure E) [∀ n, IsProbabilityMeasure (μs n)]
    (μ : Measure E) [IsProbabilityMeasure μ]
variable (h : ∀ p, Tendsto (fun n => (μs n).real (P.cell p))
    atTop (𝓝 (μ.real (P.cell p))))

include h

omit [∀ n, IsProbabilityMeasure (μs n)] [IsProbabilityMeasure μ] in
private theorem lower_tendsto (p : List ℕ) :
    Tendsto (fun n => P.lower (μs n) p) atTop (𝓝 (P.lower μ p)) := by
  induction p with
  | nil => exact tendsto_const_nhds
  | cons j p ih =>
    simp only [lower]
    exact ih.add (tendsto_finsetSum _ (fun i _ => h (i :: p)))

private theorem eventually_sampleNode_eq {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1)
    (hEnd : ∀ p, u ≠ P.lower μ p) (k : ℕ) :
    ∀ᶠ n in atTop, P.sampleNode (μs n) u k = P.sampleNode μ u k := by
  let p := P.sampleNode μ u k
  have hp : u ∈ P.interval μ p := P.sampleNode_mem_interval μ hu k
  have hpLen : p.length = k := P.length_sampleNode μ u k
  have hl : P.lower μ p < u := lt_of_le_of_ne hp.1 (hEnd p).symm
  have hr : u < P.lower μ p + μ.real (P.cell p) := hp.2
  have hleft := P.lower_tendsto μs μ h p
  have hright := hleft.add (h p)
  filter_upwards [hleft.eventually_lt tendsto_const_nhds hl,
    tendsto_const_nhds.eventually_lt hright hr] with n hn₁ hn₂
  exact (P.sampleNode_eq_iff_length (μs n) hu k p).mpr ⟨hpLen, hn₁.le, hn₂⟩

/-- Cell probability convergence yields almost sure convergence under the common draw. -/
theorem ae_tendsto_sample [Nonempty E] [CompleteSpace E] :
    ∀ᵐ u ∂uniformMeasure, Tendsto (fun n => P.sample (μs n) u) atTop (𝓝 (P.sample μ u)) := by
  have : NullSingletonClass uniformMeasure := by
    unfold uniformMeasure
    infer_instance
  have hNoEndpoint : ∀ᵐ u ∂uniformMeasure, ∀ p, u ≠ P.lower μ p :=
    ae_all_iff.mpr fun p => uniformMeasure.ae_ne (P.lower μ p)
  filter_upwards [ae_uniform_mem, hNoEndpoint] with u hu hEnd
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hTiny : ∀ᶠ k in atTop, 2 * (1 / 2 : ℝ)^k < ε := by
    have ht : Tendsto (fun k : ℕ => 2 * (1 / 2 : ℝ)^k) atTop (𝓝 0) := by
      simpa using tendsto_diam.const_mul (2 : ℝ)
    exact ht.eventually_lt tendsto_const_nhds hε
  obtain ⟨k, hk, hk0⟩ := (hTiny.and (eventually_gt_atTop 0)).exists
  obtain ⟨N, hN⟩ := eventually_atTop.mp (P.eventually_sampleNode_eq μs μ h hu hEnd k)
  refine ⟨N, fun n hn => ?_⟩
  have hEq : P.sampleApprox (μs n) k u = P.sampleApprox μ k u := by
    simp [sampleApprox, uniformNode, hu, hN n hn]
  calc
    dist (P.sample (μs n) u) (P.sample μ u) ≤
        dist (P.sample (μs n) u) (P.sampleApprox (μs n) k u) +
          dist (P.sampleApprox (μs n) k u) (P.sample μ u) := dist_triangle _ _ _
    _ ≤ (1 / 2 : ℝ)^k + (1 / 2 : ℝ)^k := by
      rw [dist_comm (P.sampleApprox (μs n) k u) (P.sample μ u), hEq]
      exact add_le_add (by simpa [hEq] using P.dist_sample_approx_le (μs n) hu hk0)
        (P.dist_sample_approx_le μ hu hk0)
    _ < ε := by linarith

end Convergence

end PartitionTree

end ISDE.Skorokhod
