import ISDE.Probability.SkorokhodTree
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Refining partitions into small continuity sets for the limiting law.
The disjointification only uses finitely many earlier balls for each cell,
so the frontier remains null. -/

open Set MeasureTheory TopologicalSpace
open scoped Function

namespace ISDE.Skorokhod

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]

private def earlier (U : ℕ → Set E) : ℕ → Set E
  | 0 => ∅
  | n + 1 => U n ∪ earlier U n

omit [MetricSpace E] [MeasurableSpace E] [BorelSpace E] in
private theorem mem_earlier (U : ℕ → Set E) (n : ℕ) (x : E) :
    x ∈ earlier U n ↔ ∃ j < n, x ∈ U j := by
  induction n with
  | zero => simp [earlier]
  | succ n ih =>
    rw [earlier, mem_union, ih]
    constructor
    · rintro (hx | ⟨j, hj, hx⟩)
      · exact ⟨n, Nat.lt_succ_self n, hx⟩
      · exact ⟨j, hj.trans (Nat.lt_succ_self n), hx⟩
    · rintro ⟨j, hj, hx⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with he | hl
      · exact Or.inl (he ▸ hx)
      · exact Or.inr ⟨j, hl, hx⟩

omit [MetricSpace E] [BorelSpace E] in
private theorem measurableSet_earlier (U : ℕ → Set E) (hU : ∀ j, MeasurableSet (U j)) (n : ℕ) :
    MeasurableSet (earlier U n) := by
  induction n with
  | zero => exact MeasurableSet.empty
  | succ n ih => exact (hU n).union ih

omit [BorelSpace E] in
private theorem null_frontier_union {μ : Measure E} {s t : Set E}
    (hs : μ (frontier s) = 0) (ht : μ (frontier t) = 0) : μ (frontier (s ∪ t)) = 0 :=
  measure_mono_null ((frontier_union_subset s t).trans
    (union_subset_union inter_subset_left inter_subset_right)) (measure_union_null hs ht)

omit [BorelSpace E] in
private theorem null_frontier_earlier (U : ℕ → Set E) (μ : Measure E)
    (hU : ∀ j, μ (frontier (U j)) = 0) (n : ℕ) : μ (frontier (earlier U n)) = 0 := by
  induction n with
  | zero => simp [earlier]
  | succ n ih => exact null_frontier_union (hU n) ih

private def disjointBall (U : ℕ → Set E) (j : ℕ) : Set E := U j \ earlier U j

omit [MetricSpace E] [MeasurableSpace E] [BorelSpace E] in
private theorem pairwise_disjoint_disjointBall (U : ℕ → Set E) :
    Pairwise (Disjoint on disjointBall U) := by
  intro i j hne
  apply Set.disjoint_left.mpr
  intro x hi hj
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact hj.2 ((mem_earlier U j x).mpr ⟨i, hij, hi.1⟩)
  · exact hi.2 ((mem_earlier U i x).mpr ⟨j, hji, hj.1⟩)

omit [MetricSpace E] [MeasurableSpace E] [BorelSpace E] in
private theorem iUnion_disjointBall (U : ℕ → Set E) : (⋃ j, disjointBall U j) = ⋃ j, U j := by
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j, hj.1⟩
  · intro h
    classical
    refine ⟨Nat.find h, Nat.find_spec h, fun he => ?_⟩
    obtain ⟨j, hj, hx⟩ := (mem_earlier U _ x).mp he
    exact (Nat.find_min h hj) hx

private theorem exists_small_partition [Nonempty E] [SeparableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] {ε : ℝ} (hε : 0 < ε) :
    ∃ U : ℕ → Set E,
      (⋃ j, U j) = univ ∧ Pairwise (Disjoint on U) ∧
      (∀ j, MeasurableSet (U j)) ∧ (∀ j, μ (frontier (U j)) = 0) ∧
      ∀ j x, x ∈ U j → ∀ y, y ∈ U j → dist x y ≤ ε := by
  let c := denseSeq E
  have hr (j : ℕ) : ∃ r ∈ Ioo (ε/4) (ε/2), μ (frontier (Metric.ball (c j) r)) = 0 := by
    simpa only [Metric.thickening_singleton] using
      (exists_null_frontier_thickening μ {c j} (show ε/4 < ε/2 by linarith))
  choose r hr hrμ using hr
  let B (j : ℕ) := Metric.ball (c j) (r j)
  have hB : (⋃ j, B j) = univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨j, hj⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq E) x (ε/4) (by positivity)
    exact mem_iUnion.mpr ⟨j, hj.trans (hr j).1⟩
  have hBm (j : ℕ) : MeasurableSet (B j) := Metric.isOpen_ball.measurableSet
  refine ⟨disjointBall B, (iUnion_disjointBall B).trans hB, pairwise_disjoint_disjointBall B,
    fun j => (hBm j).diff (measurableSet_earlier B hBm j), ?_, ?_⟩
  · intro j
    show μ (frontier (B j ∩ (earlier B j)ᶜ)) = 0
    apply null_frontier_inter (hrμ j)
    rw [frontier_compl]
    exact null_frontier_earlier B μ hrμ j
  · intro j x hx y hy
    calc dist x y ≤ dist x (c j) + dist y (c j) := dist_triangle_right x y (c j)
      _ ≤ ε := by
        have h₁ := (Metric.mem_ball.mp hx.1).trans (hr j).2
        have h₂ := (Metric.mem_ball.mp hy.1).trans (hr j).2
        linarith

private def refiningCell (U : ℕ → ℕ → Set E) : List ℕ → Set E
  | [] => univ
  | j :: p => refiningCell U p ∩ U p.length j

/-- A probability law on a nonempty separable metric space admits a refining
partition into measurable continuity sets of geometrically decreasing diameter. -/
theorem exists_partitionTree_null_frontier [Nonempty E] [SeparableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] :
    ∃ P : PartitionTree E, ∀ p, μ (frontier (P.cell p)) = 0 := by
  have h (n : ℕ) := exists_small_partition μ (show 0 < (1/2 : ℝ)^(n+1) by positivity)
  choose U hcov hdis hm hb hd using h
  refine ⟨{ cell := refiningCell U
            root := rfl
            measurableSet_cell := ?_
            split := ?_
            disjoint := ?_
            diam := ?_ }, ?_⟩
  · intro p
    induction p with
    | nil => exact MeasurableSet.univ
    | cons j p ih => exact ih.inter (hm p.length j)
  · intro p
    change refiningCell U p = ⋃ j, refiningCell U p ∩ U p.length j
    rw [← inter_iUnion, hcov, inter_univ]
  · intro p i j hij
    exact (hdis p.length hij).mono inter_subset_right inter_subset_right
  · intro p hp x hx y hy
    cases p with
    | nil => exact (hp rfl).elim
    | cons j p => exact hd p.length j x hx.2 y hy.2
  · intro p
    induction p with
    | nil => change μ (frontier univ) = 0; simp
    | cons j p ih => exact null_frontier_inter ih (hb p.length j)

end ISDE.Skorokhod
