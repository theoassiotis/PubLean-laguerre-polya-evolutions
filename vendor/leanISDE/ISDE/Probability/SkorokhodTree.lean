import Mathlib.Topology.MetricSpace.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Basic

/-! Countable refining Borel partitions used in the Polish-space Skorokhod representation. -/

open Set

namespace ISDE.Skorokhod

/-- The root is the empty list, and a label is prepended to reach a child. Empty cells
are allowed so that every collection of children can be indexed by `ℕ`. -/
structure PartitionTree (E : Type*) [MetricSpace E] [MeasurableSpace E] where
  cell : List ℕ → Set E
  root : cell [] = univ
  measurableSet_cell : ∀ p, MeasurableSet (cell p)
  split : ∀ p, cell p = ⋃ j : ℕ, cell (j :: p)
  disjoint : ∀ p, Pairwise (fun i j : ℕ => Disjoint (cell (i :: p)) (cell (j :: p)))
  diam : ∀ p ≠ [], ∀ x ∈ cell p, ∀ y ∈ cell p, dist x y ≤ (1 / 2 : ℝ)^p.length

end ISDE.Skorokhod
