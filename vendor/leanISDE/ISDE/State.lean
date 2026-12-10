import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Metrizable.Basic

/-! State and path spaces for arXiv:2408.00717v2, (7)–(12) and (41).
Lean indices start at zero. -/

open Filter Finset
open scoped BigOperators NNReal Topology

namespace ISDE

abbrev Time := ℝ≥0

/-- Compact-open topology, equivalent here to locally uniform convergence. -/
abbrev Path (E : Type*) [TopologicalSpace E] := C(Time, E)

/-- The closed, descending nonnegative chamber (7), with the product subspace topology. -/
abbrev WPlus := ↥{ x : ℕ → ℝ | Antitone x ∧ ∀ i, 0 ≤ x i }

/-- Membership in (8). Strict decrease and positivity apply to every index. -/
def IsStrict (x : WPlus) : Prop :=
  StrictAnti x.val ∧ ∀ i, 0 < x.val i

abbrev WFin (N : ℕ) := ↥{ x : Fin N → ℝ | Antitone x ∧ ∀ i, 0 ≤ x i }

/-- Definition 1.1 with the equivalent partial-sum inequality. The last coordinate is
independent of the sequence, subject to this bound. -/
abbrev OmegaPlus :=
  ↥{ z : WPlus × ℝ≥0 | ∀ n : ℕ, ∑ i ∈ range n, z.1.val i ≤ (z.2 : ℝ) }

def particles (z : OmegaPlus) : WPlus := z.val.1

def gamma (z : OmegaPlus) : ℝ≥0 := z.val.2

noncomputable def mass (x : WPlus) : ℝ := ∑' i, x.val i

theorem summable_particles (z : OmegaPlus) : Summable (particles z).val :=
  summable_of_sum_range_le (particles z).property.2 z.property

theorem mass_le_gamma (z : OmegaPlus) : mass (particles z) ≤ (gamma z : ℝ) :=
  (summable_particles z).tsum_le_of_sum_range_le z.property

theorem partialSumBound_iff (x : WPlus) (g : ℝ≥0) :
    (∀ n : ℕ, ∑ i ∈ range n, x.val i ≤ (g : ℝ)) ↔
      Summable x.val ∧ mass x ≤ (g : ℝ) := by
  constructor
  · intro h
    let z : OmegaPlus := ⟨(x, g), h⟩
    exact ⟨summable_particles z, mass_le_gamma z⟩
  · intro ⟨hs, h⟩ n
    exact (hs.sum_le_tsum (range n) (fun i _ => x.property.2 i)).trans h

def MassIsExact (z : OmegaPlus) : Prop := mass (particles z) = (gamma z : ℝ)

/-- The unique lift on the mass graph for each admissible particle sequence. -/
noncomputable def exactLift (z : OmegaPlus) : OmegaPlus :=
  let x := particles z
  let g : ℝ≥0 := ⟨mass x, tsum_nonneg x.property.2⟩
  ⟨(x, g), (partialSumBound_iff x g).2 ⟨summable_particles z, le_rfl⟩⟩

theorem particles_exactLift (z : OmegaPlus) : particles (exactLift z) = particles z := rfl

theorem massIsExact_exactLift (z : OmegaPlus) : MassIsExact (exactLift z) := rfl

theorem eq_exactLift_of_massIsExact {z w : OmegaPlus}
    (h : particles w = particles z) (hw : MassIsExact w) : w = exactLift z := by
  apply Subtype.ext
  apply Prod.ext
  · exact h
  · apply Subtype.ext
    change (gamma w : ℝ) = mass (particles z)
    rw [← hw, h]

@[continuity, fun_prop]
theorem continuous_particles : Continuous particles :=
  continuous_fst.comp continuous_subtype_val

@[continuity, fun_prop]
theorem continuous_gamma : Continuous gamma :=
  continuous_snd.comp continuous_subtype_val

noncomputable def pad {N : ℕ} (x : WFin N) (i : ℕ) : ℝ :=
  if h : i < N then x.val ⟨i, h⟩ else 0

theorem pad_nonneg {N : ℕ} (x : WFin N) (i : ℕ) : 0 ≤ pad x i := by
  unfold pad
  split
  · exact x.property.2 _
  · exact le_rfl

theorem pad_antitone {N : ℕ} (x : WFin N) : Antitone (pad x) := by
  intro i j hij
  by_cases hj : j < N
  · have hi : i < N := hij.trans_lt hj
    simpa [pad, hi, hj] using x.property.1 (show (⟨i, hi⟩ : Fin N) ≤ ⟨j, hj⟩ from hij)
  · simpa [pad, hj] using pad_nonneg x i

theorem sum_pad_le {N : ℕ} (x : WFin N) (n : ℕ) :
    ∑ i ∈ range n, pad x i ≤ ∑ i ∈ range N, pad x i := by
  by_cases h : n ≤ N
  · exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun i _ _ => pad_nonneg x i)
  · refine Eq.le (sum_subset (range_mono (Nat.le_of_not_ge h)) ?_).symm
    intro i _ hi
    exact dite_eq_right (fun hi' => hi (mem_range.mpr hi'))

/-- Definition 1.2 applied to a row already divided by its dimension. -/
noncomputable def embedScaled {N : ℕ} (x : WFin N) : OmegaPlus :=
  ⟨(⟨pad x, pad_antitone x, pad_nonneg x⟩, ⟨∑ i ∈ range N, pad x i,
    sum_nonneg (fun i _ => pad_nonneg x i)⟩), sum_pad_le x⟩

theorem continuous_pad {N : ℕ} (i : ℕ) : Continuous (fun x : WFin N => pad x i) := by
  by_cases h : i < N
  · simp only [pad, dite_eq_left h]
    exact (continuous_apply (⟨i, h⟩ : Fin N)).comp continuous_subtype_val
  · simp only [pad, dite_eq_right h]
    exact continuous_const

theorem continuous_embedScaled {N : ℕ} : Continuous (embedScaled : WFin N → OmegaPlus) := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · exact (continuous_pi continuous_pad).subtype_mk _
  · exact (continuous_finsetSum (range N) (fun i _ => continuous_pad i)).subtype_mk _

def projectPath (p : Path OmegaPlus) : Path WPlus :=
  ⟨fun t => particles (p t), continuous_particles.comp p.continuous⟩

noncomputable def embedPath {N : ℕ} (p : Path (WFin N)) : Path OmegaPlus :=
  ⟨fun t => embedScaled (p t), continuous_embedScaled.comp p.continuous⟩

theorem measurable_projectPath : Measurable projectPath :=
  ContinuousMap.measurable_iff_eval.2 fun t =>
    continuous_particles.measurable.comp (ContinuousMap.measurable_eval t)

theorem measurable_embedPath {N : ℕ} : Measurable (embedPath : Path (WFin N) → Path OmegaPlus) :=
  ContinuousMap.measurable_iff_eval.2 fun t =>
    continuous_embedScaled.measurable.comp (ContinuousMap.measurable_eval t)

theorem massIsExact_embedScaled {N : ℕ} (x : WFin N) : MassIsExact (embedScaled x) := by
  change (∑' i, pad x i) = ∑ i ∈ range N, pad x i
  exact tsum_eq_sum fun i hi => dite_eq_right (fun h => hi (mem_range.mpr h))

theorem gamma_embedScaled {N : ℕ} (x : WFin N) :
    (gamma (embedScaled x) : ℝ) = ∑ i : Fin N, x.val i := by
  change (∑ i ∈ range N, pad x i) = _
  rw [← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ => dite_eq_left i.isLt

end ISDE
