module

public import InterlacingDiffusions.Analysis.ScalarDiffusionExhaustion
public import InterlacingDiffusions.Analysis.ScalarRegularEndpointLimits

/-! Nested compact state intervals starting at a selected finite reflecting
endpoint. Only the opposite artificial cutoff varies. -/

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology

namespace InterlacingDiffusions

/-- The artificial cutoff lies in the original open interval. Its direction
is away from the fixed wall, and it eventually passes every interior point. -/
structure ScalarOneWallExhaustion (I : Set ℝ) (isLower : Bool) (wall : ℝ) where
  cutoff : ℕ → ℝ
  cutoff_mem : ∀ n, cutoff n ∈ I
  wall_gap : ∀ n, if isLower then wall < cutoff n else cutoff n < wall
  ordered : ∀ n m, n ≤ m → if isLower then cutoff n ≤ cutoff m else cutoff m ≤ cutoff n
  inside : ∀ n, (if isLower then Ioc wall (cutoff n) else Ico (cutoff n) wall) ⊆ I
  covers : ∀ x ∈ I, ∃ n, if isLower then x < cutoff n else cutoff n < x

namespace ScalarOneWallExhaustion

variable {I : Set ℝ} {isLower : Bool} {wall : ℝ}

def lower (E : ScalarOneWallExhaustion I isLower wall) (n : ℕ) : ℝ :=
  if isLower then wall else E.cutoff n

def upper (E : ScalarOneWallExhaustion I isLower wall) (n : ℕ) : ℝ :=
  if isLower then E.cutoff n else wall

@[simp] theorem physical_wall (E : ScalarOneWallExhaustion I isLower wall) (n : ℕ) :
    (if isLower then E.lower n else E.upper n) = wall := by
  cases isLower <;> rfl

@[simp] theorem artificial_cutoff (E : ScalarOneWallExhaustion I isLower wall) (n : ℕ) :
    (if isLower then E.upper n else E.lower n) = E.cutoff n := by
  cases isLower <;> rfl

theorem lower_lt_upper (E : ScalarOneWallExhaustion I isLower wall) (n : ℕ) :
    E.lower n < E.upper n := by
  cases isLower <;> exact E.wall_gap n

theorem chart_subset (E : ScalarOneWallExhaustion I isLower wall) (n : ℕ) :
    Icc (E.lower n) (E.upper n) \ {wall} ⊆ I := by
  intro x hx
  apply E.inside n
  have hne : x ≠ wall := fun h => hx.2 (mem_singleton_iff.mpr h)
  cases isLower
  · exact ⟨hx.1.1, lt_of_le_of_ne hx.1.2 hne⟩
  · exact ⟨lt_of_le_of_ne hx.1.1 hne.symm, hx.1.2⟩

theorem chart_subset_state (E : ScalarOneWallExhaustion I isLower wall) (n : ℕ) :
    Icc (E.lower n) (E.upper n) ⊆ insert wall I := by
  intro x hx
  by_cases he : x = wall
  · exact Or.inl he
  · exact Or.inr (E.chart_subset n ⟨hx, fun h => he (mem_singleton_iff.mp h)⟩)

theorem chart_mono (E : ScalarOneWallExhaustion I isLower wall) {n m : ℕ} (hnm : n ≤ m) :
    Icc (E.lower n) (E.upper n) ⊆ Icc (E.lower m) (E.upper m) := by
  have he := E.ordered n m hnm
  cases isLower
  · exact Icc_subset_Icc he le_rfl
  · exact Icc_subset_Icc le_rfl he

/-- Every individual artificial cutoff has a strictly more distant successor. -/
theorem exists_strictly_larger_chart (E : ScalarOneWallExhaustion I isLower wall) (n : ℕ) :
    ∃ m, n < m ∧ if isLower then E.cutoff n < E.cutoff m else E.cutoff m < E.cutoff n := by
  obtain ⟨N, hN⟩ := E.covers (E.cutoff n) (E.cutoff_mem n)
  let m := max N (n + 1)
  have hm := E.ordered N m (le_max_left _ _)
  refine ⟨m, (Nat.lt_succ_self n).trans_le (le_max_right _ _), ?_⟩
  cases isLower
  · exact hm.trans_lt hN
  · exact hN.trans_le hm

private theorem Ioc_subset_of_lower_endpoint
    {I : Set ℝ} {wall c : ℝ} (hI : OrdConnected I) (hew : wall ∈ closure I) (hc : c ∈ I) :
    Ioc wall c ⊆ I := by
  intro y hy
  have hfreq := mem_closure_iff_frequently.mp hew
  have hbelow : ∀ᶠ x in 𝓝 wall, x < y := isOpen_Iio.mem_nhds hy.1
  obtain ⟨z, hz, hzy⟩ := (hfreq.and_eventually hbelow).exists
  exact hI.out hz hc ⟨hzy.le, hy.2⟩

private theorem Ico_subset_of_upper_endpoint
    {I : Set ℝ} {wall c : ℝ} (hI : OrdConnected I) (hew : wall ∈ closure I) (hc : c ∈ I) :
    Ico c wall ⊆ I := by
  intro y hy
  have hfreq := mem_closure_iff_frequently.mp hew
  have habove : ∀ᶠ x in 𝓝 wall, y < x := isOpen_Ioi.mem_nhds hy.2
  obtain ⟨z, hz, hyz⟩ := (hfreq.and_eventually habove).exists
  exact hI.out hc hz ⟨hy.1, hyz.le⟩

/-- Use the outward endpoints of the existing open-interval exhaustion
while retaining the same fixed reflecting wall. For an initial point at
the wall, the existing exhaustion can use any interior anchor. -/
def ofInterior {x : ℝ} (E : ScalarInteriorExhaustion I x) (hI : OrdConnected I)
    (hwall : wall ∈ closure I)
    (hside : ∀ y ∈ I, if isLower then wall < y else y < wall) :
    ScalarOneWallExhaustion I isLower wall where
  cutoff n := if isLower then E.upper n else E.lower n
  cutoff_mem := by
    intro n
    have h := ((E.lower_initial n).trans (E.upper_initial n)).le
    cases isLower
    · exact E.inside n ⟨le_rfl, h⟩
    · exact E.inside n ⟨h, le_rfl⟩
  wall_gap := by
    intro n
    have h := ((E.lower_initial n).trans (E.upper_initial n)).le
    cases isLower
    · exact hside _ (E.inside n ⟨le_rfl, h⟩)
    · exact hside _ (E.inside n ⟨h, le_rfl⟩)
  ordered := by
    intro n m hnm
    cases isLower
    · exact E.lower_antitone hnm
    · exact E.upper_monotone hnm
  inside := by
    intro n
    have h := ((E.lower_initial n).trans (E.upper_initial n)).le
    cases isLower
    · exact Ico_subset_of_upper_endpoint hI hwall (E.inside n ⟨le_rfl, h⟩)
    · exact Ioc_subset_of_lower_endpoint hI hwall (E.inside n ⟨h, le_rfl⟩)
  covers := by
    intro y hy
    obtain ⟨n, hn⟩ := E.covers y hy
    cases isLower
    · exact ⟨n, hn.1⟩
    · exact ⟨n, hn.2⟩

/-- For a deterministic state in the half-closed interval, there is an actual
nested exhaustion whose artificial cutoff is strictly beyond it at every
index. -/
theorem exists_for_initial (hopen : IsOpen I) (hI : OrdConnected I)
    (hwall : wall ∈ closure I)
    (hside : ∀ y ∈ I, if isLower then wall < y else y < wall)
    {x : ℝ} (hx : x ∈ insert wall I) :
    ∃ E : ScalarOneWallExhaustion I isLower wall,
      ∀ n, x ∈ Icc (E.lower n) (E.upper n) ∧
        (if isLower then x < E.cutoff n else E.cutoff n < x) := by
  rcases hx with rfl | hx
  · obtain ⟨z, hz⟩ := (mem_closure_iff_frequently.mp hwall).exists
    obtain ⟨E⟩ := exists_scalarInteriorExhaustion hopen hI hz
    let F := ofInterior E hI hwall hside
    have hGap (n : ℕ) := F.wall_gap n
    refine ⟨F, fun n => ⟨?_, hGap n⟩⟩
    cases isLower
    · exact ⟨(hGap n).le, le_rfl⟩
    · exact ⟨le_rfl, (hGap n).le⟩
  · obtain ⟨E⟩ := exists_scalarInteriorExhaustion hopen hI hx
    let F := ofInterior E hI hwall hside
    refine ⟨F, fun n => ?_⟩
    have hSideX := hside x hx
    cases isLower
    · exact ⟨⟨(E.lower_initial n).le, hSideX.le⟩, E.lower_initial n⟩
    · exact ⟨⟨hSideX.le, (E.upper_initial n).le⟩, E.upper_initial n⟩

end ScalarOneWallExhaustion

end InterlacingDiffusions
