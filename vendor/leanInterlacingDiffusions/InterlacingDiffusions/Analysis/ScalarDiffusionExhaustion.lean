module

public import InterlacingDiffusions.Analysis.ScalarDiffusionScale
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Order.Compact

/-! Actual nested compact interval exhaustions of an arbitrary open interval,
including unbounded intervals. This is purely geometric interior localization. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace InterlacingDiffusions

/-- A nested compact exhaustion with the fixed initial point strictly inside
every member. No assumption about endpoint attainability is encoded. -/
structure ScalarInteriorExhaustion (I : Set ℝ) (x : ℝ) where
  lower : ℕ → ℝ
  upper : ℕ → ℝ
  lower_antitone : Antitone lower
  upper_monotone : Monotone upper
  lower_initial : ∀ n, lower n < x
  upper_initial : ∀ n, x < upper n
  inside : ∀ n, Icc (lower n) (upper n) ⊆ I
  covers : ∀ y ∈ I, ∃ n, y ∈ Ioo (lower n) (upper n)

/-- Openness supplies an actual closed interior interval about any point. -/
theorem scalar_open_interval_margin {I : Set ℝ} (hI : IsOpen I) {x : ℝ} (hx : x ∈ I) :
    ∃ l u : ℝ, l < x ∧ x < u ∧ Icc l u ⊆ I := by
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hI.mem_nhds hx)
  refine ⟨(a+x)/2, (x+b)/2, by linarith [hab.1], by linarith [hab.2], ?_⟩
  intro y hy
  apply hsub
  constructor <;> linarith [hy.1, hy.2, hab.1, hab.2]

/-- An actual open-interval exhaustion is constructed from a compact cover of
the open subtype, by taking the real minima/maxima and two fixed interior
points. Taking interval hulls stays inside by order connectedness. -/
theorem exists_scalarInteriorExhaustion {I : Set ℝ} (hI : IsOpen I) (hconn : OrdConnected I)
    {x : ℝ} (hx : x ∈ I) : Nonempty (ScalarInteriorExhaustion I x) := by
  let : LocallyCompactSpace I := hI.locallyCompactSpace
  let K := CompactExhaustion.choice I
  obtain ⟨a, c, hax, hxc, hacI⟩ := scalar_open_interval_margin hI hx
  have hac : a ≤ c := (hax.trans hxc).le
  have haI : a ∈ I := hacI ⟨le_rfl, hac⟩
  have hcI : c ∈ I := hacI ⟨hac, le_rfl⟩
  let F : ℕ → Set ℝ := fun n => insert a (insert c (Subtype.val '' K n))
  have hFc : ∀ n, IsCompact (F n) := fun n => ((K.isCompact n).image continuous_subtype_val).insert c |>.insert a
  have hFn : ∀ n, (F n).Nonempty := fun _ => ⟨a, Or.inl rfl⟩
  have hFI : ∀ n, F n ⊆ I := by
    intro n y hy
    rcases hy with rfl | rfl | ⟨z, _hz, rfl⟩
    · exact haI
    · exact hcI
    · exact z.property
  have hFm : Monotone F := by
    intro m n h y hy
    rcases hy with rfl | rfl | ⟨z, hz, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨z, K.subset h hz, rfl⟩)
  let lower := fun n => sInf (F n)
  let upper := fun n => sSup (F n)
  have hlow : ∀ n, lower n ∈ F n := fun n => (hFc n).sInf_mem (hFn n)
  have hup : ∀ n, upper n ∈ F n := fun n => (hFc n).sSup_mem (hFn n)
  refine ⟨{
    lower := lower
    upper := upper
    lower_antitone := fun m n h => csInf_le (hFc n).bddBelow (hFm h (hlow m))
    upper_monotone := fun m n h => le_csSup (hFc n).bddAbove (hFm h (hup m))
    lower_initial := fun n => (csInf_le (hFc n).bddBelow (show a ∈ F n from Or.inl rfl)).trans_lt hax
    upper_initial := fun n => hxc.trans_le (le_csSup (hFc n).bddAbove (show c ∈ F n from Or.inr (Or.inl rfl)))
    inside := fun n => hconn.out (hFI n (hlow n)) (hFI n (hup n))
    covers := ?_ }⟩
  intro y hy
  obtain ⟨l, u, hly, hyu, hluI⟩ := scalar_open_interval_margin hI hy
  have hlu : l ≤ u := (hly.trans hyu).le
  have hlI : l ∈ I := hluI ⟨le_rfl, hlu⟩
  have huI : u ∈ I := hluI ⟨hlu, le_rfl⟩
  obtain ⟨m, hm⟩ := K.exists_mem ⟨l, hlI⟩
  obtain ⟨n, hn⟩ := K.exists_mem ⟨u, huI⟩
  have hlF : l ∈ F (max m n) := Or.inr (Or.inr ⟨⟨l, hlI⟩, K.subset (le_max_left _ _) hm, rfl⟩)
  have huF : u ∈ F (max m n) := Or.inr (Or.inr ⟨⟨u, huI⟩, K.subset (le_max_right _ _) hn, rfl⟩)
  exact ⟨max m n, (csInf_le (hFc _).bddBelow hlF).trans_lt hly,
    hyu.trans_le (le_csSup (hFc _).bddAbove huF)⟩

/-- Each exhaustion member has an actual larger compact interior interval,
providing the auxiliary reflection walls used by the checked scalar producer. -/
theorem ScalarInteriorExhaustion.outer_margin {I : Set ℝ} {x : ℝ}
    (E : ScalarInteriorExhaustion I x) (hI : IsOpen I) (hconn : OrdConnected I) (n : ℕ) :
    ∃ A C : ℝ, A < E.lower n ∧ E.upper n < C ∧ Icc A C ⊆ I := by
  have hle : E.lower n ≤ E.upper n := ((E.lower_initial n).trans (E.upper_initial n)).le
  have hlI := E.inside n ⟨le_rfl, hle⟩
  have huI := E.inside n ⟨hle, le_rfl⟩
  obtain ⟨A, d, hAl, hld, hAI⟩ := scalar_open_interval_margin hI hlI
  obtain ⟨e, C, heu, huC, hCI⟩ := scalar_open_interval_margin hI huI
  have hA : A ∈ I := hAI ⟨le_rfl, (hAl.trans hld).le⟩
  have hC : C ∈ I := hCI ⟨(heu.trans huC).le, le_rfl⟩
  exact ⟨A, C, hAl, huC, hconn.out hA hC⟩

end InterlacingDiffusions
