import GLNSpde.Entire.HuaPickrellMovingContourClocksSelection

/-! Localization when an ex-ante catalogue ceases to cover the observed
path. Every nonempty selected interval is certified by information at
its starting clock. No compact-horizon event enters the filtration. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped NNReal Topology

namespace GLNSpde
open Draft

variable {E : Type} [TopologicalSpace E]

/-- The largest of the finitely many candidate margins. -/
def huaPickrellCatalogueMargin (margins : ℕ → C(E, ℝ)) : ℕ → C(E, ℝ)
  | 0 => margins 0
  | n+1 => ⟨fun x => max (margins (n+1) x) (huaPickrellCatalogueMargin margins n x),
      (margins (n+1)).continuous.max (huaPickrellCatalogueMargin margins n).continuous⟩

theorem lt_huaPickrellCatalogueMargin_iff (margins : ℕ → C(E, ℝ)) (N : ℕ) (x : E) (θ : ℝ) :
    θ < huaPickrellCatalogueMargin margins N x ↔ ∃ j ≤ N, θ < margins j x := by
  induction N with
  | zero => simp [huaPickrellCatalogueMargin]
  | succ N ih =>
    change θ < max (margins (N+1) x) (huaPickrellCatalogueMargin margins N x) ↔ _
    rw [lt_max_iff, ih]
    constructor
    · rintro (h | ⟨j, hj, h⟩)
      · exact ⟨N+1, le_rfl, h⟩
      · exact ⟨j, hj.trans (Nat.le_succ N), h⟩
    · rintro ⟨j, hj, h⟩
      rcases eq_or_lt_of_le hj with he | hl
      · exact Or.inl (he ▸ h)
      · exact Or.inr ⟨j, Nat.lt_succ_iff.mp hl, h⟩

/-- Stop before the finite catalogue lacks a contour with margin
strictly above the selection threshold, and cap at the fixed horizon. -/
def huaPickrellCatalogueExit (margins : ℕ → C(E, ℝ)) (N : ℕ) (ε : ℝ) (T : Time)
    (p : Path E) : Time :=
  huaPickrellMarginExitAfter (fun t (q : Path E) => huaPickrellCatalogueMargin margins N (q t) - 2 * ε)
    (fun _ => 0) T p

theorem huaPickrellCatalogueExit_le (margins : ℕ → C(E, ℝ)) (N : ℕ) (ε : ℝ)
    (T : Time) (p : Path E) : huaPickrellCatalogueExit margins N ε T p ≤ T :=
  huaPickrellMarginExitAfter_le_cap _ _ _ _

theorem huaPickrellCatalogue_available_before_exit (margins : ℕ → C(E, ℝ))
    (N : ℕ) (ε : ℝ) (T : Time) (p : Path E) {t : Time}
    (ht : t < huaPickrellCatalogueExit margins N ε T p) :
    ∃ j ≤ N, 2 * ε < margins j (p t) := by
  apply (lt_huaPickrellCatalogueMargin_iff margins N (p t) (2 * ε)).mp
  exact sub_pos.mp (huaPickrellMarginExitAfter_pos_before
    (fun t (q : Path E) => huaPickrellCatalogueMargin margins N (q t) - 2 * ε)
    (fun _ => 0) T p zero_le ht)

theorem huaPickrellCatalogueExit_eq_of_good (margins : ℕ → C(E, ℝ))
    (N : ℕ) (ε : ℝ) (T : Time) (p : Path E)
    (hp : p ∈ huaPickrellGoodMarginCatalogue margins (2 * ε) N T) :
    huaPickrellCatalogueExit margins N ε T p = T := by
  have hle := huaPickrellCatalogueExit_le margins N ε T p
  apply hle.eq_of_not_lt
  intro hlt
  have hhit := (huaPickrellMarginExitAfter_hit
    (fun t (q : Path E) => huaPickrellCatalogueMargin margins N (q t) - 2 * ε)
    (fun _ => 0) T p (((huaPickrellCatalogueMargin margins N).continuous.comp
      p.continuous).sub continuous_const) hlt).2
  exact (sub_nonpos.mp hhit).not_gt
    ((lt_huaPickrellCatalogueMargin_iff margins N _ _).mpr (hp _ hle))

/-- Adding candidates, lowering the margin threshold, or extending the
horizon can only increase the available time. -/
theorem huaPickrellCatalogueExit_mono (margins : ℕ → C(E, ℝ))
    {N N' : ℕ} (hN : N ≤ N') {ε ε' : ℝ} (hε : ε' ≤ ε) {T T' : Time} (hT : T ≤ T')
    (p : Path E) : huaPickrellCatalogueExit margins N ε T p ≤
      huaPickrellCatalogueExit margins N' ε' T' p := by
  apply le_of_not_gt
  intro hlt
  have hHit := (huaPickrellMarginExitAfter_hit
    (fun t (q : Path E) => huaPickrellCatalogueMargin margins N' (q t) - 2 * ε')
    (fun _ => 0) T' p (((huaPickrellCatalogueMargin margins N').continuous.comp
      p.continuous).sub continuous_const)
    (hlt.trans_le ((huaPickrellCatalogueExit_le margins N ε T p).trans hT))).2
  obtain ⟨j, hj, hgood⟩ := huaPickrellCatalogue_available_before_exit margins N ε T p hlt
  have hp : 2 * ε' < margins j (p (huaPickrellCatalogueExit margins N' ε' T' p)) := by
    linarith only [hgood, hε]
  exact (sub_nonpos.mp hHit).not_gt
    ((lt_huaPickrellCatalogueMargin_iff margins N' _ _).mpr ⟨j, hj.trans hN, hp⟩)

variable [MeasurableSpace E] [BorelSpace E] [PseudoMetrizableSpace E] [SecondCountableTopology E]

theorem isStoppingTime_huaPickrellCatalogueExit (margins : ℕ → C(E, ℝ))
    (N : ℕ) (ε : ℝ) (T : Time) :
    IsStoppingTime pathFiltration (fun (p : Path E) => (huaPickrellCatalogueExit margins N ε T p : WithTop Time)) :=
  isStoppingTime_huaPickrellMarginExitAfter _
    (stronglyAdapted_huaPickrellSelectedMargin (huaPickrellCatalogueMargin margins N) (2 * ε))
    (fun p => ((huaPickrellCatalogueMargin margins N).continuous.comp p.continuous).sub
      continuous_const) (isStoppingTime_const pathFiltration (0 : Time)) T

/-- Every switch is capped by the observed lifetime of the catalogue. -/
def huaPickrellLocalContourSwitchTimes (margins : ℕ → C(E, ℝ))
    (N : ℕ) (ε : ℝ) (T : Time) (n : ℕ) (p : Path E) : Time :=
  min (huaPickrellContourSwitchTimes margins N ε T n p) (huaPickrellCatalogueExit margins N ε T p)

theorem isStoppingTime_huaPickrellLocalContourSwitchTimes (margins : ℕ → C(E, ℝ))
    (N : ℕ) (ε : ℝ) (T : Time) (n : ℕ) :
    IsStoppingTime pathFiltration (fun (p : Path E) => (huaPickrellLocalContourSwitchTimes margins N ε T n p : WithTop Time)) := by
  have h := (isStoppingTime_huaPickrellContourSwitchTimes margins N ε T n).min
    (isStoppingTime_huaPickrellCatalogueExit margins N ε T)
  simpa only [huaPickrellLocalContourSwitchTimes, WithTop.coe_min] using h

theorem monotone_huaPickrellLocalContourSwitchTimes (margins : ℕ → C(E, ℝ))
    (N : ℕ) (ε : ℝ) (T : Time) (p : Path E) :
    Monotone (fun n => huaPickrellLocalContourSwitchTimes margins N ε T n p) := by
  intro n m hnm
  apply min_le_min_right
  exact monotone_huaPickrellContourSwitchTimes margins N ε T p hnm

/-- The bounded interval is valid through its right endpoint whenever
it has positive length. This assertion holds on every path. -/
theorem huaPickrellLocalContourSwitches_margin_through (margins : ℕ → C(E, ℝ))
    (N : ℕ) {ε : ℝ} (hε : 0 < ε) (T : Time) (p : Path E) (n : ℕ)
    (hActive : huaPickrellLocalContourSwitchTimes margins N ε T n p <
      huaPickrellLocalContourSwitchTimes margins N ε T (n+1) p)
    {u : Time} (hu : u ∈ Icc (huaPickrellLocalContourSwitchTimes margins N ε T n p)
      (huaPickrellLocalContourSwitchTimes margins N ε T (n+1) p)) :
    ε ≤ margins (huaPickrellContourSwitchIndex margins N ε T n p) (p u) := by
  let τ (k : ℕ) := huaPickrellContourSwitchTimes margins N ε T k p
  let S := huaPickrellCatalogueExit margins N ε T p
  change min (τ n) S < min (τ (n+1)) S at hActive
  have hs : τ n < S := by
    by_contra! h
    rw [min_eq_right h] at hActive
    exact (min_le_right _ _).not_gt hActive
  change u ∈ Icc (min (τ n) S) (min (τ (n+1)) S) at hu
  rw [min_eq_left hs.le] at hu
  exact huaPickrellContourSwitches_margin_through_of_available margins N hε T p n
    (huaPickrellCatalogue_available_before_exit margins N ε T p hs)
    ⟨hu.1, hu.2.trans (min_le_left _ _)⟩

/-- The time before catalogue failure is covered by finitely many safe
intervals even on paths where the catalogue eventually fails. -/
theorem exists_huaPickrellLocalContourSwitchTime_eq_exit (margins : ℕ → C(E, ℝ))
    (N : ℕ) {ε : ℝ} (hε : 0 < ε) (T : Time) (p : Path E) :
    ∃ n, huaPickrellLocalContourSwitchTimes margins N ε T n p =
      huaPickrellCatalogueExit margins N ε T p := by
  obtain ⟨n, hn⟩ := exists_huaPickrellContourSwitchTime_le_of_available margins N hε T p
    (huaPickrellCatalogueExit_le margins N ε T p)
    (fun _ ht => huaPickrellCatalogue_available_before_exit margins N ε T p ht)
  exact ⟨n, min_eq_right hn⟩

/-- The current contour of a left-open, right-closed interval is
readable in the deterministic-time filtration. -/
theorem measurableSet_huaPickrellLocalContourSwitchIndex_on (margins : ℕ → C(E, ℝ))
    (N : ℕ) (ε : ℝ) (T : Time) (n j : ℕ) (t : Time) :
    MeasurableSet[(pathFiltration : Filtration Time (inferInstance : MeasurableSpace (Path E))) t]
      ({p | huaPickrellContourSwitchIndex margins N ε T n p = j} ∩
        {p | huaPickrellContourSwitchTimes margins N ε T n p < t} ∩
        {p | t ≤ huaPickrellLocalContourSwitchTimes margins N ε T (n+1) p}) := by
  have hStart := measurableSet_huaPickrellContourSwitchIndex_started margins N ε T n j t
  have hLt := (isStoppingTime_huaPickrellContourSwitchTimes margins N ε T n).measurableSet_lt t
  have hGe := (isStoppingTime_huaPickrellLocalContourSwitchTimes margins N ε T (n+1)).measurableSet_ge t
  rw [show ({p | huaPickrellContourSwitchIndex margins N ε T n p = j} ∩
        {p | huaPickrellContourSwitchTimes margins N ε T n p < t}) =
      ({p | huaPickrellContourSwitchIndex margins N ε T n p = j} ∩
        {p | huaPickrellContourSwitchTimes margins N ε T n p ≤ t}) ∩
        {p | huaPickrellContourSwitchTimes margins N ε T n p < t} by
    ext p
    simp only [mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h => ⟨⟨h.1, h.2.le⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩]
  exact (hStart.inter (by simpa only [WithTop.coe_lt_coe] using hLt)).inter
    (by simpa only [WithTop.coe_le_coe] using hGe)

end GLNSpde
