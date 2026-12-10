import GLNSpde.Entire.HuaPickrellMovingContourClocksLocal

/-! Common selected catalogue windows on a canonical continuous path space. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped NNReal

namespace GLNSpde
open Draft

variable {S : Type} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
  [PseudoMetrizableSpace S] [SecondCountableTopology S]

/-- The finite catalogue and the compact amplitude cap use the same
stopped observation interval from the selected start. -/
def hpCatalogueWindowStart (margins : ℕ → C(S, ℝ)) (K n : ℕ) (T : Time)
    (τ : Path S → Time) (p : Path S) : Time :=
  min (huaPickrellLocalContourSwitchTimes margins K (huaPickrellContourTolerance K) T n p) (τ p)

def hpCatalogueWindowStop (margins : ℕ → C(S, ℝ)) (K n : ℕ) (T : Time)
    (τ : Path S → Time) (t : Time) (p : Path S) : Time :=
  max (hpCatalogueWindowStart margins K n T τ p)
    (min t (hpCatalogueWindowStart margins K (n+1) T τ p))

def hpCatalogueWindowEvent (margins : ℕ → C(S, ℝ)) (K n k : ℕ) (T : Time)
    (τ : Path S → Time) (A : Set (Path S)) : Set (Path S) :=
  let ε := huaPickrellContourTolerance K
  let σ (n : ℕ) := huaPickrellLocalContourSwitchTimes margins K ε T n
  let r := huaPickrellContourSwitchTimes margins K ε T n
  let cat := huaPickrellCatalogueExit margins K ε T
  ({p | huaPickrellContourSwitchIndex margins K ε T n p = k} ∩ {p | r p ≤ cat p} ∩
    {p | σ n p < σ (n+1) p} ∩ A) ∩ {p | σ n p ≤ τ p}

theorem isStoppingTime_hpCatalogueWindowStart
    (margins : ℕ → C(S, ℝ)) (K n : ℕ) (T : Time)
    (τ : Path S → Time) (hτ : IsStoppingTime pathFiltration (fun p => (τ p : WithTop Time))) :
    IsStoppingTime pathFiltration
      (fun p => (hpCatalogueWindowStart margins K n T τ p : WithTop Time)) := by
  simpa only [hpCatalogueWindowStart, WithTop.coe_min] using
    (isStoppingTime_huaPickrellLocalContourSwitchTimes margins K (huaPickrellContourTolerance K) T n).min hτ

theorem continuous_hpCatalogueWindowStop (margins : ℕ → C(S, ℝ))
    (K n : ℕ) (T : Time) (τ : Path S → Time) (p : Path S) :
    Continuous (fun t => hpCatalogueWindowStop margins K n T τ t p) :=
  continuous_const.max (continuous_id.min continuous_const)

theorem hpCatalogueWindowStop_eq_start_of_le (margins : ℕ → C(S, ℝ))
    (K n : ℕ) (T : Time) (τ : Path S → Time) (p : Path S) {t : Time}
    (ht : t ≤ hpCatalogueWindowStart margins K n T τ p) :
    hpCatalogueWindowStop margins K n T τ t p = hpCatalogueWindowStart margins K n T τ p :=
  max_eq_left ((min_le_left _ _).trans ht)

/-- On an active untruncated interval the capped observation sees its
true starting point and the current time. -/
theorem hpCatalogueWindow_agrees_of_active
    (margins : ℕ → C(S, ℝ)) (K n : ℕ) (T : Time) (τ : Path S → Time)
    (A : Set (Path S)) {p : Path S} (hA : p ∈ A) {u : Time} :
    let ε := huaPickrellContourTolerance K
    let σ (n : ℕ) := huaPickrellLocalContourSwitchTimes margins K ε T n p
    let k := huaPickrellContourSwitchIndex margins K ε T n p
    σ n < σ (n+1) → u ∈ Icc (σ n) (σ (n+1)) → u ≤ τ p →
      p ∈ hpCatalogueWindowEvent margins K n k T τ A ∧
      hpCatalogueWindowStart margins K n T τ p = σ n ∧
      hpCatalogueWindowStop margins K n T τ u p = u := by
  intro ε σ k hAct hu hτ
  have hRaw : huaPickrellContourSwitchTimes margins K ε T n p ≤
      huaPickrellCatalogueExit margins K ε T p := by
    by_contra! h
    change min (huaPickrellContourSwitchTimes margins K ε T n p)
      (huaPickrellCatalogueExit margins K ε T p) < σ (n+1) at hAct
    rw [min_eq_right h.le] at hAct
    exact (min_le_right _ _).not_gt hAct
  have ha : hpCatalogueWindowStart margins K n T τ p = σ n := min_eq_left (hu.1.trans hτ)
  refine ⟨⟨⟨⟨⟨rfl, hRaw⟩, hAct⟩, hA⟩, hu.1.trans hτ⟩, ha, ?_⟩
  unfold hpCatalogueWindowStop
  rw [ha]
  change max (σ n) (min u (min (σ (n+1)) (τ p))) = u
  rw [min_eq_left (le_min hu.2 hτ), max_eq_right hu.1]


/-- The selector remains readable at the clipped start, including an
initial cap event and the requirement that the chart be active. -/
theorem measurableSet_hpCatalogueWindowEvent
    (margins : ℕ → C(S, ℝ)) (K n k : ℕ) (T : Time) (τ : Path S → Time)
    (hτ : IsStoppingTime pathFiltration (fun p => (τ p : WithTop Time)))
    (A : Set (Path S)) (hA : MeasurableSet[pathFiltration 0] A) :
    MeasurableSet[(isStoppingTime_hpCatalogueWindowStart margins K n T τ hτ).measurableSpace]
      (hpCatalogueWindowEvent margins K n k T τ A) := by
  let ε := huaPickrellContourTolerance K
  let σ (n : ℕ) := huaPickrellLocalContourSwitchTimes margins K ε T n
  let r := huaPickrellContourSwitchTimes margins K ε T n
  let cat := huaPickrellCatalogueExit margins K ε T
  let a := hpCatalogueWindowStart margins K n T τ
  let E := hpCatalogueWindowEvent margins K n k T τ A
  have ha := isStoppingTime_hpCatalogueWindowStart margins K n T τ hτ
  change MeasurableSet[ha.measurableSpace] E
  have hσ (m : ℕ) : IsStoppingTime pathFiltration (fun p => (σ m p : WithTop Time)) :=
    isStoppingTime_huaPickrellLocalContourSwitchTimes margins K ε T m
  have hSelect : MeasurableSet[(hσ n).measurableSpace]
      ({p | huaPickrellContourSwitchIndex margins K ε T n p = k} ∩ {p | r p ≤ cat p}) := by
    have hr := isStoppingTime_huaPickrellContourSwitchTimes margins K ε T n
    have hCat := isStoppingTime_huaPickrellCatalogueExit margins K ε T
    have hSel : MeasurableSet[hr.measurableSpace] {p | huaPickrellContourSwitchIndex margins K ε T n p = k} :=
      (measurable_huaPickrellContourSwitchIndex margins K ε T n) (measurableSet_singleton k)
    have hFS : (hσ n).measurableSpace = (hr.min hCat).measurableSpace := by
      ext1 A
      rw [(hσ n).measurableSet, (hr.min hCat).measurableSet]
      simp only [σ, huaPickrellLocalContourSwitchTimes, WithTop.coe_min] <;> rfl
    rw [hFS]
    simpa only [r, cat, WithTop.coe_le_coe]
      using hr.measurableSet_inter_le hCat _ hSel
  have hActive : MeasurableSet[(hσ n).measurableSpace] {p | σ n p < σ (n+1) p} := by
    simpa only [WithTop.coe_le_coe, Set.compl_ofPred, not_le]
      using ((hσ (n+1)).measurableSet_stopping_time_le (hσ n)).compl
  have hStart : MeasurableSet[(hσ n).measurableSpace] (A) := by
    have hz : IsStoppingTime pathFiltration (fun _ : (Path S) => ((0 : Time) : WithTop Time)) :=
      isStoppingTime_const _ _
    have hLe : (fun _ : (Path S) => ((0 : Time) : WithTop Time)) ≤ fun p => (σ n p : WithTop Time) :=
      fun p => WithTop.coe_le_coe.mpr (show (0 : Time) ≤ σ n p from zero_le)
    apply hz.measurableSpace_mono (hσ n) hLe
    rw [hz.measurableSet]
    exact ⟨(le_iSup (fun t => pathFiltration (S := S) t) 0) _ hA,
      fun t => (pathFiltration.mono (show (0 : Time) ≤ t from zero_le) _ hA).inter (hz t)⟩
  have hFS : ha.measurableSpace = ((hσ n).min hτ).measurableSpace := by
    ext1 A
    rw [ha.measurableSet, ((hσ n).min hτ).measurableSet]
    simp only [a, hpCatalogueWindowStart, WithTop.coe_min] <;> rfl
  rw [hFS]
  have h := (hσ n).measurableSet_inter_le hτ _ ((hSelect.inter hActive).inter hStart)
  simpa only [E, hpCatalogueWindowEvent, WithTop.coe_le_coe, ε, σ, r, cat] using h

end GLNSpde
