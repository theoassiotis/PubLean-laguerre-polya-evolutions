import GLNSpde.Entire.HuaPickrellMovingContourClocksLocal
import GLNSpde.Stochastic.StoppedMartingale

/-! Glue a finite set of selected contour martingale increments. The
end clock on each selection event is pasted to the start clock on its
complement, so only ordinary continuous-time stopping is needed. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped NNReal Topology BigOperators

namespace GLNSpde
open Draft

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {F : Filtration Time mΩ}

theorem isStoppingTime_piecewise_of_measurable_at_start
    {σ τ : Ω → WithTop Time} (hσ : IsStoppingTime F σ) (hτ : IsStoppingTime F τ)
    (hle : σ ≤ τ) {A : Set Ω} [DecidablePred (· ∈ A)] (hA : MeasurableSet[hσ.measurableSpace] A) :
    IsStoppingTime F (A.piecewise τ σ) := by
  intro t
  have hA' : MeasurableSet[hτ.measurableSpace] A := hσ.measurableSpace_mono hτ hle A hA
  have he : {p | A.piecewise τ σ p ≤ t} =
      (A ∩ {p | τ p ≤ t}) ∪ (Aᶜ ∩ {p | σ p ≤ t}) := by
    ext p
    by_cases hp : p ∈ A <;> simp [Set.piecewise, hp]
  rw [he]
  have hc : MeasurableSet[hσ.measurableSpace] Aᶜ := hA.compl
  rw [IsStoppingTime.measurableSet] at hc hA'
  exact (hA'.2 t).union (hc.2 t)

/-- Select a stopped increment by an event observed at its start. -/
theorem martingale_huaPickrellSelectedStoppedIncrement [IsProbabilityMeasure P]
    {M : Process Ω ℝ} (hM : Martingale M F P) (hMc : ∀ p, Continuous (fun t => M t p))
    {σ τ : Ω → WithTop Time} (hσ : IsStoppingTime F σ) (hτ : IsStoppingTime F τ)
    (hle : σ ≤ τ) {A : Set Ω} (hA : MeasurableSet[hσ.measurableSpace] A) :
    Martingale (fun t => A.indicator (stoppedProcess M τ t - stoppedProcess M σ t)) F P := by
  classical
  have hρ := isStoppingTime_piecewise_of_measurable_at_start hσ hτ hle hA
  have hLeft := martingale_stoppedProcess_of_ae_eq hM.stronglyAdapted hMc hM (ae_of_all P hMc)
    hρ (fun _ => ae_eq_rfl)
  have hRight := martingale_stoppedProcess_of_ae_eq hM.stronglyAdapted hMc hM (ae_of_all P hMc)
    hσ (fun _ => ae_eq_rfl)
  convert hLeft.sub hRight using 1
  funext t p
  by_cases hp : p ∈ A
  · simp only [indicator_of_mem hp, Pi.sub_apply, stoppedProcess, Set.piecewise_eq_of_mem _ _ _ hp]
  · simp only [indicator_of_notMem hp, Pi.sub_apply, stoppedProcess,
      Set.piecewise_eq_of_notMem _ _ _ hp, sub_self]

private theorem martingale_contourFinsetSum {I : Type} [IsProbabilityMeasure P] (s : Finset I)
    (M : I → Process Ω ℝ) (hM : ∀ j ∈ s, Martingale (M j) F P) :
    Martingale (fun t p => ∑ j ∈ s, M j t p) F P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    convert martingale_zero ℝ F P using 1
    funext t p
    simp only [Finset.sum_empty, Pi.zero_apply]
  | insert j s hj ih =>
    have h := (hM j (Finset.mem_insert_self j s)).add
      (ih (fun i hi => hM i (Finset.mem_insert_of_mem hi)))
    convert h using 1
    funext t p
    simp only [Finset.sum_insert hj, Pi.add_apply]

section Catalogue

variable {E : Type} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [PseudoMetrizableSpace E] [SecondCountableTopology E]

def huaPickrellLocalContourSwitchSumIndexed (margins : ℕ → C(E, ℝ))
    (N : ℕ) (ε : ℝ) (T : Time) (K : ℕ) (M : ℕ → ℕ → Process (Path E) ℝ) :
    Process (Path E) ℝ :=
  let σ (n : ℕ) (p : Path E) : WithTop Time := huaPickrellLocalContourSwitchTimes margins N ε T n p
  let J := huaPickrellContourSwitchIndex margins N ε T
  fun t p => ∑ n ∈ Finset.range K, ∑ j ∈ Finset.range (N+1),
    ({q | J n q = j} : Set (Path E)).indicator
      (stoppedProcess (M n j) (σ (n+1)) t - stoppedProcess (M n j) (σ n) t) p

/-- Glue a finite prefix of the stopped selected increments with a chart martingale for each switch and candidate. For each
piece the start and end are the localized contour clocks, including on
paths where the catalogue failed before that piece could start. -/
theorem martingale_huaPickrellLocalContourSwitchSumIndexed_of_le_filtration
    {Q : Measure (Path E)} [IsProbabilityMeasure Q]
    (G : Filtration Time (inferInstance : MeasurableSpace (Path E)))
    (hG : ∀ t, (pathFiltration : Filtration Time (inferInstance : MeasurableSpace (Path E))) t ≤ G t)
    (margins : ℕ → C(E, ℝ))
    (N : ℕ) (ε : ℝ) (T : Time) (K : ℕ) (M : ℕ → ℕ → Process (Path E) ℝ)
    (hM : ∀ n j : ℕ, j ≤ N → Martingale (M n j) G Q)
    (hMc : ∀ n j : ℕ, j ≤ N → ∀ p, Continuous (fun t => M n j t p)) :
    Martingale (huaPickrellLocalContourSwitchSumIndexed margins N ε T K M) G Q := by
  dsimp only [huaPickrellLocalContourSwitchSumIndexed]
  apply martingale_contourFinsetSum
  intro n _
  apply martingale_contourFinsetSum
  intro j hj
  have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  let σ (p : Path E) : WithTop Time := huaPickrellContourSwitchTimes margins N ε T n p
  let τ (p : Path E) : WithTop Time := huaPickrellLocalContourSwitchTimes margins N ε T (n+1) p
  let α (p : Path E) : WithTop Time := huaPickrellLocalContourSwitchTimes margins N ε T n p
  let β (p : Path E) : WithTop Time := huaPickrellCatalogueExit margins N ε T p
  let A : Set (Path E) := {p | huaPickrellContourSwitchIndex margins N ε T n p = j}
  have hσ' := isStoppingTime_huaPickrellContourSwitchTimes margins N ε T n
  have hτ' := isStoppingTime_huaPickrellLocalContourSwitchTimes margins N ε T (n+1)
  have hσ : IsStoppingTime G σ := fun t => hG t _ (hσ' t)
  have hτ : IsStoppingTime G τ := fun t => hG t _ (hτ' t)
  have hRaw : MeasurableSet[hσ'.measurableSpace] A := by
    have h := (measurable_huaPickrellContourSwitchIndex margins N ε T n) (measurableSet_singleton j)
    convert h using 1
    ext p
    exact mem_singleton_iff.symm
  have hA : MeasurableSet[hσ.measurableSpace] A := by
    rw [IsStoppingTime.measurableSet] at hRaw ⊢
    exact ⟨iSup_mono hG _ hRaw.1, fun t => hG t _ (hRaw.2 t)⟩
  have hHat : IsStoppingTime G (fun p => max (σ p) (τ p)) := hσ.max hτ
  have h := martingale_huaPickrellSelectedStoppedIncrement (hM n j hjN) (hMc n j hjN)
    hσ hHat (fun _ => le_max_left _ _) hA
  have he : (fun t => A.indicator (stoppedProcess (M n j) (fun p => max (σ p) (τ p)) t -
      stoppedProcess (M n j) σ t)) = fun t => A.indicator
        (stoppedProcess (M n j) τ t - stoppedProcess (M n j) α t) := by
    funext t p
    by_cases hp : p ∈ A
    · simp only [indicator_of_mem hp, Pi.sub_apply]
      have ha : α p = min (σ p) (β p) := WithTop.coe_min _ _
      have ht : α p ≤ τ p := WithTop.coe_le_coe.mpr
        (monotone_huaPickrellLocalContourSwitchTimes margins N ε T p (Nat.le_succ n))
      by_cases hs : σ p ≤ β p
      · have ha' : α p = σ p := ha.trans (min_eq_left hs)
        have hh : σ p ≤ τ p := ha' ▸ ht
        simp only [stoppedProcess, max_eq_right hh, ha']
      · have hb : β p ≤ τ p := (ha.trans (min_eq_right (le_of_not_ge hs))) ▸ ht
        have ht' : τ p ≤ β p := WithTop.coe_le_coe.mpr (min_le_right _ _)
        have htEq := le_antisymm ht' hb
        have haEq := ha.trans (min_eq_right (le_of_not_ge hs))
        have hmax : max (σ p) (β p) = σ p := max_eq_left (le_of_not_ge hs)
        simp only [stoppedProcess, haEq, htEq, hmax, sub_self]
    · simp only [indicator_of_notMem hp]
  exact he ▸ h

theorem martingale_huaPickrellLocalContourSwitchSumIndexed
    {Q : Measure (Path E)} [IsProbabilityMeasure Q] (margins : ℕ → C(E, ℝ))
    (N : ℕ) (ε : ℝ) (T : Time) (K : ℕ) (M : ℕ → ℕ → Process (Path E) ℝ)
    (hM : ∀ n j : ℕ, j ≤ N → Martingale (M n j) pathFiltration Q)
    (hMc : ∀ n j : ℕ, j ≤ N → ∀ p, Continuous (fun t => M n j t p)) :
    Martingale (huaPickrellLocalContourSwitchSumIndexed margins N ε T K M) pathFiltration Q :=
  martingale_huaPickrellLocalContourSwitchSumIndexed_of_le_filtration pathFiltration
    (fun _ => le_rfl) margins N ε T K M hM hMc

def huaPickrellLocalContourSwitchSum (margins : ℕ → C(E, ℝ))
    (N : ℕ) (ε : ℝ) (T : Time) (K : ℕ) (M : ℕ → Process (Path E) ℝ) :
    Process (Path E) ℝ :=
  huaPickrellLocalContourSwitchSumIndexed margins N ε T K (fun _ => M)

/-- A chart martingale used at every occurrence of the same contour. -/
theorem martingale_huaPickrellLocalContourSwitchSum
    {Q : Measure (Path E)} [IsProbabilityMeasure Q] (margins : ℕ → C(E, ℝ))
    (N : ℕ) (ε : ℝ) (T : Time) (K : ℕ) (M : ℕ → Process (Path E) ℝ)
    (hM : ∀ j ≤ N, Martingale (M j) pathFiltration Q)
    (hMc : ∀ j ≤ N, ∀ p, Continuous (fun t => M j t p)) :
    Martingale (huaPickrellLocalContourSwitchSum margins N ε T K M) pathFiltration Q := by
  exact martingale_huaPickrellLocalContourSwitchSumIndexed margins N ε T K (fun _ => M)
    (fun _ => hM) (fun _ => hMc)

end Catalogue

end GLNSpde
