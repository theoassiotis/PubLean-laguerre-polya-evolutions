import GLNSpde.Entire.HuaPickrellMovingContourClocks
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! Adapted contour selection and finite switching on each compact
good-catalogue event in §3.3. The margins are supplied as continuous
state observables, so the same clocks apply to pairs of contours. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Metric TopologicalSpace
open scoped NNReal Topology

namespace GLNSpde
open Draft

/-- A margin stays nonnegative through the closed exit, including
the endpoint of a capped interval. -/
theorem huaPickrellMarginExitAfter_nonneg_through {Ω : Type*} (g : Time → Ω → ℝ)
    (τ : Ω → Time) (T : Time) (ω : Ω) (hc : Continuous (fun t => g t ω))
    (hg : 0 < g (τ ω) ω) {u : Time}
    (hu : u ∈ Icc (τ ω) (huaPickrellMarginExitAfter g τ T ω)) : 0 ≤ g u ω := by
  by_cases he : τ ω = huaPickrellMarginExitAfter g τ T ω
  · have hh : u = τ ω := le_antisymm (hu.2.trans_eq he.symm) hu.1
    exact hh ▸ hg.le
  · have hcl : IsClosed {r : Time | 0 ≤ g r ω} := isClosed_le continuous_const hc
    have hsub : Ico (τ ω) (huaPickrellMarginExitAfter g τ T ω) ⊆ {r : Time | 0 ≤ g r ω} :=
      fun r hr => (huaPickrellMarginExitAfter_pos_before g τ T ω hr.1 hr.2).le
    have hcl' := hcl.closure_subset_iff.mpr hsub
    rw [closure_Ico he] at hcl'
    exact hcl' hu

section Choice

variable {E : Type} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]

/-- Choose a contour from the finite prefix, taking the most recent
index with margin above the threshold. Index zero is the default. -/
def huaPickrellChooseMargin (margins : ℕ → C(E, ℝ)) (θ : ℝ) : ℕ → E → ℕ
  | 0 => fun _ => 0
  | n+1 => fun x => if θ < margins (n+1) x then n+1 else huaPickrellChooseMargin margins θ n x

theorem measurable_huaPickrellChooseMargin (margins : ℕ → C(E, ℝ)) (θ : ℝ) (N : ℕ) :
    Measurable (huaPickrellChooseMargin margins θ N) := by
  induction N with
  | zero => exact measurable_const
  | succ n ih =>
    exact measurable_const.ite
      (isOpen_lt continuous_const (margins (n+1)).continuous).measurableSet ih

theorem huaPickrellChooseMargin_le (margins : ℕ → C(E, ℝ)) (θ : ℝ) (N : ℕ) (x : E) :
    huaPickrellChooseMargin margins θ N x ≤ N := by
  induction N with
  | zero => exact le_rfl
  | succ n ih =>
    by_cases h : θ < margins (n+1) x
    · simp [huaPickrellChooseMargin, h]
    · exact (ite_eq_right h).trans_le (ih.trans (Nat.le_succ n))

theorem lt_huaPickrellChooseMargin (margins : ℕ → C(E, ℝ)) (θ : ℝ) (N : ℕ) (x : E)
    (h : ∃ j ≤ N, θ < margins j x) :
    θ < margins (huaPickrellChooseMargin margins θ N x) x := by
  induction N with
  | zero =>
    obtain ⟨j, hj, hθ⟩ := h
    simpa [Nat.eq_zero_of_le_zero hj, huaPickrellChooseMargin] using hθ
  | succ n ih =>
    by_cases hn : θ < margins (n+1) x
    · simpa [huaPickrellChooseMargin, hn] using hn
    obtain ⟨j, hj, hjθ⟩ := h
    have hj' : j ≤ n := by
      by_contra! hlt
      have he : j = n+1 := by omega
      exact hn (he ▸ hjθ)
    simpa [huaPickrellChooseMargin, hn] using ih ⟨j, hj', hjθ⟩

/-- The finite catalogue covers the observed path up to the horizon
using contours with a strict positive margin. -/
def huaPickrellGoodMarginCatalogue (margins : ℕ → C(E, ℝ)) (θ : ℝ)
    (N : ℕ) (T : Time) : Set (Path E) :=
  {p | ∀ t ≤ T, ∃ j ≤ N, θ < margins j (p t)}

theorem isOpen_huaPickrellGoodMarginCatalogue (margins : ℕ → C(E, ℝ)) (θ : ℝ)
    (N : ℕ) (T : Time) : IsOpen (huaPickrellGoodMarginCatalogue margins θ N T) := by
  let U : Set E := ⋃ j : Fin (N+1), {x | θ < margins j.val x}
  have hU : IsOpen U := isOpen_iUnion fun j => isOpen_lt continuous_const (margins j.val).continuous
  have he : huaPickrellGoodMarginCatalogue margins θ N T =
      {p : Path E | MapsTo p (Icc 0 T) U} := by
    ext p
    change (∀ t ≤ T, ∃ j ≤ N, θ < margins j (p t)) ↔ MapsTo p (Icc 0 T) U
    constructor
    · intro hp t ht
      obtain ⟨j, hj, hjp⟩ := hp t ht.2
      exact mem_iUnion.mpr ⟨⟨j, Nat.lt_succ_iff.mpr hj⟩, hjp⟩
    · intro hp t ht
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hp ⟨zero_le, ht⟩)
      exact ⟨j.val, Nat.lt_succ_iff.mp j.isLt, hj⟩
  rw [he]
  exact ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc hU

variable [PseudoMetrizableSpace E] [SecondCountableTopology E]

private theorem stronglyAdapted_contourPath_eval :
    StronglyAdapted pathFiltration (fun t (p : Path E) => p t) := by
  intro t
  have hm : Measurable[(pathFiltration : Filtration Time
      (inferInstance : MeasurableSpace (Path E))) t] (fun p : Path E => p t) := by
    rw [measurable_iff_comap_le, Draft.pathFiltration]
    exact le_iSup (fun r : Iic t => MeasurableSpace.comap
      (fun p : Path E => p r.val) inferInstance) ⟨t, mem_Iic.mpr le_rfl⟩
  exact hm.stronglyMeasurable

theorem measurable_huaPickrellChooseMargin_stopped
    (margins : ℕ → C(E, ℝ)) (θ : ℝ) (N : ℕ) {τ : Path E → Time}
    (hτ : IsStoppingTime pathFiltration (fun p => (τ p : WithTop Time))) :
    Measurable[hτ.measurableSpace] (fun p => huaPickrellChooseMargin margins θ N (p (τ p))) :=
  (measurable_huaPickrellChooseMargin margins θ N).comp
    (measurable_stoppedValue
      (stronglyAdapted_contourPath_eval.isStronglyProgressive_of_continuous (fun p => p.continuous))
      hτ)

theorem stronglyAdapted_huaPickrellSelectedMargin (g : C(E, ℝ)) (ε : ℝ) :
    StronglyAdapted pathFiltration (fun t (p : Path E) => g (p t) - ε) :=
  fun t => (g.continuous.comp_stronglyMeasurable (stronglyAdapted_contourPath_eval t)).sub
    stronglyMeasurable_const

/-- Successively choose from the catalogue at margin (2epsilon)
and move to the first time its margin reaches (epsilon). -/
def huaPickrellContourSwitchTimes (margins : ℕ → C(E, ℝ)) (N : ℕ) (ε : ℝ) (T : Time) :
    ℕ → Path E → Time
  | 0 => fun _ => 0
  | n+1 => fun p =>
    let τ := huaPickrellContourSwitchTimes margins N ε T n
    let j := huaPickrellChooseMargin margins (2 * ε) N (p (τ p))
    huaPickrellMarginExitAfter (fun t q => margins j (q t) - ε) τ T p

/-- The contour index used on the next interval. -/
def huaPickrellContourSwitchIndex (margins : ℕ → C(E, ℝ)) (N : ℕ) (ε : ℝ)
    (T : Time) (n : ℕ) (p : Path E) : ℕ :=
  huaPickrellChooseMargin margins (2 * ε) N (p (huaPickrellContourSwitchTimes margins N ε T n p))

theorem isStoppingTime_huaPickrellContourSwitchTimes
    (margins : ℕ → C(E, ℝ)) (N : ℕ) (ε : ℝ) (T : Time) (n : ℕ) :
    IsStoppingTime pathFiltration (fun p => (huaPickrellContourSwitchTimes margins N ε T n p : WithTop Time)) := by
  induction n with
  | zero => exact isStoppingTime_const pathFiltration (0 : Time)
  | succ n ih =>
    exact isStoppingTime_huaPickrellSelectedMarginExitAfter
      (fun j t (p : Path E) => margins j (p t) - ε)
      (fun j => stronglyAdapted_huaPickrellSelectedMargin (margins j) ε)
      (fun j p => ((margins j).continuous.comp p.continuous).sub continuous_const)
      ih _ (measurable_huaPickrellChooseMargin_stopped margins (2 * ε) N ih) T

theorem measurable_huaPickrellContourSwitchIndex
    (margins : ℕ → C(E, ℝ)) (N : ℕ) (ε : ℝ) (T : Time) (n : ℕ) :
    Measurable[(isStoppingTime_huaPickrellContourSwitchTimes margins N ε T n).measurableSpace]
      (huaPickrellContourSwitchIndex margins N ε T n) :=
  measurable_huaPickrellChooseMargin_stopped margins (2 * ε) N
    (isStoppingTime_huaPickrellContourSwitchTimes margins N ε T n)

theorem huaPickrellContourSwitchTimes_le_cap (margins : ℕ → C(E, ℝ))
    (N : ℕ) (ε : ℝ) (T : Time) (p : Path E) (n : ℕ) :
    huaPickrellContourSwitchTimes margins N ε T n p ≤ T := by
  cases n with
  | zero => exact zero_le
  | succ n => exact huaPickrellMarginExitAfter_le_cap _ _ _ _

theorem monotone_huaPickrellContourSwitchTimes (margins : ℕ → C(E, ℝ))
    (N : ℕ) (ε : ℝ) (T : Time) (p : Path E) :
    Monotone (fun n => huaPickrellContourSwitchTimes margins N ε T n p) := by
  apply monotone_nat_of_le_succ
  intro n
  exact le_huaPickrellMarginExitAfter _ _ _ _ (huaPickrellContourSwitchTimes_le_cap _ _ _ _ _ _)

set_option maxHeartbeats 1000000 in
theorem huaPickrellContourSwitches_margin_through_of_available
    (margins : ℕ → C(E, ℝ)) (N : ℕ) {ε : ℝ} (hε : 0 < ε) (T : Time) (p : Path E)
    (n : ℕ) (hp : ∃ j ≤ N, 2 * ε < margins j (p (huaPickrellContourSwitchTimes margins N ε T n p)))
    {u : Time} (hu : u ∈ Icc (huaPickrellContourSwitchTimes margins N ε T n p)
      (huaPickrellContourSwitchTimes margins N ε T (n+1) p)) :
    ε ≤ margins (huaPickrellContourSwitchIndex margins N ε T n p) (p u) := by
  let τ := huaPickrellContourSwitchTimes margins N ε T n
  let j := huaPickrellContourSwitchIndex margins N ε T n p
  have hpos : 2 * ε < margins j (p (τ p)) :=
    lt_huaPickrellChooseMargin margins (2 * ε) N (p (τ p)) hp
  have hp' : 0 < margins j (p (τ p)) - ε := by
    linarith
  change u ∈ Icc (τ p) (huaPickrellMarginExitAfter (fun t (q : Path E) => margins j (q t) - ε) τ T p) at hu
  have h := huaPickrellMarginExitAfter_nonneg_through
    (fun t (q : Path E) => margins j (q t) - ε) τ T p
    (((margins j).continuous.comp p.continuous).sub continuous_const) hp' hu
  exact sub_nonneg.mp h

theorem huaPickrellContourSwitches_margin_through
    (margins : ℕ → C(E, ℝ)) (N : ℕ) {ε : ℝ} (hε : 0 < ε) (T : Time) (p : Path E)
    (hp : p ∈ huaPickrellGoodMarginCatalogue margins (2 * ε) N T) (n : ℕ)
    {u : Time} (hu : u ∈ Icc (huaPickrellContourSwitchTimes margins N ε T n p)
      (huaPickrellContourSwitchTimes margins N ε T (n+1) p)) :
    ε ≤ margins (huaPickrellContourSwitchIndex margins N ε T n p) (p u) :=
  huaPickrellContourSwitches_margin_through_of_available margins N hε T p n
    (hp _ (huaPickrellContourSwitchTimes_le_cap margins N ε T p n)) hu

/-- Finitely many switches suffice to reach any time up to which a
finite catalogue stays available with a fixed positive margin gap. -/
theorem exists_huaPickrellContourSwitchTime_le_of_available
    (margins : ℕ → C(E, ℝ)) (N : ℕ) {ε : ℝ} (hε : 0 < ε) (T : Time) (p : Path E)
    {S : Time} (hST : S ≤ T) (hp : ∀ t < S, ∃ j ≤ N, 2 * ε < margins j (p t)) :
    ∃ n : ℕ, S ≤ huaPickrellContourSwitchTimes margins N ε T n p := by
  let f (t : Time) (j : Fin (N+1)) := margins j.val (p t)
  have hf : Continuous f := continuous_pi fun j => (margins j.val).continuous.comp p.continuous
  have hUC : UniformContinuousOn f (Icc (0 : Time) T) := isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨δ, hδ, hUCδ⟩ := (Metric.uniformContinuousOn_iff.mp hUC) ε hε
  let τ (n : ℕ) := huaPickrellContourSwitchTimes margins N ε T n p
  have hτT (n : ℕ) : τ n ≤ T := huaPickrellContourSwitchTimes_le_cap _ _ _ _ _ _
  have hmon : Monotone τ := monotone_huaPickrellContourSwitchTimes _ _ _ _ _
  by_contra! hn
  have hdist (n : ℕ) : δ ≤ (τ (n+1) : ℝ) - (τ n : ℝ) := by
    let j := huaPickrellContourSwitchIndex margins N ε T n p
    have hj := huaPickrellChooseMargin_le margins (2 * ε) N (p (τ n))
    let J : Fin (N+1) := ⟨j, Nat.lt_succ_iff.mpr hj⟩
    have h0 : 2 * ε < margins j (p (τ n)) :=
      lt_huaPickrellChooseMargin margins (2 * ε) N _ (hp _ (hn n))
    have h1 := (huaPickrellMarginExitAfter_hit
      (fun t q => margins j (q t) - ε) (huaPickrellContourSwitchTimes margins N ε T n)
      T p (((margins j).continuous.comp p.continuous).sub continuous_const)
      ((hn (n+1)).trans_le hST)).2
    change margins j (p (τ (n+1))) - ε ≤ 0 at h1
    by_contra! hs
    have htime : dist (τ n) (τ (n+1)) < δ := by
      rw [dist_comm (τ n), NNReal.dist_eq, abs_of_nonneg
        (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hmon (Nat.le_succ n))))]
      exact hs
    have htest := hUCδ _ ⟨zero_le, hτT n⟩ _ ⟨zero_le, hτT (n+1)⟩ htime
    have hcomp := (dist_pi_le_iff (show 0 ≤ dist (f (τ n)) (f (τ (n+1))) from dist_nonneg)).mp
      (le_rfl : dist (f (τ n)) (f (τ (n+1))) ≤ _) J
    have hh := hcomp.trans_lt htest
    change dist (margins j (p (τ n))) (margins j (p (τ (n+1)))) < ε at hh
    rw [Real.dist_eq] at hh
    linarith only [h0, h1, (le_abs_self _).trans_lt hh]
  have hlinear (n : ℕ) : (n : ℝ) * δ ≤ (τ n : ℝ) := by
    induction n with
    | zero => simpa only [Nat.cast_zero, zero_mul] using (τ 0).coe_nonneg
    | succ n ih => rw [Nat.cast_succ, add_mul]; linarith only [ih, hdist n]
  obtain ⟨n, hn'⟩ := exists_nat_gt ((T : ℝ) / δ)
  have hlt := (div_lt_iff₀ hδ).mp hn'
  exact hlt.not_ge ((hlinear n).trans (NNReal.coe_le_coe.mpr (hτT n)))

/-- A finite good catalogue and a positive margin gap give finitely
many switches on the compact horizon. -/
theorem exists_huaPickrellContourSwitchTime_eq_cap
    (margins : ℕ → C(E, ℝ)) (N : ℕ) {ε : ℝ} (hε : 0 < ε) (T : Time) (p : Path E)
    (hp : p ∈ huaPickrellGoodMarginCatalogue margins (2 * ε) N T) :
    ∃ n : ℕ, huaPickrellContourSwitchTimes margins N ε T n p = T := by
  obtain ⟨n, hn⟩ := exists_huaPickrellContourSwitchTime_le_of_available margins N hε T p
    le_rfl (fun t ht => hp t ht.le)
  exact ⟨n, le_antisymm (huaPickrellContourSwitchTimes_le_cap _ _ _ _ _ _) hn⟩

/-- The selected index and the event its interval has started can
both be read from the deterministic-time filtration. -/
theorem measurableSet_huaPickrellContourSwitchIndex_started
    (margins : ℕ → C(E, ℝ)) (N : ℕ) (ε : ℝ) (T : Time) (n j : ℕ) (t : Time) :
    MeasurableSet[(pathFiltration : Filtration Time (inferInstance : MeasurableSpace (Path E))) t]
      ({p | huaPickrellContourSwitchIndex margins N ε T n p = j} ∩
        {p | huaPickrellContourSwitchTimes margins N ε T n p ≤ t}) := by
  have hm := (measurable_huaPickrellContourSwitchIndex margins N ε T n)
    (measurableSet_singleton j)
  rw [IsStoppingTime.measurableSet] at hm
  have h := hm.2 t
  have he : huaPickrellContourSwitchIndex margins N ε T n ⁻¹' {j} =
      {p | huaPickrellContourSwitchIndex margins N ε T n p = j} := by
    ext p
    exact mem_singleton_iff
  simpa only [he, WithTop.coe_le_coe] using h

/-- The positive tolerance for a finite prefix of the countable catalogue. -/
def huaPickrellContourTolerance (N : ℕ) : ℝ := 1 / ((N : ℝ) + 1)

theorem huaPickrellContourTolerance_pos (N : ℕ) : 0 < huaPickrellContourTolerance N := by
  unfold huaPickrellContourTolerance
  positivity

theorem antitone_huaPickrellContourTolerance : Antitone huaPickrellContourTolerance := by
  intro n m hnm
  unfold huaPickrellContourTolerance
  exact one_div_le_one_div_of_le (by positivity) (add_le_add_left (Nat.cast_le.mpr hnm) _)

/-- Adding contours and decreasing the tolerance preserves the
compact-horizon catalogue event. -/
theorem monotone_huaPickrellGoodMarginCatalogue (margins : ℕ → C(E, ℝ)) (T : Time) :
    Monotone (fun N => huaPickrellGoodMarginCatalogue margins (2 * huaPickrellContourTolerance N) N T) := by
  intro n m hnm p hp t ht
  obtain ⟨j, hj, hpos⟩ := hp t ht
  exact ⟨j, hj.trans hnm,
    (mul_le_mul_of_nonneg_left (antitone_huaPickrellContourTolerance hnm) (by norm_num)).trans_lt hpos⟩

/-- Pointwise positive margins on a compact path are exhausted by the
increasing open finite-catalogue events. -/
theorem exists_huaPickrellGoodMarginCatalogue
    (margins : ℕ → C(E, ℝ)) (T : Time) (p : Path E)
    (h : ∀ t ≤ T, ∃ j, 0 < margins j (p t)) :
    ∃ N, p ∈ huaPickrellGoodMarginCatalogue margins (2 * huaPickrellContourTolerance N) N T := by
  let U (n : ℕ) : Set Time :=
    ⋃ j : Fin (n+1), {t | 2 * huaPickrellContourTolerance n < margins j.val (p t)}
  have hU (n : ℕ) : IsOpen (U n) :=
    isOpen_iUnion fun j => isOpen_lt continuous_const ((margins j.val).continuous.comp p.continuous)
  have hTol : Tendsto (fun n => 2 * huaPickrellContourTolerance n) atTop (𝓝 0) := by
    simpa only [huaPickrellContourTolerance, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 : ℝ)
  have hCover : Icc 0 T ⊆ ⋃ n, U n := by
    intro t ht
    obtain ⟨j, hj⟩ := h t ht.2
    obtain ⟨n, hε, hjn⟩ := ((hTol.eventually_lt_const hj).and (eventually_ge_atTop j)).exists
    exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨⟨j, Nat.lt_succ_iff.mpr hjn⟩, hε⟩⟩
  obtain ⟨S, hS⟩ := isCompact_Icc.elim_finite_subcover U hU hCover
  classical
  let N := S.sup id
  refine ⟨N, ?_⟩
  intro t ht
  obtain ⟨n, hn, hnt⟩ := mem_iUnion₂.mp (hS ⟨zero_le, ht⟩)
  obtain ⟨j, hj⟩ := mem_iUnion.mp hnt
  have hnN : n ≤ N := Finset.le_sup (f := id) hn
  exact ⟨j.val, (Nat.lt_succ_iff.mp j.isLt).trans hnN,
    (mul_le_mul_of_nonneg_left (antitone_huaPickrellContourTolerance hnN) (by norm_num)).trans_lt hj⟩

end Choice

end GLNSpde
