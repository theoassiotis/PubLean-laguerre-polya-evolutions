import GLNSpde.Entire.HuaPickrellMovingContourClocksMartingale
import ISDE.Probability.L2BoundedMartingaleLimit

/-! Identification of a stopped process from chartwise increments on
the moving rational contour intervals. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped NNReal Topology BigOperators

namespace GLNSpde
open Draft

variable {E : Type} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [PseudoMetrizableSpace E] [SecondCountableTopology E]

private theorem stoppedProcess_coe_apply {Ω : Type} (Y : Process Ω ℝ) (σ : Ω → Time)
    (t : Time) (p : Ω) : stoppedProcess Y (fun q => (σ q : WithTop Time)) t p = Y (min t (σ p)) p := by
  simp only [stoppedProcess, ← WithTop.coe_min, WithTop.untopA_eq_untop WithTop.coe_ne_top,
    WithTop.untop_coe]

/-- On each nonempty chart interval the target has the increments of
the selected chart process. -/
def huaPickrellContourIncrementAgreementIndexed (margins : ℕ → C(E, ℝ)) (N : ℕ)
    (ε : ℝ) (T : Time) (M : ℕ → ℕ → Process (Path E) ℝ) (Y : Process (Path E) ℝ) (p : Path E) : Prop :=
  let σ (n : ℕ) := huaPickrellLocalContourSwitchTimes margins N ε T n p
  let j (n : ℕ) := huaPickrellContourSwitchIndex margins N ε T n p
  ∀ n u, σ n < σ (n+1) → u ∈ Icc (σ n) (σ (n+1)) →
    Y u p - Y (σ n) p = M n (j n) u p - M n (j n) (σ n) p

/-- Chartwise agreement required only through an additional bounded
localization, for example a norm bound on the entire-function jets. -/
def huaPickrellContourIncrementAgreementThroughIndexed (margins : ℕ → C(E, ℝ)) (N : ℕ)
    (ε : ℝ) (T : Time) (M : ℕ → ℕ → Process (Path E) ℝ) (Y : Process (Path E) ℝ)
    (ρ : Path E → Time) (p : Path E) : Prop :=
  let σ (n : ℕ) := huaPickrellLocalContourSwitchTimes margins N ε T n p
  let j (n : ℕ) := huaPickrellContourSwitchIndex margins N ε T n p
  ∀ n u, σ n < σ (n+1) → u ∈ Icc (σ n) (σ (n+1)) → u ≤ ρ p →
    Y u p - Y (σ n) p = M n (j n) u p - M n (j n) (σ n) p

theorem huaPickrellContourIncrementAgreementIndexed_of_through (margins : ℕ → C(E, ℝ)) (N : ℕ)
    (ε : ℝ) (T : Time) (M : ℕ → ℕ → Process (Path E) ℝ) (Y : Process (Path E) ℝ)
    (ρ : Path E → Time) (p : Path E)
    (h : huaPickrellContourIncrementAgreementThroughIndexed margins N ε T M Y ρ p) :
    let κ (q : Path E) : WithTop Time := ρ q
    huaPickrellContourIncrementAgreementIndexed margins N ε T (fun n j => stoppedProcess (M n j) κ)
      (stoppedProcess Y κ) p := by
  dsimp only [huaPickrellContourIncrementAgreementIndexed]
  intro n u hActive hu
  let σ (n : ℕ) := huaPickrellLocalContourSwitchTimes margins N ε T n p
  simp only [stoppedProcess_coe_apply]
  by_cases hr : ρ p ≤ σ n
  · rw [min_eq_right hr, min_eq_right (hr.trans hu.1), sub_self, sub_self]
  · have hr' : σ n ≤ ρ p := le_of_not_ge hr
    rw [min_eq_left hr']
    exact h n (min u (ρ p)) hActive ⟨le_min hu.1 hr', (min_le_left _ _).trans hu.2⟩
      (min_le_right _ _)

/-- Exact telescoping through any finite prefix of moving chart
intervals, including degenerate intervals. -/
theorem huaPickrellLocalContourSwitchSumIndexed_eq_stopped (margins : ℕ → C(E, ℝ))
    (N : ℕ) (ε : ℝ) (T : Time) (M : ℕ → ℕ → Process (Path E) ℝ) (Y : Process (Path E) ℝ)
    (p : Path E) (hY₀ : Y 0 p = 0)
    (hEq : huaPickrellContourIncrementAgreementIndexed margins N ε T M Y p) (K : ℕ) (t : Time) :
    huaPickrellLocalContourSwitchSumIndexed margins N ε T K M t p =
      Y (min t (huaPickrellLocalContourSwitchTimes margins N ε T K p)) p := by
  classical
  let σ (n : ℕ) := huaPickrellLocalContourSwitchTimes margins N ε T n p
  let j (n : ℕ) := huaPickrellContourSwitchIndex margins N ε T n p
  have hσ : Monotone σ := monotone_huaPickrellLocalContourSwitchTimes margins N ε T p
  have hj (n : ℕ) : j n ∈ Finset.range (N+1) := Finset.mem_range.mpr
    (Nat.lt_succ_iff.mpr (huaPickrellChooseMargin_le margins (2 * ε) N _))
  have hStep (n : ℕ) : M n (j n) (min t (σ (n+1))) p - M n (j n) (min t (σ n)) p =
      Y (min t (σ (n+1))) p - Y (min t (σ n)) p := by
    by_cases h : t ≤ σ n
    · rw [min_eq_left h, min_eq_left (h.trans (hσ (Nat.le_succ n))), sub_self, sub_self]
    · have hst : σ n ≤ t := le_of_not_ge h
      rw [min_eq_right hst]
      rcases lt_or_eq_of_le (hσ (Nat.le_succ n)) with hs | hs
      · exact (hEq n _ hs ⟨le_min hst hs.le, min_le_right _ _⟩).symm
      · rw [← hs, min_eq_right hst, sub_self, sub_self]
  unfold huaPickrellLocalContourSwitchSumIndexed
  calc
    _ = ∑ n ∈ Finset.range K, (Y (min t (σ (n+1))) p - Y (min t (σ n)) p) := by
      apply Finset.sum_congr rfl
      intro n _
      rw [Finset.sum_eq_single (j n)]
      · have hm : p ∈ {q : Path E | huaPickrellContourSwitchIndex margins N ε T n q = j n} := rfl
        rw [indicator_of_mem hm]
        simpa only [Pi.sub_apply, stoppedProcess_coe_apply] using hStep n
      · intro k _ hk
        exact indicator_of_notMem (show p ∉ {q | huaPickrellContourSwitchIndex margins N ε T n q = k}
          from fun he => hk he.symm) _
      · exact fun he => False.elim (he (hj n))
    _ = Y (min t (σ K)) p := by
      rw [Finset.sum_range_sub (fun n => Y (min t (σ n)) p)]
      have hσ₀ : σ 0 = 0 := min_eq_left zero_le
      rw [hσ₀, min_eq_right zero_le, hY₀, sub_zero]

/-- Stop exactly at loss of the catalogue if the already glued target
is bounded up to that time. The switch count is pathwise finite and
may be unbounded across paths. -/
theorem martingale_stoppedProcess_of_huaPickrellContourIncrementAgreementIndexed_of_le_filtration
    {Q : Measure (Path E)} [IsProbabilityMeasure Q]
    (G : Filtration Time (inferInstance : MeasurableSpace (Path E)))
    (hG : ∀ t, (pathFiltration : Filtration Time (inferInstance : MeasurableSpace (Path E))) t ≤ G t)
    (margins : ℕ → C(E, ℝ))
    (N : ℕ) {ε : ℝ} (hε : 0 < ε) (T : Time)
    (M : ℕ → ℕ → Process (Path E) ℝ) (Y : Process (Path E) ℝ)
    (hM : ∀ n j : ℕ, j ≤ N → Martingale (M n j) G Q)
    (hMc : ∀ n j : ℕ, j ≤ N → ∀ p, Continuous (fun t => M n j t p))
    (hYa : StronglyAdapted G Y) (hYc : ∀ p, Continuous (fun t => Y t p))
    (hY₀ : ∀ᵐ p ∂Q, Y 0 p = 0)
    (hEq : ∀ᵐ p ∂Q, huaPickrellContourIncrementAgreementIndexed margins N ε T M Y p)
    (D : ℝ) (hD : 0 ≤ D)
    (hBound : ∀ᵐ p ∂Q, ∀ t ≤ huaPickrellCatalogueExit margins N ε T p, ‖Y t p‖ ≤ D) :
    Martingale (stoppedProcess Y (fun p => (huaPickrellCatalogueExit margins N ε T p : WithTop Time)))
      G Q := by
  let A (K : ℕ) := huaPickrellLocalContourSwitchSumIndexed margins N ε T K M
  let S (p : Path E) := huaPickrellCatalogueExit margins N ε T p
  let U := stoppedProcess Y (fun p => (S p : WithTop Time))
  have hA (K : ℕ) : Martingale (A K) G Q :=
    martingale_huaPickrellLocalContourSwitchSumIndexed_of_le_filtration G hG margins N ε T K M hM hMc
  have hU : StronglyAdapted G U :=
    hYa.stoppedProcess hYc (fun t => hG t _ (isStoppingTime_huaPickrellCatalogueExit margins N ε T t))
  have hAe : ∀ᵐ p ∂Q, ∀ K t, A K t p =
      Y (min t (huaPickrellLocalContourSwitchTimes margins N ε T K p)) p := by
    filter_upwards [hY₀, hEq] with p h₀ hE K t
    exact huaPickrellLocalContourSwitchSumIndexed_eq_stopped margins N ε T M Y p h₀ hE K t
  have hLim (t : Time) : ∀ᵐ p ∂Q, Tendsto (fun K => A K t p) atTop (𝓝 (U t p)) := by
    filter_upwards [hAe] with p hp
    obtain ⟨k, hk⟩ := exists_huaPickrellLocalContourSwitchTime_eq_exit margins N hε T p
    change _ = S p at hk
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop k] with K hK
    have hK' : huaPickrellLocalContourSwitchTimes margins N ε T K p = S p := by
      apply le_antisymm (min_le_right _ _)
      change S p ≤ huaPickrellLocalContourSwitchTimes margins N ε T K p
      rw [← hk]
      exact monotone_huaPickrellLocalContourSwitchTimes margins N ε T p hK
    rw [hp K t, hK']
    exact stoppedProcess_coe_apply Y S t p
  have hDom (K : ℕ) (t : Time) : ∀ᵐ p ∂Q, ‖A K t p‖ ≤ D := by
    filter_upwards [hAe, hBound] with p hp hB
    rw [hp K t]
    exact hB _ ((min_le_right _ _).trans (min_le_right _ _))
  apply (ISDE.martingale_of_ae_tendsto_of_uniform_secondMoment G A U hA hU hLim
    (fun _ => D ^ 2) ?_).1
  intro K t
  have hMeas := ((hA K).integrable t).aestronglyMeasurable.pow 2
  have hSq : ∀ᵐ p ∂Q, (A K t p) ^ 2 ≤ D ^ 2 := by
    filter_upwards [hDom K t] with p hp
    rw [← sq_abs (A K t p)]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa only [Real.norm_eq_abs] using hp) _
  have hInt : Integrable (fun p => A K t p ^ 2) Q :=
    (integrable_const (D ^ 2)).mono' hMeas (hSq.mono fun p hp => by
      simpa only [Real.norm_of_nonneg (sq_nonneg (A K t p))] using hp)
  exact ⟨hInt, by simpa using integral_mono_ae hInt (integrable_const (D ^ 2)) hSq⟩

theorem martingale_stoppedProcess_of_huaPickrellContourIncrementAgreementIndexed
    {Q : Measure (Path E)} [IsProbabilityMeasure Q] (margins : ℕ → C(E, ℝ))
    (N : ℕ) {ε : ℝ} (hε : 0 < ε) (T : Time)
    (M : ℕ → ℕ → Process (Path E) ℝ) (Y : Process (Path E) ℝ)
    (hM : ∀ n j : ℕ, j ≤ N → Martingale (M n j) pathFiltration Q)
    (hMc : ∀ n j : ℕ, j ≤ N → ∀ p, Continuous (fun t => M n j t p))
    (hYa : StronglyAdapted pathFiltration Y) (hYc : ∀ p, Continuous (fun t => Y t p))
    (hY₀ : ∀ᵐ p ∂Q, Y 0 p = 0)
    (hEq : ∀ᵐ p ∂Q, huaPickrellContourIncrementAgreementIndexed margins N ε T M Y p)
    (D : ℝ) (hD : 0 ≤ D)
    (hBound : ∀ᵐ p ∂Q, ∀ t ≤ huaPickrellCatalogueExit margins N ε T p, ‖Y t p‖ ≤ D) :
    Martingale (stoppedProcess Y (fun p => (huaPickrellCatalogueExit margins N ε T p : WithTop Time)))
      pathFiltration Q := by
  exact martingale_stoppedProcess_of_huaPickrellContourIncrementAgreementIndexed_of_le_filtration
    pathFiltration (fun _ => le_rfl) margins N hε T M Y hM hMc hYa hYc hY₀ hEq D hD hBound

private theorem continuous_coeStoppedProcess {Ω : Type} (Z : Process Ω ℝ)
    (hZ : ∀ p, Continuous (fun t => Z t p)) (ρ : Ω → Time) (p : Ω) :
    Continuous (fun t => stoppedProcess Z (fun q => (ρ q : WithTop Time)) t p) := by
  simp only [stoppedProcess_coe_apply]
  exact (hZ p).comp (continuous_id.min continuous_const)

/-- An additional raw stop bounds the target and restricts chartwise
agreement. The claim stops at the earlier of the two clocks. -/
theorem martingale_stoppedProcess_of_huaPickrellContourIncrementAgreementThroughIndexed_of_le_filtration
    {Q : Measure (Path E)} [IsProbabilityMeasure Q]
    (G : Filtration Time (inferInstance : MeasurableSpace (Path E)))
    (hG : ∀ t, (pathFiltration : Filtration Time (inferInstance : MeasurableSpace (Path E))) t ≤ G t)
    (margins : ℕ → C(E, ℝ))
    (N : ℕ) {ε : ℝ} (hε : 0 < ε) (T : Time)
    (M : ℕ → ℕ → Process (Path E) ℝ) (Y : Process (Path E) ℝ)
    (hM : ∀ n j : ℕ, j ≤ N → Martingale (M n j) G Q)
    (hMc : ∀ n j : ℕ, j ≤ N → ∀ p, Continuous (fun t => M n j t p))
    (hYa : StronglyAdapted G Y) (hYc : ∀ p, Continuous (fun t => Y t p))
    (hY₀ : ∀ᵐ p ∂Q, Y 0 p = 0) (ρ : Path E → Time)
    (hρ : IsStoppingTime G (fun p => (ρ p : WithTop Time)))
    (hEq : ∀ᵐ p ∂Q, huaPickrellContourIncrementAgreementThroughIndexed margins N ε T M Y ρ p)
    (D : ℝ) (hD : 0 ≤ D) (hBound : ∀ᵐ p ∂Q, ∀ t ≤ ρ p, ‖Y t p‖ ≤ D) :
    Martingale (stoppedProcess Y
      (fun p => (min (huaPickrellCatalogueExit margins N ε T p) (ρ p) : Time))) G Q := by
  let κ (p : Path E) : WithTop Time := ρ p
  let V := stoppedProcess Y κ
  let L (n j : ℕ) := stoppedProcess (M n j) κ
  have hL (n j : ℕ) (hj : j ≤ N) : Martingale (L n j) G Q :=
    martingale_stoppedProcess_of_ae_eq (hM n j hj).stronglyAdapted (hMc n j hj) (hM n j hj)
      (ae_of_all Q (hMc n j hj)) hρ (fun _ => ae_eq_rfl)
  have hLc (n j : ℕ) (hj : j ≤ N) := continuous_coeStoppedProcess (M n j) (hMc n j hj) ρ
  have hVa : StronglyAdapted G V := hYa.stoppedProcess hYc hρ
  have hVc : ∀ p, Continuous (fun t => V t p) := continuous_coeStoppedProcess Y hYc ρ
  have hV₀ : ∀ᵐ p ∂Q, V 0 p = 0 := by
    filter_upwards [hY₀] with p hp
    simpa only [V, κ, stoppedProcess_coe_apply, min_eq_left zero_le] using hp
  have hE : ∀ᵐ p ∂Q, huaPickrellContourIncrementAgreementIndexed margins N ε T L V p :=
    hEq.mono fun p hp => huaPickrellContourIncrementAgreementIndexed_of_through margins N ε T M Y ρ p hp
  have hVb : ∀ᵐ p ∂Q, ∀ t ≤ huaPickrellCatalogueExit margins N ε T p, ‖V t p‖ ≤ D := by
    filter_upwards [hBound] with p hp t _
    change ‖stoppedProcess Y (fun q => (ρ q : WithTop Time)) t p‖ ≤ D
    rw [stoppedProcess_coe_apply]
    exact hp _ (min_le_right _ _)
  have h := martingale_stoppedProcess_of_huaPickrellContourIncrementAgreementIndexed_of_le_filtration G hG margins N hε T L V
    hL hLc hVa hVc hV₀ hE D hD hVb
  rw [show V = stoppedProcess Y κ from rfl, stoppedProcess_stoppedProcess'] at h
  simpa only [κ, WithTop.coe_min] using h

theorem martingale_stoppedProcess_of_huaPickrellContourIncrementAgreementThroughIndexed
    {Q : Measure (Path E)} [IsProbabilityMeasure Q] (margins : ℕ → C(E, ℝ))
    (N : ℕ) {ε : ℝ} (hε : 0 < ε) (T : Time)
    (M : ℕ → ℕ → Process (Path E) ℝ) (Y : Process (Path E) ℝ)
    (hM : ∀ n j : ℕ, j ≤ N → Martingale (M n j) pathFiltration Q)
    (hMc : ∀ n j : ℕ, j ≤ N → ∀ p, Continuous (fun t => M n j t p))
    (hYa : StronglyAdapted pathFiltration Y) (hYc : ∀ p, Continuous (fun t => Y t p))
    (hY₀ : ∀ᵐ p ∂Q, Y 0 p = 0) (ρ : Path E → Time)
    (hρ : IsStoppingTime pathFiltration (fun p => (ρ p : WithTop Time)))
    (hEq : ∀ᵐ p ∂Q, huaPickrellContourIncrementAgreementThroughIndexed margins N ε T M Y ρ p)
    (D : ℝ) (hD : 0 ≤ D) (hBound : ∀ᵐ p ∂Q, ∀ t ≤ ρ p, ‖Y t p‖ ≤ D) :
    Martingale (stoppedProcess Y
      (fun p => (min (huaPickrellCatalogueExit margins N ε T p) (ρ p) : Time))) pathFiltration Q := by
  exact martingale_stoppedProcess_of_huaPickrellContourIncrementAgreementThroughIndexed_of_le_filtration
    pathFiltration (fun _ => le_rfl) margins N hε T M Y hM hMc hYa hYc hY₀ ρ hρ hEq D hD hBound

/-- The maximum of two clocks at which the same continuous process is
a true stopped martingale also gives a true stopped martingale. -/
private theorem martingale_stoppedProcess_max {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration Time mΩ} (Y : Process Ω ℝ)
    (hYc : ∀ p, Continuous (fun t => Y t p)) (σ τ : Ω → Time)
    (hτ : IsStoppingTime F (fun p => (τ p : WithTop Time)))
    (hM : Martingale (stoppedProcess Y (fun p => (σ p : WithTop Time))) F P)
    (hN : Martingale (stoppedProcess Y (fun p => (τ p : WithTop Time))) F P) :
    Martingale (stoppedProcess Y (fun p => (max (σ p) (τ p) : Time))) F P := by
  let U := stoppedProcess Y (fun p => (σ p : WithTop Time))
  let V := stoppedProcess Y (fun p => (τ p : WithTop Time))
  have hUc : ∀ p, Continuous (fun t => U t p) := continuous_coeStoppedProcess Y hYc σ
  have hMN := martingale_stoppedProcess_of_ae_eq hM.stronglyAdapted hUc hM
    (ae_of_all P hUc) hτ (fun _ => ae_eq_rfl)
  have h := (hM.add hN).sub hMN
  convert h using 1
  funext t p
  change Y (min t (max (σ p) (τ p))) p = U t p + V t p - U (min t (τ p)) p
  simp only [U, V, stoppedProcess_coe_apply]
  rcases le_total (σ p) (τ p) with hp | hp
  · have he : min (min t (τ p)) (σ p) = min t (σ p) := by
      rw [min_assoc, min_eq_right hp]
    rw [max_eq_right hp, he, add_sub_cancel_left]
  · have he : min (min t (τ p)) (σ p) = min t (τ p) := by
      rw [min_assoc, min_eq_left hp]
    rw [max_eq_left hp, he, add_sub_cancel_right]

/-- A sequence of successful stopped tests need only exhaust finite
times. Its running maxima give the increasing clocks in the definition. -/
theorem isLocalMartingale_of_continuous_stopped_exhaustion {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration Time mΩ} (Y : Process Ω ℝ)
    (hYc : ∀ p, Continuous (fun t => Y t p)) (τ : ℕ → Ω → Time)
    (hτ : ∀ n, IsStoppingTime F (fun p => (τ n p : WithTop Time)))
    (hEx : ∀ᵐ p ∂P, Tendsto (fun n => τ n p) atTop atTop)
    (hM : ∀ n, Martingale (stoppedProcess Y (fun p => (τ n p : WithTop Time))) F P) :
    isLocalMartingale P F Y := by
  let L : ℕ → Ω → Time := Nat.rec (τ 0) (fun n last p => max (last p) (τ (n+1) p))
  refine ⟨fun n p => WithTop.some (L n p), ?_, ?_, ?_⟩
  · intro n
    induction n with
    | zero => exact hτ 0
    | succ n ih =>
      change IsStoppingTime F (fun p => WithTop.some (max (L n p) (τ (n+1) p)))
      simpa only [WithTop.coe_max] using ih.max (hτ (n+1))
  · filter_upwards [hEx] with p hp
    refine ⟨monotone_nat_of_le_succ (fun n => WithTop.coe_le_coe.mpr (le_max_left _ _)), ?_⟩
    intro k
    filter_upwards [Filter.tendsto_atTop.mp hp (k : Time)] with n hn
    apply WithTop.coe_le_coe.mpr
    exact hn.trans (match n with | 0 => le_rfl | _+1 => le_max_right _ _)
  · intro n
    induction n with
    | zero => exact hM 0
    | succ n ih => exact martingale_stoppedProcess_max Y hYc (L n) (τ (n+1)) (hτ (n+1)) ih (hM (n+1))

/-- Chartwise identities and a compatible amplitude exhaustion give the
literal raw local martingale statement. The chart and amplitude clocks
may depend on the finite catalogue index. -/
theorem isLocalMartingale_of_huaPickrellContourIncrementAgreementThroughIndexed_of_le_filtration
    {Q : Measure (Path E)} [IsProbabilityMeasure Q]
    (G : Filtration Time (inferInstance : MeasurableSpace (Path E)))
    (hG : ∀ t, (pathFiltration : Filtration Time (inferInstance : MeasurableSpace (Path E))) t ≤ G t)
    (margins : ℕ → C(E, ℝ))
    (M : ℕ → ℕ → ℕ → Process (Path E) ℝ) (Y : Process (Path E) ℝ)
    (hM : ∀ N n j, j ≤ N → Martingale (M N n j) G Q)
    (hMc : ∀ N n j, j ≤ N → ∀ p, Continuous (fun t => M N n j t p))
    (hYa : StronglyAdapted G Y) (hYc : ∀ p, Continuous (fun t => Y t p))
    (hY₀ : ∀ᵐ p ∂Q, Y 0 p = 0) (ρ : ℕ → Path E → Time)
    (hρ : ∀ N, IsStoppingTime G (fun p => (ρ N p : WithTop Time)))
    (hρEx : ∀ᵐ p ∂Q, Tendsto (fun N => ρ N p) atTop atTop)
    (hCatEx : ∀ᵐ p ∂Q, Tendsto (fun N => huaPickrellCatalogueExit margins N
      (huaPickrellContourTolerance N) (N : Time) p) atTop atTop)
    (hEq : ∀ N, ∀ᵐ p ∂Q, huaPickrellContourIncrementAgreementThroughIndexed margins N
      (huaPickrellContourTolerance N) (N : Time) (M N) Y (ρ N) p)
    (D : ℕ → ℝ) (hD : ∀ N, 0 ≤ D N)
    (hBound : ∀ N, ∀ᵐ p ∂Q, ∀ t ≤ ρ N p, ‖Y t p‖ ≤ D N) :
    isLocalMartingale Q G Y := by
  let S (N : ℕ) (p : Path E) := huaPickrellCatalogueExit margins N
    (huaPickrellContourTolerance N) (N : Time) p
  let L (N : ℕ) (p : Path E) : Time := min (S N p) (ρ N p)
  apply isLocalMartingale_of_continuous_stopped_exhaustion Y hYc L
  · intro N
    have hC : IsStoppingTime G (fun p => (S N p : WithTop Time)) :=
      fun t => hG t _ (isStoppingTime_huaPickrellCatalogueExit margins N
        (huaPickrellContourTolerance N) (N : Time) t)
    have h := hC.min (hρ N)
    simpa only [L, S, WithTop.coe_min] using h
  · filter_upwards [hρEx, hCatEx] with p hp hC
    apply Filter.tendsto_atTop.mpr
    intro t
    filter_upwards [Filter.tendsto_atTop.mp hC t, Filter.tendsto_atTop.mp hp t] with N hs hr
    exact le_min hs hr
  · intro N
    exact martingale_stoppedProcess_of_huaPickrellContourIncrementAgreementThroughIndexed_of_le_filtration G hG margins N
      (huaPickrellContourTolerance_pos N) (N : Time) (M N) Y (hM N) (hMc N) hYa hYc hY₀
      (ρ N) (hρ N) (hEq N) (D N) (hD N) (hBound N)

theorem isLocalMartingale_of_huaPickrellContourIncrementAgreementThroughIndexed
    {Q : Measure (Path E)} [IsProbabilityMeasure Q] (margins : ℕ → C(E, ℝ))
    (M : ℕ → ℕ → ℕ → Process (Path E) ℝ) (Y : Process (Path E) ℝ)
    (hM : ∀ N n j, j ≤ N → Martingale (M N n j) pathFiltration Q)
    (hMc : ∀ N n j, j ≤ N → ∀ p, Continuous (fun t => M N n j t p))
    (hYa : StronglyAdapted pathFiltration Y) (hYc : ∀ p, Continuous (fun t => Y t p))
    (hY₀ : ∀ᵐ p ∂Q, Y 0 p = 0) (ρ : ℕ → Path E → Time)
    (hρ : ∀ N, IsStoppingTime pathFiltration (fun p => (ρ N p : WithTop Time)))
    (hρEx : ∀ᵐ p ∂Q, Tendsto (fun N => ρ N p) atTop atTop)
    (hCatEx : ∀ᵐ p ∂Q, Tendsto (fun N => huaPickrellCatalogueExit margins N
      (huaPickrellContourTolerance N) (N : Time) p) atTop atTop)
    (hEq : ∀ N, ∀ᵐ p ∂Q, huaPickrellContourIncrementAgreementThroughIndexed margins N
      (huaPickrellContourTolerance N) (N : Time) (M N) Y (ρ N) p)
    (D : ℕ → ℝ) (hD : ∀ N, 0 ≤ D N)
    (hBound : ∀ N, ∀ᵐ p ∂Q, ∀ t ≤ ρ N p, ‖Y t p‖ ≤ D N) :
    isLocalMartingale Q pathFiltration Y := by
  exact isLocalMartingale_of_huaPickrellContourIncrementAgreementThroughIndexed_of_le_filtration
    pathFiltration (fun _ => le_rfl) margins M Y hM hMc hYa hYc hY₀ ρ hρ hρEx hCatEx hEq D hD hBound

def huaPickrellContourIncrementAgreement (margins : ℕ → C(E, ℝ)) (N : ℕ)
    (ε : ℝ) (T : Time) (M : ℕ → Process (Path E) ℝ) (Y : Process (Path E) ℝ) (p : Path E) : Prop :=
  huaPickrellContourIncrementAgreementIndexed margins N ε T (fun _ => M) Y p

def huaPickrellContourIncrementAgreementThrough (margins : ℕ → C(E, ℝ)) (N : ℕ)
    (ε : ℝ) (T : Time) (M : ℕ → Process (Path E) ℝ) (Y : Process (Path E) ℝ)
    (ρ : Path E → Time) (p : Path E) : Prop :=
  huaPickrellContourIncrementAgreementThroughIndexed margins N ε T (fun _ => M) Y ρ p

theorem huaPickrellContourIncrementAgreement_of_through (margins : ℕ → C(E, ℝ)) (N : ℕ)
    (ε : ℝ) (T : Time) (M : ℕ → Process (Path E) ℝ) (Y : Process (Path E) ℝ)
    (ρ : Path E → Time) (p : Path E)
    (h : huaPickrellContourIncrementAgreementThrough margins N ε T M Y ρ p) :
    let κ (q : Path E) : WithTop Time := ρ q
    huaPickrellContourIncrementAgreement margins N ε T (fun j => stoppedProcess (M j) κ)
      (stoppedProcess Y κ) p := by
  exact huaPickrellContourIncrementAgreementIndexed_of_through margins N ε T (fun _ => M) Y ρ p h

theorem huaPickrellLocalContourSwitchSum_eq_stopped (margins : ℕ → C(E, ℝ))
    (N : ℕ) (ε : ℝ) (T : Time) (M : ℕ → Process (Path E) ℝ) (Y : Process (Path E) ℝ)
    (p : Path E) (hY₀ : Y 0 p = 0)
    (hEq : huaPickrellContourIncrementAgreement margins N ε T M Y p) (K : ℕ) (t : Time) :
    huaPickrellLocalContourSwitchSum margins N ε T K M t p =
      Y (min t (huaPickrellLocalContourSwitchTimes margins N ε T K p)) p := by
  exact huaPickrellLocalContourSwitchSumIndexed_eq_stopped margins N ε T (fun _ => M) Y p hY₀ hEq K t

theorem martingale_stoppedProcess_of_huaPickrellContourIncrementAgreement
    {Q : Measure (Path E)} [IsProbabilityMeasure Q] (margins : ℕ → C(E, ℝ))
    (N : ℕ) {ε : ℝ} (hε : 0 < ε) (T : Time)
    (M : ℕ → Process (Path E) ℝ) (Y : Process (Path E) ℝ)
    (hM : ∀ j ≤ N, Martingale (M j) pathFiltration Q)
    (hMc : ∀ j ≤ N, ∀ p, Continuous (fun t => M j t p))
    (hYa : StronglyAdapted pathFiltration Y) (hYc : ∀ p, Continuous (fun t => Y t p))
    (hY₀ : ∀ᵐ p ∂Q, Y 0 p = 0)
    (hEq : ∀ᵐ p ∂Q, huaPickrellContourIncrementAgreement margins N ε T M Y p)
    (D : ℝ) (hD : 0 ≤ D)
    (hBound : ∀ᵐ p ∂Q, ∀ t ≤ huaPickrellCatalogueExit margins N ε T p, ‖Y t p‖ ≤ D) :
    Martingale (stoppedProcess Y (fun p => (huaPickrellCatalogueExit margins N ε T p : WithTop Time)))
      pathFiltration Q := by
  exact martingale_stoppedProcess_of_huaPickrellContourIncrementAgreementIndexed margins N hε T
    (fun _ => M) Y (fun _ => hM) (fun _ => hMc) hYa hYc hY₀ hEq D hD hBound

theorem martingale_stoppedProcess_of_huaPickrellContourIncrementAgreementThrough
    {Q : Measure (Path E)} [IsProbabilityMeasure Q] (margins : ℕ → C(E, ℝ))
    (N : ℕ) {ε : ℝ} (hε : 0 < ε) (T : Time)
    (M : ℕ → Process (Path E) ℝ) (Y : Process (Path E) ℝ)
    (hM : ∀ j ≤ N, Martingale (M j) pathFiltration Q)
    (hMc : ∀ j ≤ N, ∀ p, Continuous (fun t => M j t p))
    (hYa : StronglyAdapted pathFiltration Y) (hYc : ∀ p, Continuous (fun t => Y t p))
    (hY₀ : ∀ᵐ p ∂Q, Y 0 p = 0) (ρ : Path E → Time)
    (hρ : IsStoppingTime pathFiltration (fun p => (ρ p : WithTop Time)))
    (hEq : ∀ᵐ p ∂Q, huaPickrellContourIncrementAgreementThrough margins N ε T M Y ρ p)
    (D : ℝ) (hD : 0 ≤ D) (hBound : ∀ᵐ p ∂Q, ∀ t ≤ ρ p, ‖Y t p‖ ≤ D) :
    Martingale (stoppedProcess Y
      (fun p => (min (huaPickrellCatalogueExit margins N ε T p) (ρ p) : Time))) pathFiltration Q := by
  exact martingale_stoppedProcess_of_huaPickrellContourIncrementAgreementThroughIndexed margins N hε T
    (fun _ => M) Y (fun _ => hM) (fun _ => hMc) hYa hYc hY₀ ρ hρ hEq D hD hBound

theorem isLocalMartingale_of_huaPickrellContourIncrementAgreementThrough
    {Q : Measure (Path E)} [IsProbabilityMeasure Q] (margins : ℕ → C(E, ℝ))
    (M : ℕ → ℕ → Process (Path E) ℝ) (Y : Process (Path E) ℝ)
    (hM : ∀ N j, j ≤ N → Martingale (M N j) pathFiltration Q)
    (hMc : ∀ N j, j ≤ N → ∀ p, Continuous (fun t => M N j t p))
    (hYa : StronglyAdapted pathFiltration Y) (hYc : ∀ p, Continuous (fun t => Y t p))
    (hY₀ : ∀ᵐ p ∂Q, Y 0 p = 0) (ρ : ℕ → Path E → Time)
    (hρ : ∀ N, IsStoppingTime pathFiltration (fun p => (ρ N p : WithTop Time)))
    (hρEx : ∀ᵐ p ∂Q, Monotone (fun N => ρ N p) ∧ Tendsto (fun N => ρ N p) atTop atTop)
    (hCatEx : ∀ᵐ p ∂Q, Tendsto (fun N => huaPickrellCatalogueExit margins N
      (huaPickrellContourTolerance N) (N : Time) p) atTop atTop)
    (hEq : ∀ N, ∀ᵐ p ∂Q, huaPickrellContourIncrementAgreementThrough margins N
      (huaPickrellContourTolerance N) (N : Time) (M N) Y (ρ N) p)
    (D : ℕ → ℝ) (hD : ∀ N, 0 ≤ D N)
    (hBound : ∀ N, ∀ᵐ p ∂Q, ∀ t ≤ ρ N p, ‖Y t p‖ ≤ D N) :
    isLocalMartingale Q pathFiltration Y := by
  exact isLocalMartingale_of_huaPickrellContourIncrementAgreementThroughIndexed margins (fun N _ => M N) Y
    (fun N _ => hM N) (fun N _ => hMc N) hYa hYc hY₀ ρ hρ (hρEx.mono fun _ h => h.2) hCatEx hEq D hD hBound

end GLNSpde
