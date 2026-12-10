import GLNSpde.Entire.ContourWindowClocks
import GLNSpde.Entire.HuaPickrellWindowAmplitude
import GLNSpde.Entire.HuaPickrellMovingContourClocksProduct
import GLNSpde.Entire.HuaPickrellMovingContourClocksTelescope

/-! Join individual and pairwise compensated tests supplied on selected
contour windows. Both entire-function laws use this gluing argument. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped NNReal Topology

namespace GLNSpde
open Draft

private theorem exists_contourWindow_gluingTests
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (F : Filtration Time (inferInstance : MeasurableSpace Ω))
    (Y₁ Y₂ B U V W : Ω → Path ℝ)
    (hY₁ : StronglyAdapted F (fun t p => Y₁ p t))
    (hY₂ : StronglyAdapted F (fun t p => Y₂ p t))
    (hU : Martingale (fun t p => U p t) F P)
    (hV : Martingale (fun t p => V p t) F P)
    (hW : Martingale (fun t p => W p t) F P)
    (a : Ω → Time) (b : Time → Ω → Time) (E : Set Ω)
    (ha : IsStoppingTime F (fun p => (a p : WithTop Time)))
    (hBefore : ∀ p {t}, t ≤ a p → b t p = a p)
    (D : ℝ) (hD : 0 ≤ D)
    (hExact : ∀ᵐ p ∂P, ∀ t,
      U p t = E.indicator (fun q => Y₁ q (b t q) - Y₁ q (a q)) p ∧
      V p t = E.indicator (fun q => Y₂ q (b t q) - Y₂ q (a q)) p ∧
      W p t = U p t * V p t - E.indicator (fun q => B q (b t q) - B q (a q)) p) :
    ∃ (U' : Ω → Path ℝ) (W' : Time → Ω → ℝ),
      Martingale (fun t p => U' p t) F P ∧ Martingale W' F P ∧
      (∀ p, Continuous (fun t => W' t p)) ∧
      ∀ᵐ p ∂P, (∀ t ≤ a p, U' p t = 0 ∧ W' t p = 0) ∧
        ∀ t, p ∈ E → ‖Y₁ p (a p)‖ ≤ D → ‖Y₂ p (a p)‖ ≤ D →
          U' p t = Y₁ p (b t p) - Y₁ p (a p) ∧
          W' t p = (Y₁ p (b t p) * Y₂ p (b t p) - B p (b t p)) -
            (Y₁ p (a p) * Y₂ p (a p) - B p (a p)) := by
  let Q (t : Time) (p : Ω) := E.indicator (fun q => B q (b t q) - B q (a q)) p
  have hZero : ∀ᵐ p ∂P, ∀ t ≤ a p, U p t = 0 ∧ V p t = 0 := by
    filter_upwards [hExact] with p hp t ht
    have hb : b t p = a p := hBefore p ht
    by_cases he : p ∈ E
    · simpa only [indicator_of_mem he, hb, sub_self] using
        (show _ ∧ _ from ⟨(hp t).1, (hp t).2.1⟩)
    · simpa only [indicator_of_notMem he] using
        (show _ ∧ _ from ⟨(hp t).1, (hp t).2.1⟩)
  have hξ := stronglyMeasurable_hpWindowAmplitudeClip_stopped F Y₁ hY₁ a ha D
  have hζ := stronglyMeasurable_hpWindowAmplitudeClip_stopped F Y₂ hY₂ a ha D
  obtain ⟨W', hW', hWc, hWExact⟩ :=
    exists_martingale_huaPickrellCompensatedWindowIncrement hU hV hW
      (fun p => (U p).continuous) (fun p => (V p).continuous) (fun p => (W p).continuous)
      ha hξ hζ (ae_of_all _ fun p => norm_hpWindowAmplitudeClip_le hD (Y₁ p (a p)))
      (ae_of_all _ fun p => norm_hpWindowAmplitudeClip_le hD (Y₂ p (a p)))
      hZero (hExact.mono fun p hp t => (hp t).2.2)
  refine ⟨U, W', hU, hW', hWc, ?_⟩
  filter_upwards [hExact, hZero, hWExact] with p hE hZ hP
  constructor
  · intro t ht
    have hb : b t p = a p := hBefore p ht
    refine ⟨(hZ t ht).1, ?_⟩
    rw [hP t, (hZ t ht).1, (hZ t ht).2]
    by_cases he : p ∈ E <;> simp [he, hb]
  · intro t he h₁ h₂
    have hV₁ := (hE t).1
    have hV₂ := (hE t).2.1
    rw [indicator_of_mem he] at hV₁ hV₂
    refine ⟨hV₁, ?_⟩
    rw [hP t, hV₁, hV₂, hpWindowAmplitudeClip_eq h₁, hpWindowAmplitudeClip_eq h₂]
    simp only [indicator_of_mem he]
    ring

/-- Globalize the zero and paired compensated-product tests through
the finite catalogues and the two exhausting clocks. -/
theorem isLocalMartingale_pair_of_contourWindows
    {S : Type} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    [PseudoMetrizableSpace S] [SecondCountableTopology S]
    {P : Measure (Path S)} [IsProbabilityMeasure P]
    (F : Filtration Time (inferInstance : MeasurableSpace (Path S)))
    (hF : ∀ t, (pathFiltration (S := S)) t ≤ F t)
    (margins : ℕ → C(S, ℝ)) (τ : ℕ → Path S → Time) (A : ℕ → Set (Path S))
    (hτ : ∀ n, IsStoppingTime F (fun p => (τ n p : WithTop Time)))
    (hτEx : ∀ᵐ p ∂P, Tendsto (fun n => τ n p) atTop atTop)
    (hStart : ∀ n p, 0 < τ n p → p ∈ A n)
    (hCatEx : ∀ᵐ p ∂P, Tendsto (fun n => huaPickrellCatalogueExit margins n
      (huaPickrellContourTolerance n) (n : Time) p) atTop atTop)
    (Y₁ Y₂ B : Path S → Path ℝ)
    (hY₁ : StronglyAdapted F (fun t p => Y₁ p t))
    (hY₂ : StronglyAdapted F (fun t p => Y₂ p t))
    (hB : StronglyAdapted F (fun t p => B p t))
    (hInit : ∀ᵐ p ∂P, Y₁ p 0 = 0 ∧ Y₂ p 0 = 0 ∧ B p 0 = 0)
    (hWindows : ∀ (K n k : ℕ), k ≤ K →
      let E := hpCatalogueWindowEvent margins K n k (K : Time) (τ K) (A K)
      let a := hpCatalogueWindowStart margins K n (K : Time) (τ K)
      let b := hpCatalogueWindowStop margins K n (K : Time) (τ K)
      ∃ U V W : Path S → Path ℝ,
        Martingale (fun t p => U p t) F P ∧
        Martingale (fun t p => V p t) F P ∧
        Martingale (fun t p => W p t) F P ∧
        ∀ᵐ p ∂P, ∀ t,
          U p t = E.indicator (fun q => Y₁ q (b t q) - Y₁ q (a q)) p ∧
          V p t = E.indicator (fun q => Y₂ q (b t q) - Y₂ q (a q)) p ∧
          W p t = U p t * V p t - E.indicator (fun q => B q (b t q) - B q (a q)) p) :
    isLocalMartingale P F (fun t p => Y₁ p t) ∧
      isLocalMartingale P F (fun t p => Y₁ p t * Y₂ p t - B p t) := by
  let ρ := hpWindowAmplitudeStopThrough Y₁ Y₂ B τ
  have hρ (n : ℕ) : IsStoppingTime F (fun p => (ρ n p : WithTop Time)) :=
    isStoppingTime_hpWindowAmplitudeStopThrough F Y₁ Y₂ B hY₁ hY₂ hB τ n (hτ n)
  have hρEx := ae_tendsto_hpWindowAmplitudeStopThrough Y₁ Y₂ B τ hτEx
  have hBound := ae_hpWindowAmplitudeStopThrough_bounds Y₁ Y₂ B τ hInit
  have hStage (K n k : ℕ) :
      let E := hpCatalogueWindowEvent margins K n (min k K) (K : Time) (τ K) (A K)
      let a := hpCatalogueWindowStart margins K n (K : Time) (τ K)
      let b := hpCatalogueWindowStop margins K n (K : Time) (τ K)
      ∃ (U' : Path S → Path ℝ) (W' : Time → Path S → ℝ),
        Martingale (fun t p => U' p t) F P ∧ Martingale W' F P ∧
        (∀ p, Continuous (fun t => W' t p)) ∧
        ∀ᵐ p ∂P, (∀ t ≤ a p, U' p t = 0 ∧ W' t p = 0) ∧
          ∀ t, p ∈ E → ‖Y₁ p (a p)‖ ≤ (K : ℝ) + 1 → ‖Y₂ p (a p)‖ ≤ (K : ℝ) + 1 →
            U' p t = Y₁ p (b t p) - Y₁ p (a p) ∧
            W' t p = (Y₁ p (b t p) * Y₂ p (b t p) - B p (b t p)) -
              (Y₁ p (a p) * Y₂ p (a p) - B p (a p)) := by
    intro E a b
    obtain ⟨U, V, W, hU, hV, hW, hExact⟩ := hWindows K n (min k K) (min_le_right _ _)
    have hσ : IsStoppingTime F
        (fun p => (huaPickrellLocalContourSwitchTimes margins K (huaPickrellContourTolerance K)
          (K : Time) n p : WithTop Time)) :=
      fun t => hF t _ (isStoppingTime_huaPickrellLocalContourSwitchTimes margins K
        (huaPickrellContourTolerance K) (K : Time) n t)
    have ha : IsStoppingTime F (fun p => (a p : WithTop Time)) := by
      simpa only [a, hpCatalogueWindowStart, WithTop.coe_min] using hσ.min (hτ K)
    exact exists_contourWindow_gluingTests F Y₁ Y₂ B U V W hY₁ hY₂ hU hV hW a b E
      ha (fun p _ ht => hpCatalogueWindowStop_eq_start_of_le margins K n (K : Time) (τ K) p ht)
      ((K : ℝ) + 1) (by positivity) hExact
  choose U W hU hW hWc hExact using hStage
  let U' (K n k : ℕ) (t : Time) (p : (Path S)) := U K n k p t
  let Y (t : Time) (p : (Path S)) := Y₁ p t * Y₂ p t - B p t
  have hY : StronglyAdapted F Y := (hY₁.mul hY₂).sub hB
  have hYc (p : (Path S)) : Continuous (fun t => Y t p) :=
    (((Y₁ p).continuous).mul (Y₂ p).continuous).sub (B p).continuous
  have hY₀ : ∀ᵐ p ∂P, Y 0 p = 0 := by
    filter_upwards [hInit] with p hp
    simp [Y, hp.1, hp.2.1, hp.2.2]
  have hJoin (K : ℕ) : ∀ᵐ p ∂P,
      huaPickrellContourIncrementAgreementThroughIndexed margins K (huaPickrellContourTolerance K)
        (K : Time) (U' K) (fun t p => Y₁ p t) (ρ K) p ∧
      huaPickrellContourIncrementAgreementThroughIndexed margins K (huaPickrellContourTolerance K)
        (K : Time) (W K) Y (ρ K) p := by
    filter_upwards [hBound, ae_all_iff.mpr (fun n => ae_all_iff.mpr (hExact K n))] with p hBd hChart
    let ε := huaPickrellContourTolerance K
    let σ (n : ℕ) := huaPickrellLocalContourSwitchTimes margins K ε (K : Time) n p
    let k (n : ℕ) := huaPickrellContourSwitchIndex margins K ε (K : Time) n p
    have hJoinPair (n : ℕ) (u : Time) (hAct : σ n < σ (n+1))
        (hu : u ∈ Icc (σ n) (σ (n+1))) (hρu : u ≤ ρ K p) :
        Y₁ p u - Y₁ p (σ n) = U' K n (k n) u p - U' K n (k n) (σ n) p ∧
        Y u p - Y (σ n) p = W K n (k n) u p - W K n (k n) (σ n) p := by
      rcases eq_or_lt_of_le hu.1 with hs | hs
      · simp only [hs, sub_self, and_self]
      have hτu : u ≤ τ K p := hρu.trans (min_le_left _ _)
      have hp₀ : p ∈ A K := hStart K p ((zero_le.trans_lt hs).trans_le hτu)
      obtain ⟨hpE, ha, hb⟩ :=
        hpCatalogueWindow_agrees_of_active margins K n (K : Time) (τ K)
          (A K) hp₀ hAct hu hτu
      have hk : k n ≤ K := huaPickrellChooseMargin_le margins (2 * ε) K _
      have hC' := hChart n (k n)
      rw [min_eq_left hk] at hC'
      have hAt : σ n ≤ hpCatalogueWindowStart margins K n (K : Time) (τ K) p := ha.ge
      obtain ⟨hUs, hWs⟩ := hC'.1 (σ n) hAt
      obtain ⟨hUu, hWu⟩ := hC'.2 u hpE
        (by rw [ha]; exact (hBd K (σ n) (hu.1.trans hρu)).1)
        (by rw [ha]; exact (hBd K (σ n) (hu.1.trans hρu)).2.1)
      rw [ha, hb] at hUu hWu
      simp only [U', hUu, hWu, hUs, hWs, Y, sub_zero, σ, ε, and_self]
    exact ⟨fun n u hAct hu huρ => (hJoinPair n u hAct hu huρ).1,
      fun n u hAct hu huρ => (hJoinPair n u hAct hu huρ).2⟩
  constructor
  · exact isLocalMartingale_of_huaPickrellContourIncrementAgreementThroughIndexed_of_le_filtration
      F hF margins U' (fun t p => Y₁ p t)
      (fun K n k _ => hU K n k) (fun K n k _ p => (U K n k p).continuous)
      hY₁ (fun p => (Y₁ p).continuous) (hInit.mono fun _ hp => hp.1) ρ hρ hρEx hCatEx
      (fun K => (hJoin K).mono fun _ hp => hp.1) (fun K => (K : ℝ) + 1)
      (fun _ => by positivity) (fun K => hBound.mono fun _ hp t ht => (hp K t ht).1)
  · exact isLocalMartingale_of_huaPickrellContourIncrementAgreementThroughIndexed_of_le_filtration
      F hF margins W Y (fun K n k _ => hW K n k) (fun K n k _ => hWc K n k)
      hY hYc hY₀ ρ hρ hρEx hCatEx (fun K => (hJoin K).mono fun _ hp => hp.2)
      (fun K => ((K : ℝ) + 1)^2 + ((K : ℝ) + 1)) (fun _ => by positivity)
      (fun K => hBound.mono fun _ hp t ht => (hp K t ht).2.2.2)


end GLNSpde
