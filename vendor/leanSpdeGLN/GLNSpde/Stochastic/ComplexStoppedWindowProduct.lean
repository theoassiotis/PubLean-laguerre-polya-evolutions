import GLNSpde.Entire.ContourDerivativeMartingale
import GLNSpde.Entire.ContourParameterLimits
import GLNSpde.Entire.HuaPickrellMovingContourClocksProduct
import GLNSpde.Stochastic.AmplitudeExit
import ISDE.Characteristic.ResidualLocalizationAugmented

/-! Centered bilinear tests for selected windows of complex local martingales.
An auxiliary amplitude exit localizes the original processes. The limit uses
only a deterministic bound on the centered, selected tests themselves. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology
open MatrixBougerol.CharacteristicIncrementLaw (martingale_continuousLinearMap)

namespace GLNSpde
open Draft

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {F : Filtration Time mΩ}

private theorem stronglyAdapted_finiteClockValue {X : Process Ω ℂ}
    (hXa : StronglyAdapted F X) (hXc : ∀ p, Continuous (fun t => X t p))
    (σ : Ω → Time) (hσ : IsStoppingTime F (fun p => (σ p : WithTop Time))) :
    StronglyAdapted F (fun t p => X (min t (σ p)) p) := by
  have h := hXa.stoppedProcess hXc hσ
  have he : stoppedProcess X (fun p => (σ p : WithTop Time)) =
      fun t p => X (min t (σ p)) p := by
    funext t p
    exact ISDE.stoppedProcess_coeTime_apply X σ t p
  rwa [he] at h

/-- A bounded complex weight observed at the lower clock can multiply the
subsequent increment. Only the two real projections of the original
martingale are used. -/
private theorem martingale_complex_weightedClockDifference
    {X : Process Ω ℂ} (hX : Martingale X F P)
    (hXc : ∀ p, Continuous (fun t => X t p))
    (a b : Ω → Time)
    (ha : IsStoppingTime F (fun p => (a p : WithTop Time)))
    (hb : IsStoppingTime F (fun p => (b p : WithTop Time)))
    (hab : ∀ p, a p ≤ b p) (ξ : Ω → ℂ)
    (hξ : StronglyMeasurable[ha.measurableSpace] ξ)
    {C : ℝ} (hC : ∀ᵐ p ∂P, ‖ξ p‖ ≤ C) :
    Martingale (fun t p => ξ p * (X (min t (b p)) p - X (min t (a p)) p)) F P := by
  have hR := martingale_continuousLinearMap F X hX Complex.reCLM
  have hI := martingale_continuousLinearMap F X hX Complex.imCLM
  have hξR := Complex.continuous_re.comp_stronglyMeasurable hξ
  have hξI := Complex.continuous_im.comp_stronglyMeasurable hξ
  have hBR : ∀ᵐ p ∂P, ‖(ξ p).re‖ ≤ C :=
    hC.mono fun p hp => (Complex.abs_re_le_norm (ξ p)).trans hp
  have hBI : ∀ᵐ p ∂P, ‖(ξ p).im‖ ≤ C :=
    hC.mono fun p hp => (Complex.abs_im_le_norm (ξ p)).trans hp
  have hRC (p : Ω) := Complex.continuous_re.comp (hXc p)
  have hIC (p : Ω) := Complex.continuous_im.comp (hXc p)
  have hab' : (fun p => (a p : WithTop Time)) ≤ fun p => (b p : WithTop Time) :=
    fun p => WithTop.coe_le_coe.mpr (hab p)
  have hRR := martingale_mul_huaPickrellStoppedIncrement hR hRC ha hb hab' hξR hBR
  have hII := martingale_mul_huaPickrellStoppedIncrement hI hIC ha hb hab' hξI hBI
  have hRI := martingale_mul_huaPickrellStoppedIncrement hI hIC ha hb hab' hξR hBR
  have hIR := martingale_mul_huaPickrellStoppedIncrement hR hRC ha hb hab' hξI hBI
  apply martingale_complex_of_re_im
  · convert hRR.sub hII using 1
    funext t p
    simp only [ISDE.stoppedProcess_coeTime_apply, Complex.mul_re, Complex.sub_re,
      Complex.sub_im, Pi.sub_apply, Complex.reCLM_apply, Complex.imCLM_apply]
  · convert hRI.add hIR using 1
    funext t p
    simp only [ISDE.stoppedProcess_coeTime_apply, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Pi.add_apply, Complex.reCLM_apply, Complex.imCLM_apply]

private theorem martingale_complex_clockDifference
    {X : Process Ω ℂ} (hX : Martingale X F P)
    (hXc : ∀ p, Continuous (fun t => X t p))
    (a b : Ω → Time)
    (ha : IsStoppingTime F (fun p => (a p : WithTop Time)))
    (hb : IsStoppingTime F (fun p => (b p : WithTop Time)))
    (hab : ∀ p, a p ≤ b p) :
    Martingale (fun t p => X (min t (b p)) p - X (min t (a p)) p) F P := by
  simpa only [one_mul] using martingale_complex_weightedClockDifference hX hXc a b ha hb hab
    (fun _ => (1 : ℂ)) stronglyMeasurable_const (C := (1 : ℝ)) (ae_of_all _ fun _ => by simp)

private theorem stronglyMeasurable_complex_finiteClockValue
    {X : Process Ω ℂ} (hXa : StronglyAdapted F X) (hXc : ∀ p, Continuous (fun t => X t p))
    (a : Ω → Time)
    (ha : IsStoppingTime F (fun p => (a p : WithTop Time))) :
    StronglyMeasurable[ha.measurableSpace] (fun p => X (a p) p) := by
  have h := (measurable_stoppedValue (hXa.isStronglyProgressive_of_continuous hXc) ha).stronglyMeasurable
  have he : stoppedValue X (fun p => (a p : WithTop Time)) = fun p => X (a p) p := by
    funext p
    simp only [stoppedValue, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  rwa [he] at h

/-- The bilinear compensated product centered at the lower clock. The
compensator is differenced at precisely the same two clocks. -/
private theorem martingale_complex_centeredFiniteClockProduct
    {M N Q : Process Ω ℂ}
    (hM : Martingale M F P) (hN : Martingale N F P)
    (hW : Martingale (fun t p => M t p * N t p - Q t p) F P)
    (hMc : ∀ p, Continuous (fun t => M t p))
    (hNc : ∀ p, Continuous (fun t => N t p))
    (hQc : ∀ p, Continuous (fun t => Q t p))
    (a b : Ω → Time)
    (ha : IsStoppingTime F (fun p => (a p : WithTop Time)))
    (hb : IsStoppingTime F (fun p => (b p : WithTop Time)))
    (hab : ∀ p, a p ≤ b p) {B C : ℝ}
    (hB : ∀ᵐ p ∂P, ‖M (a p) p‖ ≤ B) (hC : ∀ᵐ p ∂P, ‖N (a p) p‖ ≤ C) :
    Martingale (fun t p =>
      (M (min t (b p)) p - M (min t (a p)) p) *
      (N (min t (b p)) p - N (min t (a p)) p) -
      (Q (min t (b p)) p - Q (min t (a p)) p)) F P := by
  have hWinc := martingale_complex_clockDifference hW
    (fun p => ((hMc p).mul (hNc p)).sub (hQc p)) a b ha hb hab
  have hMN := martingale_complex_weightedClockDifference hN hNc a b ha hb hab
    (fun p => M (a p) p) (stronglyMeasurable_complex_finiteClockValue hM.stronglyAdapted hMc a ha) hB
  have hNM := martingale_complex_weightedClockDifference hM hMc a b ha hb hab
    (fun p => N (a p) p) (stronglyMeasurable_complex_finiteClockValue hN.stronglyAdapted hNc a ha) hC
  convert (hWinc.sub hMN).sub hNM using 1
  funext t p
  by_cases h : t ≤ a p
  · simp only [Pi.sub_apply, min_eq_left h, min_eq_left (h.trans (hab p)), sub_self, mul_zero]
  · simp only [Pi.sub_apply, min_eq_right (le_of_not_ge h)]
    ring

private def clockDifference (X : Process Ω ℂ) (a b : Ω → Time) : Process Ω ℂ :=
  fun t p => X (min t (b p)) p - X (min t (a p)) p

private theorem stronglyAdapted_clockDifference {X : Process Ω ℂ}
    (hXa : StronglyAdapted F X) (hXc : ∀ p, Continuous (fun t => X t p))
    (a b : Ω → Time)
    (ha : IsStoppingTime F (fun p => (a p : WithTop Time)))
    (hb : IsStoppingTime F (fun p => (b p : WithTop Time))) :
    StronglyAdapted F (clockDifference X a b) :=
  (stronglyAdapted_finiteClockValue hXa hXc b hb).sub
    (stronglyAdapted_finiteClockValue hXa hXc a ha)

private theorem martingale_complex_clockDifference_pair_of_boundedLocal
    {M N Q : Process Ω ℂ}
    (hMa : StronglyAdapted F M) (hNa : StronglyAdapted F N) (hQa : StronglyAdapted F Q)
    (hMc : ∀ p, Continuous (fun t => M t p))
    (hNc : ∀ p, Continuous (fun t => N t p))
    (hQc : ∀ p, Continuous (fun t => Q t p))
    (h0 : ∀ p, M 0 p = 0 ∧ N 0 p = 0 ∧ Q 0 p = 0)
    (hM : isComplexLocalMartingale P F M) (hN : isComplexLocalMartingale P F N)
    (hW : isComplexLocalMartingale P F (fun t p => M t p * N t p - Q t p))
    (T : Time) (a b : Ω → Time)
    (ha : IsStoppingTime F (fun p => (a p : WithTop Time)))
    (hb : IsStoppingTime F (fun p => (b p : WithTop Time)))
    (hab : ∀ p, a p ≤ b p) (hbT : ∀ p, b p ≤ T)
    (A B C : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hBounds : ∀ᵐ p ∂P, ∀ t,
      ‖clockDifference M a b t p‖ ≤ A ∧ ‖clockDifference N a b t p‖ ≤ B ∧
      ‖clockDifference Q a b t p‖ ≤ C) :
    Martingale (clockDifference M a b) F P ∧
    Martingale (clockDifference N a b) F P ∧
    Martingale (fun t p => clockDifference M a b t p * clockDifference N a b t p -
      clockDifference Q a b t p) F P := by
  let W (t : Time) (p : Ω) := M t p * N t p - Q t p
  have hWa : StronglyAdapted F W := (hMa.mul hNa).sub hQa
  have hWc (p : Ω) : Continuous (fun t => W t p) := ((hMc p).mul (hNc p)).sub (hQc p)
  let Y (p : Ω) : Path ℝ :=
    ⟨fun t => max (max ‖M t p‖ ‖N t p‖) ‖W t p‖,
      ((hMc p).norm.max (hNc p).norm).max (hWc p).norm⟩
  have hYa (t : Time) : Measurable[F t] (fun p => Y p t) := by
    let : MeasurableSpace Ω := F t
    exact ((hMa t).measurable.norm.max (hNa t).measurable.norm).max (hWa t).measurable.norm
  let S (n : ℕ) (p : Ω) := amplitudeExit (Y p) n
  have hS (n : ℕ) : IsStoppingTime F (fun p => (S n p : WithTop Time)) :=
    isStoppingTime_amplitudeExit Y hYa n
  have hThrough (n : ℕ) (p : Ω) (t : Time) (ht : t ≤ S n p) :
      ‖M t p‖ ≤ (n : ℝ) ∧ ‖N t p‖ ≤ (n : ℝ) ∧ ‖W t p‖ ≤ (n : ℝ) := by
    have hAll : Y p t ≤ (n : ℝ) := by
      by_cases hz : S n p = 0
      · have ht0 : t = 0 := le_antisymm (ht.trans_eq hz) bot_le
        simp [Y, W, ht0, (h0 p).1, (h0 p).2.1, (h0 p).2.2]
      · exact (le_abs_self _).trans
          (amplitudeExit_through (Y p) n (pos_iff_ne_zero.mpr hz) ht)
    change max (max ‖M t p‖ ‖N t p‖) ‖W t p‖ ≤ (n : ℝ) at hAll
    have hAll' := max_le_iff.mp hAll
    have hPair := max_le_iff.mp hAll'.1
    exact ⟨hPair.1, hPair.2, hAll'.2⟩
  let stop (X : Process Ω ℂ) (n : ℕ) : Process Ω ℂ :=
    fun t p => X (min t (S n p)) p
  have close {X : Process Ω ℂ}
      (hXa : StronglyAdapted F X) (hXc : ∀ p, Continuous (fun t => X t p))
      (hX : isComplexLocalMartingale P F X)
      (hXb : ∀ n p t, t ≤ S n p → ‖X t p‖ ≤ (n : ℝ)) (n : ℕ) :
      Martingale (stop X n) F P := by
    have h := martingale_stoppedComplexLocal_of_ae_uniformBound hXa hXc hX (hS n)
      (n : ℝ) (ae_of_all _ fun p t ht => hXb n p t (WithTop.coe_le_coe.mp ht))
    have he : stoppedProcess X (fun p => (S n p : WithTop Time)) = stop X n := by
      funext t p
      exact ISDE.stoppedProcess_coeTime_apply X (S n) t p
    rwa [he] at h
  have hMS (n : ℕ) : Martingale (stop M n) F P :=
    close hMa hMc hM (fun n p t ht => (hThrough n p t ht).1) n
  have hNS (n : ℕ) : Martingale (stop N n) F P :=
    close hNa hNc hN (fun n p t ht => (hThrough n p t ht).2.1) n
  have hWS (n : ℕ) : Martingale
      (fun t p => stop M n t p * stop N n t p - stop Q n t p) F P :=
    close hWa hWc hW (fun n p t ht => (hThrough n p t ht).2.2) n
  have hCont (X : Process Ω ℂ) (hX : ∀ p, Continuous (fun t => X t p))
      (n : ℕ) (p : Ω) : Continuous (fun t => stop X n t p) :=
    (hX p).comp (continuous_id.min (continuous_const (y := S n p)))
  let U (n : ℕ) := clockDifference (stop M n) a b
  let V (n : ℕ) := clockDifference (stop N n) a b
  let K (n : ℕ) := clockDifference (stop Q n) a b
  have hU (n : ℕ) : Martingale (U n) F P :=
    martingale_complex_clockDifference (hMS n) (hCont M hMc n) a b ha hb hab
  have hV (n : ℕ) : Martingale (V n) F P :=
    martingale_complex_clockDifference (hNS n) (hCont N hNc n) a b ha hb hab
  have hUVK (n : ℕ) : Martingale (fun t p => U n t p * V n t p - K n t p) F P := by
    exact martingale_complex_centeredFiniteClockProduct (hMS n) (hNS n) (hWS n)
      (hCont M hMc n) (hCont N hNc n) (hCont Q hQc n) a b ha hb hab
      (ae_of_all _ fun p => (hThrough n p _ (min_le_right _ _)).1)
      (ae_of_all _ fun p => (hThrough n p _ (min_le_right _ _)).2.1)
  have hShift (X : Process Ω ℂ) (n : ℕ) (t : Time) (p : Ω) :
      clockDifference (stop X n) a b t p = clockDifference X a b (min t (S n p)) p := by
    simp only [clockDifference, stop]
    rw [min_right_comm t (b p) (S n p), min_right_comm t (a p) (S n p)]
  have hEventually (X : Process Ω ℂ) (t : Time) (p : Ω) :
      ∀ᶠ n in atTop, clockDifference (stop X n) a b t p = clockDifference X a b t p := by
    filter_upwards [amplitudeExit_eventually_ge (Y p) T] with n hn
    have hbS : b p ≤ S n p := (hbT p).trans hn
    have haS : a p ≤ S n p := (hab p).trans hbS
    simp only [clockDifference, stop, min_eq_left ((min_le_right t (b p)).trans hbS),
      min_eq_left ((min_le_right t (a p)).trans haS)]
  have hConv (X : Process Ω ℂ) (t : Time) :
      ∀ᵐ p ∂P, Tendsto (fun n => clockDifference (stop X n) a b t p) atTop
        (𝓝 (clockDifference X a b t p)) := by
    exact ae_of_all _ fun p =>
      tendsto_const_nhds.congr' ((hEventually X t p).mono fun _ hn => hn.symm)
  have hProdConv (t : Time) :
      ∀ᵐ p ∂P, Tendsto (fun n => U n t p * V n t p - K n t p) atTop
        (𝓝 (clockDifference M a b t p * clockDifference N a b t p -
          clockDifference Q a b t p)) := by
    filter_upwards [hConv M t, hConv N t, hConv Q t] with p hm hn hq
    exact (hm.mul hn).sub hq
  have hUa := stronglyAdapted_clockDifference hMa hMc a b ha hb
  have hVa := stronglyAdapted_clockDifference hNa hNc a b ha hb
  have hKa := stronglyAdapted_clockDifference hQa hQc a b ha hb
  refine ⟨martingale_complex_of_ae_tendsto_of_uniform_bound U _ hU hUa (hConv M)
    (fun _ => A) (fun _ => hA) ?_,
    martingale_complex_of_ae_tendsto_of_uniform_bound V _ hV hVa (hConv N)
      (fun _ => B) (fun _ => hB) ?_,
    martingale_complex_of_ae_tendsto_of_uniform_bound _ _ hUVK ((hUa.mul hVa).sub hKa)
      hProdConv (fun _ => A * B + C) (fun _ => add_nonneg (mul_nonneg hA hB) hC) ?_⟩
  · intro n t
    filter_upwards [hBounds] with p hp
    change ‖clockDifference (stop M n) a b t p‖ ≤ A
    rw [hShift]
    exact (hp (min t (S n p))).1
  · intro n t
    filter_upwards [hBounds] with p hp
    change ‖clockDifference (stop N n) a b t p‖ ≤ B
    rw [hShift]
    exact (hp (min t (S n p))).2.1
  · intro n t
    filter_upwards [hBounds] with p hp
    have hh := hp (min t (S n p))
    have hStep (X : Process Ω ℂ) (D : ℝ) (hD : ‖clockDifference X a b (min t (S n p)) p‖ ≤ D) :
        ‖clockDifference (stop X n) a b t p‖ ≤ D := by
      rw [hShift]
      exact hD
    have hu : ‖U n t p‖ ≤ A := hStep M A hh.1
    have hv : ‖V n t p‖ ≤ B := hStep N B hh.2.1
    have hk : ‖K n t p‖ ≤ C := hStep Q C hh.2.2
    exact (norm_sub_le _ _).trans (by
      rw [norm_mul]
      exact add_le_add (mul_le_mul hu hv (norm_nonneg _) hA) hk)

private def selectedComplexClockDifference
    (E : Set Ω) (X : Process Ω ℂ) (a b : Ω → Time) : Process Ω ℂ :=
  fun t => E.indicator (clockDifference X a b t)

/-- Bounded centered windows of two continuous complex local martingales
are true martingales, including their centered bilinear product.
The event selecting the window is measurable at the lower clock. -/
theorem martingale_complexSelectedWindow_pair_of_boundedLocal
    {M N Q : Process Ω ℂ}
    (hMa : StronglyAdapted F M) (hNa : StronglyAdapted F N) (hQa : StronglyAdapted F Q)
    (hMc : ∀ p, Continuous (fun t => M t p))
    (hNc : ∀ p, Continuous (fun t => N t p))
    (hQc : ∀ p, Continuous (fun t => Q t p))
    (h0 : ∀ p, M 0 p = 0 ∧ N 0 p = 0 ∧ Q 0 p = 0)
    (hM : isComplexLocalMartingale P F M) (hN : isComplexLocalMartingale P F N)
    (hW : isComplexLocalMartingale P F (fun t p => M t p * N t p - Q t p))
    (T : Time) (a b : Ω → Time)
    (ha : IsStoppingTime F (fun p => (a p : WithTop Time)))
    (hb : IsStoppingTime F (fun p => (b p : WithTop Time)))
    (hab : ∀ p, a p ≤ b p) (hbT : ∀ p, b p ≤ T)
    (E : Set Ω) (hE : MeasurableSet[ha.measurableSpace] E)
    (A B C : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    let U (t : Time) := E.indicator (fun p => M (min t (b p)) p - M (min t (a p)) p)
    let V (t : Time) := E.indicator (fun p => N (min t (b p)) p - N (min t (a p)) p)
    let K (t : Time) := E.indicator (fun p => Q (min t (b p)) p - Q (min t (a p)) p)
    (∀ᵐ p ∂P, ∀ t, ‖U t p‖ ≤ A ∧ ‖V t p‖ ≤ B ∧ ‖K t p‖ ≤ C) →
      Martingale U F P ∧ Martingale V F P ∧
      Martingale (fun t p => U t p * V t p - K t p) F P := by
  classical
  intro U V K hBounds
  let d := E.piecewise b a
  have hd : IsStoppingTime F (fun p => (d p : WithTop Time)) := by
    have h := isStoppingTime_piecewise_of_measurable_at_start ha hb
      (fun p => WithTop.coe_le_coe.mpr (hab p)) hE
    have he : E.piecewise (fun p => (b p : WithTop Time)) (fun p => (a p : WithTop Time)) =
        fun p => (d p : WithTop Time) := by
      funext p
      by_cases hp : p ∈ E
      · rw [Set.piecewise_eq_of_mem _ _ _ hp, show d p = b p from Set.piecewise_eq_of_mem _ _ _ hp]
      · rw [Set.piecewise_eq_of_notMem _ _ _ hp, show d p = a p from Set.piecewise_eq_of_notMem _ _ _ hp]
    rwa [he] at h
  have had (p : Ω) : a p ≤ d p := by
    by_cases hp : p ∈ E <;> simp [d, hp, hab p]
  have hdT (p : Ω) : d p ≤ T := by
    by_cases hp : p ∈ E <;> simp [d, hp, hbT p, (hab p).trans (hbT p)]
  have he (X : Process Ω ℂ) :
      clockDifference X a d = selectedComplexClockDifference E X a b := by
    funext t p
    by_cases hp : p ∈ E <;> simp [clockDifference, selectedComplexClockDifference, d, hp]
  change (∀ᵐ p ∂P, ∀ t, ‖selectedComplexClockDifference E M a b t p‖ ≤ A ∧
    ‖selectedComplexClockDifference E N a b t p‖ ≤ B ∧
    ‖selectedComplexClockDifference E Q a b t p‖ ≤ C) at hBounds
  rw [← he M, ← he N, ← he Q] at hBounds
  have h := martingale_complex_clockDifference_pair_of_boundedLocal hMa hNa hQa hMc hNc hQc
    h0 hM hN hW T a d ha hd had hdT A B C hA hB hC hBounds
  rw [he M, he N, he Q] at h
  exact h

omit [IsProbabilityMeasure P] in
private theorem complexZero_local (F : Filtration Time mΩ) :
    isComplexLocalMartingale P F (fun _ _ => (0 : ℂ)) := by
  have hz : isLocalMartingale P F (fun _ _ => (0 : ℝ)) := by
    refine ⟨fun _ _ => ⊤, fun _ t => ?_, ae_of_all _ fun _ => ⟨monotone_const, ?_⟩, fun _ => ?_⟩
    · simp
    · intro k
      exact Filter.Eventually.of_forall fun _ => le_top
    · exact martingale_zero ℝ F P
  exact ⟨by simpa only [Complex.zero_re] using hz, by simpa only [Complex.zero_im] using hz⟩

/-- A bounded masked increment of a continuous complex local martingale
is a true martingale on a bounded selected window. -/
theorem martingale_complexSelectedWindow_of_boundedLocal
    {M : Process Ω ℂ}
    (hMa : StronglyAdapted F M) (hMc : ∀ p, Continuous (fun t => M t p))
    (h0 : ∀ p, M 0 p = 0) (hM : isComplexLocalMartingale P F M)
    (T : Time) (a b : Ω → Time)
    (ha : IsStoppingTime F (fun p => (a p : WithTop Time)))
    (hb : IsStoppingTime F (fun p => (b p : WithTop Time)))
    (hab : ∀ p, a p ≤ b p) (hbT : ∀ p, b p ≤ T)
    (E : Set Ω) (hE : MeasurableSet[ha.measurableSpace] E)
    (A : ℝ) (hA : 0 ≤ A) :
    let U (t : Time) := E.indicator (fun p => M (min t (b p)) p - M (min t (a p)) p)
    (∀ᵐ p ∂P, ∀ t, ‖U t p‖ ≤ A) → Martingale U F P := by
  intro U hBounds
  have hZero : isComplexLocalMartingale P F (fun _ _ => (0 : ℂ)) := complexZero_local F
  have hProd : isComplexLocalMartingale P F (fun t p => M t p * (0 : ℂ) - 0) := by
    simpa only [mul_zero, sub_zero] using hZero
  have h := martingale_complexSelectedWindow_pair_of_boundedLocal
    (M := M) (N := fun _ _ => 0) (Q := fun _ _ => 0)
    hMa (fun _ => stronglyMeasurable_const) (fun _ => stronglyMeasurable_const)
    hMc (fun _ => continuous_const) (fun _ => continuous_const)
    (fun p => ⟨h0 p, rfl, rfl⟩) hM hZero hProd T a b ha hb hab hbT E hE
    A 0 0 hA le_rfl le_rfl (hBounds.mono fun p hp t => by
      have hZeroIndicator : E.indicator (fun _ => (0 : ℂ)) p = 0 := by
        by_cases he : p ∈ E <;> simp [he]
      simp only [sub_self, hZeroIndicator, norm_zero, le_refl, and_true]
      exact hp t)
  exact h.1

end GLNSpde
