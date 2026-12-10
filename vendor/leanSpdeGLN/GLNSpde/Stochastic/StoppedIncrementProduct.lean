import GLNSpde.Stochastic.StoppedMartingale
import ISDE.Probability.ContinuousMartingaleStep
import ISDE.Finite.ContinuousClosedExitMartingale

/-! Raw stopping-time conditioning and products of increments over a
shared stopping interval. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace GLNSpde

open Draft LaguerreGeneral.Internal

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : Filtration Time mΩ}

/-- At a bounded stopping time the value of a continuous true martingale
is the conditional expectation of its value at the cap. This uses the
original stopped-past sigma algebra for a general raw stopping time. -/
theorem stoppedValue_ae_eq_condExp_of_le_const_continuous {M : Process Ω ℝ}
    (hM : Martingale M F P) (hMc : ∀ p, Continuous (fun t => M t p))
    {σ : Ω → WithTop Time} (hσ : IsStoppingTime F σ) (T : Time)
    (hCap : ∀ p, σ p ≤ (T : WithTop Time)) :
    stoppedValue M σ =ᵐ[P] P[M T | hσ.measurableSpace] := by
  classical
  have hP := hM.stronglyAdapted.isStronglyProgressive_of_continuous hMc
  have ham := (measurable_stoppedValue hP hσ).stronglyMeasurable
  obtain ⟨hi, hMean⟩ := continuous_martingale_bounded_stopped_mean F M hM
    (ae_of_all _ hMc) σ hσ T hCap
  apply ae_eq_condExp_of_forall_setIntegral_eq hσ.measurableSpace_le (hM.integrable T)
    (fun _ _ _ => hi.integrableOn) _ ham.aestronglyMeasurable
  intro A hA _
  let τ (p : Ω) := A.piecewise (fun _ => (T : WithTop Time)) σ p
  have hτ : IsStoppingTime F τ := by
    intro u
    by_cases hu : T ≤ u
    · have he : {p | τ p ≤ (u : WithTop Time)} = univ := by
        ext p
        change τ p ≤ (u : WithTop Time) ↔ True
        refine ⟨fun _ => trivial, fun _ => ?_⟩
        by_cases hp : p ∈ A
        · rw [show τ p = (T : WithTop Time) from Set.piecewise_eq_of_mem _ _ _ hp]
          exact WithTop.coe_le_coe.mpr hu
        · rw [show τ p = σ p from Set.piecewise_eq_of_notMem _ _ _ hp]
          exact (hCap p).trans (WithTop.coe_le_coe.mpr hu)
      rw [he]
      exact @MeasurableSet.univ _ (F u)
    · have he : {p | τ p ≤ (u : WithTop Time)} =
          {p | σ p ≤ (u : WithTop Time)} \ (A ∩ {p | σ p ≤ (u : WithTop Time)}) := by
        ext p
        change τ p ≤ (u : WithTop Time) ↔
          σ p ≤ (u : WithTop Time) ∧ ¬ (p ∈ A ∧ σ p ≤ (u : WithTop Time))
        by_cases hp : p ∈ A
        · rw [show τ p = (T : WithTop Time) from Set.piecewise_eq_of_mem _ _ _ hp]
          have ht : ¬ (T : WithTop Time) ≤ (u : WithTop Time) :=
            fun h => hu (WithTop.coe_le_coe.mp h)
          simp only [hp, true_and, and_not_self, iff_false]
          exact ht
        · rw [show τ p = σ p from Set.piecewise_eq_of_notMem _ _ _ hp]
          simp [hp]
      rw [he]
      exact (hσ u).diff (hA.2 u)
  have hτT (p : Ω) : τ p ≤ (T : WithTop Time) := by
    by_cases hp : p ∈ A
    · rw [show τ p = (T : WithTop Time) from Set.piecewise_eq_of_mem _ _ _ hp]
    · rw [show τ p = σ p from Set.piecewise_eq_of_notMem _ _ _ hp]
      exact hCap p
  obtain ⟨_, hm⟩ := continuous_martingale_bounded_stopped_mean F M hM
    (ae_of_all _ hMc) τ hτ T hτT
  have hmA : MeasurableSet A := hσ.measurableSpace_le A hA
  have he : stoppedValue M τ = A.piecewise (M T) (stoppedValue M σ) := by
    funext p
    by_cases hp : p ∈ A
    · rw [Set.piecewise_eq_of_mem _ _ _ hp]
      change M (τ p).untopA p = M T p
      rw [show τ p = (T : WithTop Time) from Set.piecewise_eq_of_mem _ _ _ hp,
        WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hp]
      change M (τ p).untopA p = M (σ p).untopA p
      rw [show τ p = σ p from Set.piecewise_eq_of_notMem _ _ _ hp]
  rw [he, integral_piecewise hmA (hM.integrable T).integrableOn hi.integrableOn] at hm
  rw [← integral_add_compl hmA hi] at hMean
  exact add_right_cancel (hMean.trans hm.symm)

private theorem martingale_stopped_true {Y : Process Ω ℝ}
    (hY : Martingale Y F P) (hYc : ∀ p, Continuous (fun t => Y t p))
    {σ : Ω → WithTop Time} (hσ : IsStoppingTime F σ) :
    Martingale (stoppedProcess Y σ) F P :=
  martingale_stoppedProcess_of_ae_eq hY.stronglyAdapted hYc hY (ae_of_all _ hYc) hσ
    (fun _ => EventuallyEq.rfl)

private theorem continuous_stopped_time {Y : Process Ω ℝ}
    (hY : ∀ p, Continuous (fun t => Y t p)) (σ : Ω → WithTop Time) (p : Ω) :
    Continuous (fun t => stoppedProcess Y σ t p) := by
  by_cases h : σ p = ⊤
  · convert hY p using 1
    funext t
    apply stoppedProcess_eq_of_le
    rw [h]
    exact le_top
  · let u := (σ p).untop h
    have hu : σ p = (u : WithTop Time) := (WithTop.coe_untop _ h).symm
    have hCont := (hY p).comp (continuous_id.min (continuous_const (y := u)))
    convert hCont using 1
    funext t
    change stoppedProcess Y σ t p = Y (min t u) p
    by_cases ht : t ≤ u
    · rw [min_eq_left ht]
      apply stoppedProcess_eq_of_le
      rw [hu]
      exact WithTop.coe_le_coe.mpr ht
    · have hut := le_of_not_ge ht
      rw [min_eq_right hut, stoppedProcess_eq_of_ge
        (show σ p ≤ (t : WithTop Time) from hu.symm ▸ WithTop.coe_le_coe.mpr hut),
        WithTop.untopA_eq_untop h]

private theorem memLp_of_bound {A : Ω → ℝ} {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (hA : StronglyMeasurable[m] A) (C : ℝ≥0) (hC : ∀ p, ‖A p‖ ≤ (C : ℝ)) :
    MemLp A 2 P :=
  (memLp_const (C : ℝ)).mono (hA.mono hm).aestronglyMeasurable
    (ae_of_all _ fun p => (hC p).trans (le_abs_self _))

private theorem integral_mul_centered_difference_zero
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {A U V : Ω → ℝ}
    (hA : StronglyMeasurable[m] A) (hA₂ : MemLp A 2 P) (hU₂ : MemLp U 2 P) (hV₂ : MemLp V 2 P)
    (hV : StronglyMeasurable[m] V) (hE : V =ᵐ[P] P[U | m]) :
    (∫ p, A p * (U p - V p) ∂P) = 0 := by
  have hUi := hU₂.integrable (by norm_num)
  have hVi := hV₂.integrable (by norm_num)
  have hDiff := condExp_sub hUi hVi m
  have hC : P[U - V | m] =ᵐ[P] 0 := by
    rw [condExp_of_stronglyMeasurable hm hV hVi] at hDiff
    filter_upwards [hDiff, hE] with p hD hp
    simp only [Pi.sub_apply, Pi.zero_apply] at hD ⊢
    rw [hD, ← hp, sub_self]
  exact integral_mul_eq_zero_of_condExp_zero hm hA hA₂ (hU₂.sub hV₂) hC


/-- The bounded weight revealed at a stopping time can multiply the
subsequent increment of a continuous true martingale. The resulting
process is a true martingale in the same raw filtration. -/
theorem martingale_stoppedWeight_mul_increment {M Y : Process Ω ℝ}
    (hMa : StronglyAdapted F M) (hMc : ∀ p, Continuous (fun t => M t p))
    (hY : Martingale Y F P) (hYc : ∀ p, Continuous (fun t => Y t p))
    (C D : ℝ≥0) (hMb : ∀ t p, ‖M t p‖ ≤ (C : ℝ)) (hYb : ∀ t p, ‖Y t p‖ ≤ (D : ℝ))
    {σ : Ω → WithTop Time} (hσ : IsStoppingTime F σ) :
    Martingale (fun t p => stoppedProcess M σ t p * (Y t p - stoppedProcess Y σ t p)) F P := by
  classical
  let L := stoppedProcess M σ
  let Yσ := stoppedProcess Y σ
  let B (t : Time) (p : Ω) := Y t p - Yσ t p
  let Z (t : Time) (p : Ω) := L t p * B t p
  have hLa : StronglyAdapted F L := hMa.stoppedProcess hMc hσ
  have hYσ : Martingale Yσ F P := martingale_stopped_true hY hYc hσ
  have hB : Martingale B F P := hY.sub hYσ
  have hZa : StronglyAdapted F Z := hLa.mul hB.stronglyAdapted
  have hL₂ (t : Time) : MemLp (L t) 2 P :=
    memLp_of_bound (F.le t) (hLa t) C (fun p => hMb _ _)
  have hY₂ (t : Time) : MemLp (Y t) 2 P :=
    memLp_of_bound (F.le t) (hY.stronglyMeasurable t) D (hYb t)
  have hYσ₂ (t : Time) : MemLp (Yσ t) 2 P :=
    memLp_of_bound (F.le t) (hYσ.stronglyMeasurable t) D (fun p => hYb _ _)
  have hB₂ (t : Time) : MemLp (B t) 2 P := (hY₂ t).sub (hYσ₂ t)
  have hZi (t : Time) : Integrable (Z t) P := (hL₂ t).integrable_mul (hB₂ t)
  apply ISDE.Finite.martingale_of_setIntegral_eq F Z hZa hZi
  intro s t hst A hA
  let E : Set Ω := {p | σ p ≤ (s : WithTop Time)}
  let A₁ := A ∩ E
  let A₂ := A ∩ Eᶜ
  have hA₁ : MeasurableSet[F s] A₁ := hA.inter (hσ s)
  have hA₂ : MeasurableSet[F s] A₂ := hA.inter (hσ s).compl
  have hA₁m : MeasurableSet A₁ := F.le s _ hA₁
  have hA₂m : MeasurableSet A₂ := F.le s _ hA₂
  let w₁ := A₁.indicator (L s)
  have hw₁ : StronglyMeasurable[F s] w₁ := (hLa s).indicator hA₁
  have hw₁₂ : MemLp w₁ 2 P := (hL₂ s).indicator hA₁m.nullMeasurableSet
  have hStep₁ : (∫ p, w₁ p * (B t p - B s p) ∂P) = 0 :=
    integral_mul_centered_difference_zero (F.le s) hw₁ hw₁₂ (hB₂ t) (hB₂ s)
      (hB.stronglyMeasurable s) (hB.condExp_ae_eq hst).symm
  have hI₁ : (∫ p in A₁, (Z t p - Z s p) ∂P) = 0 := by
    have he : (fun p => w₁ p * (B t p - B s p)) =
        A₁.indicator (fun p => L s p * (B t p - B s p)) := by
      funext p
      by_cases hp : p ∈ A₁ <;> simp [w₁, hp]
    rw [he, integral_indicator hA₁m] at hStep₁
    rw [← hStep₁]
    apply setIntegral_congr_fun hA₁m
    intro p hp
    have hσs : σ p ≤ (s : WithTop Time) := hp.2
    have hσt := hσs.trans (WithTop.coe_le_coe.mpr hst)
    have hLs : L t p = L s p := by
      change stoppedProcess M σ t p = stoppedProcess M σ s p
      rw [stoppedProcess_eq_of_ge hσt, stoppedProcess_eq_of_ge hσs]
    simp only [Z, hLs, mul_sub]
  let ρ (p : Ω) : WithTop Time := min (t : WithTop Time) (σ p)
  have hρ : IsStoppingTime F ρ := (isStoppingTime_const F t).min hσ
  have hρb (p : Ω) : ρ p ≤ (t : WithTop Time) := min_le_left _ _
  have hA₂ρ : MeasurableSet[hρ.measurableSpace] A₂ := by
    refine ⟨le_iSup F s A₂ hA₂, fun u => ?_⟩
    by_cases hsu : s ≤ u
    · exact (F.mono hsu _ hA₂).inter (hρ u)
    · have he : A₂ ∩ {p | ρ p ≤ (u : WithTop Time)} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro p hp
        have hpσ : ¬ σ p ≤ (s : WithTop Time) := hp.1.2
        have hσp : (s : WithTop Time) ≤ σ p := (lt_of_not_ge hpσ).le
        have hsρ : (s : WithTop Time) ≤ ρ p := le_min (WithTop.coe_le_coe.mpr hst) hσp
        exact hsu (WithTop.coe_le_coe.mp (hsρ.trans hp.2))
      rw [he]
      exact @MeasurableSet.empty _ (F u)
  let Mρ := stoppedValue M ρ
  let Yρ := stoppedValue Y ρ
  have hMρ : StronglyMeasurable[hρ.measurableSpace] Mρ :=
    (measurable_stoppedValue (hMa.isStronglyProgressive_of_continuous hMc) hρ).stronglyMeasurable
  have hYρ : StronglyMeasurable[hρ.measurableSpace] Yρ :=
    (measurable_stoppedValue (hY.stronglyAdapted.isStronglyProgressive_of_continuous hYc) hρ).stronglyMeasurable
  let w₂ := A₂.indicator Mρ
  have hw₂ : StronglyMeasurable[hρ.measurableSpace] w₂ := hMρ.indicator hA₂ρ
  have hw₂₂ : MemLp w₂ 2 P := (memLp_of_bound hρ.measurableSpace_le hMρ C
    (fun p => hMb _ _)).indicator hA₂m.nullMeasurableSet
  have hYρ₂ : MemLp Yρ 2 P :=
    memLp_of_bound hρ.measurableSpace_le hYρ D (fun p => hYb _ _)
  have hStep₂ : (∫ p, w₂ p * (Y t p - Yρ p) ∂P) = 0 :=
    integral_mul_centered_difference_zero hρ.measurableSpace_le hw₂ hw₂₂ (hY₂ t) hYρ₂ hYρ
      (stoppedValue_ae_eq_condExp_of_le_const_continuous hY hYc hρ t hρb)
  have hI₂ : (∫ p in A₂, (Z t p - Z s p) ∂P) = 0 := by
    have he : (fun p => w₂ p * (Y t p - Yρ p)) =
        A₂.indicator (fun p => Mρ p * (Y t p - Yρ p)) := by
      funext p
      by_cases hp : p ∈ A₂ <;> simp [w₂, hp]
    rw [he, integral_indicator hA₂m] at hStep₂
    rw [← hStep₂]
    apply setIntegral_congr_fun hA₂m
    intro p hp
    have hpσ : ¬ σ p ≤ (s : WithTop Time) := hp.2
    have hsp : (s : WithTop Time) ≤ σ p := (lt_of_not_ge hpσ).le
    have hb : B s p = 0 := by
      change Y s p - stoppedProcess Y σ s p = 0
      rw [stoppedProcess_eq_of_le hsp, sub_self]
    change L t p * B t p - L s p * B s p = _
    rw [hb, mul_zero, sub_zero]
    rfl
  have hUnion : A₁ ∪ A₂ = A := by
    simp [A₁, A₂, ← inter_union_distrib_left]
  have hDisj : Disjoint A₁ A₂ :=
    Set.disjoint_left.mpr fun _ h₁ h₂ => h₂.2 h₁.2
  have hS : (∫ p in A, (Z t p - Z s p) ∂P) = 0 := by
    let W (p : Ω) := Z t p - Z s p
    have hWi : Integrable W P := (hZi t).sub (hZi s)
    change (∫ p in A, W p ∂P) = 0
    rw [← hUnion, setIntegral_union hDisj hA₂m hWi.integrableOn hWi.integrableOn]
    simpa using congrArg₂ (· + ·) hI₁ hI₂
  rw [integral_sub (hZi t).integrableOn (hZi s).integrableOn] at hS
  exact sub_eq_zero.mp hS

/-- Two bounded continuous martingales stopped over a shared interval
have the corresponding mixed compensated product. The covariance
primitive is stopped at both endpoints of the interval. -/
theorem martingale_stoppedIncrement_product_compensated
    {M N Q : Process Ω ℝ} (hM : Martingale M F P) (hN : Martingale N F P)
    (hMNQ : Martingale (fun t p => M t p * N t p - Q t p) F P)
    (hMc : ∀ p, Continuous (fun t => M t p)) (hNc : ∀ p, Continuous (fun t => N t p))
    (hQc : ∀ p, Continuous (fun t => Q t p))
    (C D : ℝ≥0) (hMb : ∀ t p, ‖M t p‖ ≤ (C : ℝ)) (hNb : ∀ t p, ‖N t p‖ ≤ (D : ℝ))
    {σ τ : Ω → WithTop Time} (hσ : IsStoppingTime F σ) (hτ : IsStoppingTime F τ) (hστ : σ ≤ τ) :
    let U := stoppedProcess M τ - stoppedProcess M σ
    let V := stoppedProcess N τ - stoppedProcess N σ
    Martingale U F P ∧ Martingale V F P ∧
      Martingale (fun t p => U t p * V t p -
        (stoppedProcess Q τ t p - stoppedProcess Q σ t p)) F P := by
  let Mτ := stoppedProcess M τ
  let Mσ := stoppedProcess M σ
  let Nτ := stoppedProcess N τ
  let Nσ := stoppedProcess N σ
  have hMτ : Martingale Mτ F P := martingale_stopped_true hM hMc hτ
  have hMσ : Martingale Mσ F P := martingale_stopped_true hM hMc hσ
  have hNτ : Martingale Nτ F P := martingale_stopped_true hN hNc hτ
  have hNσ : Martingale Nσ F P := martingale_stopped_true hN hNc hσ
  refine ⟨hMτ.sub hMσ, hNτ.sub hNσ, ?_⟩
  have h1 := martingale_stoppedWeight_mul_increment hM.stronglyAdapted hMc hNτ
    (continuous_stopped_time hNc τ) C D hMb (fun t p => hNb _ _) hσ
  have h2 := martingale_stoppedWeight_mul_increment hN.stronglyAdapted hNc hMτ
    (continuous_stopped_time hMc τ) D C hNb (fun t p => hMb _ _) hσ
  rw [show stoppedProcess Nτ σ = Nσ from stoppedProcess_stoppedProcess_of_le_right hστ] at h1
  rw [show stoppedProcess Mτ σ = Mσ from stoppedProcess_stoppedProcess_of_le_right hστ] at h2
  have hC (p : Ω) : Continuous (fun t => M t p * N t p - Q t p) :=
    ((hMc p).mul (hNc p)).sub (hQc p)
  have hDiff :=
    (martingale_stopped_true hMNQ hC hτ).sub (martingale_stopped_true hMNQ hC hσ)
  have h := (hDiff.sub h1).sub h2
  convert h using 1
  funext t p
  change (Mτ t p - Mσ t p) * (Nτ t p - Nσ t p) -
      (stoppedProcess Q τ t p - stoppedProcess Q σ t p) =
    (Mτ t p * Nτ t p - stoppedProcess Q τ t p) -
      (Mσ t p * Nσ t p - stoppedProcess Q σ t p) -
        Mσ t p * (Nτ t p - Nσ t p) - Nσ t p * (Mτ t p - Mσ t p)
  ring

end GLNSpde
