module

public import GLNSpde.Stochastic.AmplitudeExit
public import GLNSpde.Stochastic.BoundedLocalMartingale
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Preservation of continuous martingales under right continuation of the
filtration on the given measure space. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open GLNSpde GLNSpde.Draft
open scoped Topology

namespace LaguerrePolyaEvolutions

/-- A continuous martingale with an integrable bound on each finite time
interval remains a martingale in the right-continuous filtration. -/
theorem martingale_rightCont_of_interval_envelope
    {Ω E : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {P : Measure Ω} [IsFiniteMeasure P] {F : Filtration Time m}
    {M : Time → Ω → E} (hM : Martingale M F P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (hb : ∀ T : Time, ∃ G : Ω → ℝ, Integrable G P ∧
      ∀ᵐ ω ∂P, ∀ t ≤ T, ‖M t ω‖ ≤ G ω) : Martingale M F.rightCont P := by
  have ha : StronglyAdapted F.rightCont M := fun t => (hM.stronglyMeasurable t).mono (F.le_rightCont t)
  refine ⟨ha, fun s t hst => ?_⟩
  rcases hst.lt_or_eq with hst | rfl
  · refine (ae_eq_condExp_of_forall_setIntegral_eq (F.rightCont.le s) (hM.integrable t)
      (fun _ _ _ => (hM.integrable s).integrableOn) ?_ (ha s).aestronglyMeasurable).symm
    intro A hA _
    obtain ⟨u, _, hu, hlim⟩ := exists_seq_strictAnti_tendsto' hst
    have hFu (n : ℕ) : F.rightCont s ≤ F (u n) := by
      rw [F.rightCont_eq]
      exact iInf₂_le (u n) (hu n).1
    have htest (n : ℕ) : (∫ ω in A, M (u n) ω ∂P) = ∫ ω in A, M t ω ∂P :=
      hM.setIntegral_eq (hu n).2.le (hFu n A hA)
    obtain ⟨G, hG, hbT⟩ := hb t
    have hlimI : Tendsto (fun n => ∫ ω in A, M (u n) ω ∂P) atTop
        (𝓝 (∫ ω in A, M s ω ∂P)) := by
      apply tendsto_integral_of_dominated_convergence G
      · exact fun n => (hM.integrable (u n)).integrableOn.aestronglyMeasurable
      · exact hG.integrableOn
      · intro n
        exact ae_restrict_of_ae (hbT.mono fun ω hω => hω (u n) (hu n).2.le)
      · exact ae_restrict_of_ae (hc.mono fun ω hω => (hω.tendsto s).comp hlim)
    exact tendsto_nhds_unique hlimI
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (htest n).symm))
  · rw [condExp_of_stronglyMeasurable (F.rightCont.le s) (ha s) (hM.integrable s)]

/-- The right continuation preserves true continuous martingales with an
almost-sure uniform bound. -/
theorem martingale_rightCont_of_ae_uniformBound
    {Ω E : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {P : Measure Ω} [IsFiniteMeasure P] {F : Filtration Time m}
    {M : Time → Ω → E} (hM : Martingale M F P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (C : ℝ) (hb : ∀ᵐ ω ∂P, ∀ t : Time, ‖M t ω‖ ≤ C) : Martingale M F.rightCont P :=
  martingale_rightCont_of_interval_envelope hM hc fun _ =>
    ⟨fun _ => C, integrable_const C, hb.mono fun _ h t _ => h t⟩

/-- An adapted continuous local martingale starting at zero can be localized
on the original filtration by the amplitude stops before right continuation. -/
theorem isLocalMartingale_rightCont_of_ae_zero_start
    {Ω : Type} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {M : Process Ω ℝ} (hM : isLocalMartingale P F M)
    (ha : StronglyAdapted F M) (hc : ∀ ω, Continuous (fun t => M t ω))
    (h0 : ∀ᵐ ω ∂P, M 0 ω = 0) : isLocalMartingale P F.rightCont M := by
  let p (ω : Ω) : Path ℝ := ⟨fun t => M t ω, hc ω⟩
  let σ (n : ℕ) (ω : Ω) : WithTop Time := amplitudeExit (p ω) n
  have hσ (n : ℕ) : IsStoppingTime F (σ n) :=
    isStoppingTime_amplitudeExit p (fun t => (ha t).measurable) n
  refine ⟨σ, fun n t => F.le_rightCont t _ (hσ n t), ?_, fun n => ?_⟩
  · exact ae_of_all _ fun ω =>
      ⟨fun _ _ h => WithTop.coe_le_coe.mpr (amplitudeExit_mono (p ω) h), fun k =>
        (amplitudeExit_eventually_ge (p ω) (k : Time)).mono fun _ h => WithTop.coe_le_coe.mpr h⟩
  have hb : ∀ᵐ ω ∂P, ∀ t : Time, (t : WithTop Time) ≤ σ n ω → ‖M t ω‖ ≤ (n : ℝ) := by
    filter_upwards [h0] with ω hω
    intro t ht
    have htle : t ≤ amplitudeExit (p ω) n := WithTop.coe_le_coe.mp ht
    by_cases he : 0 < amplitudeExit (p ω) n
    · exact amplitudeExit_through (p ω) n he htle
    · have ht0 : t = 0 := le_antisymm (htle.trans (le_of_not_gt he)) bot_le
      simp [ht0, hω]
  have hstop := martingale_stoppedLocal_of_ae_uniformBound ha hc hM (hσ n) (n : ℝ) hb
  have heq (t : Time) (ω : Ω) : stoppedProcess M (σ n) t ω =
      M (min t (amplitudeExit (p ω) n)) ω := by
    simp only [stoppedProcess, σ, ← WithTop.coe_min,
      WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  refine martingale_rightCont_of_ae_uniformBound hstop (ae_of_all _ fun ω => ?_) (n : ℝ) ?_
  · simp_rw [heq]
    exact (hc ω).comp (continuous_id.min continuous_const)
  · exact hb.mono fun ω hω t => by
      rw [heq]
      exact hω _ (WithTop.coe_le_coe.mpr (min_le_right _ _))

/-- Right continuation preserves adapted continuous real local martingales.
Subtracting the integrable initial value allows amplitude stopping also for
processes with unbounded initial values. -/
theorem isLocalMartingale_rightCont
    {Ω : Type} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {M : Process Ω ℝ} (hM : isLocalMartingale P F M)
    (ha : StronglyAdapted F M) (hc : ∀ ω, Continuous (fun t => M t ω)) :
    isLocalMartingale P F.rightCont M := by
  obtain ⟨τ, hτ, hEx, hstop⟩ := hM
  have hI : Integrable (M 0) P := ((hstop 0).integrable 0).congr
    (ae_of_all _ fun ω => stoppedProcess_eq_of_le
      (show ((0 : Time) : WithTop Time) ≤ τ 0 ω from bot_le))
  have hConst : Martingale (fun _ : Time => M 0) F P := martingale_const_fun F P (ha 0) hI
  let Z (t : Time) (ω : Ω) := M t ω - M 0 ω
  have hZ : isLocalMartingale P F Z := ⟨τ, hτ, hEx, fun n => (hstop n).sub hConst⟩
  have hZa : StronglyAdapted F Z := fun t => (ha t).sub ((ha 0).mono (F.mono bot_le))
  have hZc (ω : Ω) : Continuous (fun t => Z t ω) := (hc ω).sub continuous_const
  obtain ⟨σ, hσ, hσEx, hσStop⟩ := isLocalMartingale_rightCont_of_ae_zero_start hZ hZa hZc
    (ae_of_all _ fun ω => sub_self (M 0 ω))
  have hConstRC : Martingale (fun _ : Time => M 0) F.rightCont P :=
    martingale_const_fun F.rightCont P ((ha 0).mono (F.le_rightCont 0)) hI
  refine ⟨σ, hσ, hσEx, fun n => ?_⟩
  have he : stoppedProcess M (σ n) = stoppedProcess Z (σ n) + (fun _ => M 0) := by
    funext t ω
    exact (sub_add_cancel _ _).symm
  rw [he]
  exact (hσStop n).add hConstRC

/-- The real and imaginary local martingales retain their original
localization property after right continuation. -/
theorem isComplexLocalMartingale_rightCont
    {Ω : Type} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {M : Process Ω ℂ} (hM : isComplexLocalMartingale P F M)
    (ha : StronglyAdapted F M) (hc : ∀ ω, Continuous (fun t => M t ω)) :
    isComplexLocalMartingale P F.rightCont M :=
  ⟨isLocalMartingale_rightCont hM.1
      (fun t => (Complex.continuous_re.measurable.comp (ha t).measurable).stronglyMeasurable)
      (fun ω => Complex.continuous_re.comp (hc ω)),
    isLocalMartingale_rightCont hM.2
      (fun t => (Complex.continuous_im.measurable.comp (ha t).measurable).stronglyMeasurable)
      (fun ω => Complex.continuous_im.comp (hc ω))⟩

end LaguerrePolyaEvolutions
