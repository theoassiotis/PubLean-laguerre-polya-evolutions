module

public import LaguerrePolyaEvolutions.Statements
public import GLNSpde.Stochastic.BoundedLocalMartingale
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Removing the localising sequence on a bounded interval by an initial-event
integrable envelope, as used for (46)–(49) of arXiv:2611.08073v1. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace LaguerrePolyaEvolutions

open GLNSpde.Draft

/-- On an event from time zero, an integrable bound on the entire finite time interval
allows passage from stopped to unstopped martingale tests on the original filtration. -/
theorem isLocalMartingale_setIntegral_eq_of_event_envelope
    {Ω : Type} {m : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {F : Filtration Time m}
    {Y : Process Ω ℝ} (hY : isLocalMartingale P F Y)
    {r t : Time} (hrt : r ≤ t) {A B : Set Ω}
    (hA : MeasurableSet[F r] A) (hB : MeasurableSet[F 0] B)
    {G : Ω → ℝ} (hG : IntegrableOn G B P)
    (hYbound : ∀ᵐ ω ∂P.restrict B, ∀ s ≤ t, ‖Y s ω‖ ≤ G ω) :
    (∫ ω in A ∩ B, Y r ω ∂P) = ∫ ω in A ∩ B, Y t ω ∂P := by
  obtain ⟨τ, _, hEx, hM⟩ := hY
  have hAB : MeasurableSet[F r] (A ∩ B) := hA.inter (F.mono bot_le _ hB)
  let ν := P.restrict (A ∩ B)
  have hν : ν ≤ P.restrict B := Measure.restrict_mono_set P inter_subset_right
  have hGν : Integrable G ν := (show Integrable G (P.restrict B) from hG).mono_measure hν
  have hbound := ae_mono hν hYbound
  have hlim (s : Time) (hs : s ≤ t) :
      Tendsto (fun n => ∫ ω, stoppedProcess Y (τ n) s ω ∂ν) atTop
        (𝓝 (∫ ω, Y s ω ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence G
    · exact fun n => (hM n).integrable s |>.integrableOn.aestronglyMeasurable
    · exact hGν
    · intro n
      filter_upwards [hbound] with ω hω
      apply hω _ _
      have hfinite : min (s : WithTop Time) (τ n ω) ≠ ⊤ :=
        ((min_le_left _ _).trans_lt (WithTop.coe_lt_top s)).ne
      refine le_trans ?_ hs
      rw [← WithTop.coe_le_coe, WithTop.untopA_eq_untop hfinite, WithTop.coe_untop]
      exact min_le_left _ _
    · apply ae_restrict_of_ae
      filter_upwards [hEx] with ω hω
      obtain ⟨k, hk⟩ := exists_nat_gt (s : ℝ)
      have hk' : (s : WithTop Time) ≤ ((k : Time) : WithTop Time) := by
        exact_mod_cast hk.le
      apply tendsto_const_nhds.congr'
      filter_upwards [hω.2 k] with n hn
      exact (stoppedProcess_eq_of_le (hk'.trans hn)).symm
  have heq : (fun n => ∫ ω, stoppedProcess Y (τ n) r ω ∂ν) =
      fun n => ∫ ω, stoppedProcess Y (τ n) t ω ∂ν :=
    funext fun n => (hM n).setIntegral_eq hrt hAB
  have hl := hlim r hrt
  rw [heq] at hl
  exact tendsto_nhds_unique hl (hlim t le_rfl)

/-- Complex form of the event-weighted localisation argument. The envelopes and
tests are taken on the filtration of the supplied solution. -/
theorem isComplexLocalMartingale_setIntegral_eq_of_event_envelope
    {Ω : Type} {m : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {F : Filtration Time m}
    {Y : Process Ω ℂ} (hY : isComplexLocalMartingale P F Y) (hYa : StronglyAdapted F Y)
    {r t : Time} (hrt : r ≤ t) {A B : Set Ω}
    (hA : MeasurableSet[F r] A) (hB : MeasurableSet[F 0] B)
    {G : Ω → ℝ} (hG : IntegrableOn G B P)
    (hYbound : ∀ᵐ ω ∂P.restrict B, ∀ s ≤ t, ‖Y s ω‖ ≤ G ω) :
    (∫ ω in A ∩ B, Y r ω ∂P) = ∫ ω in A ∩ B, Y t ω ∂P := by
  have hν : P.restrict (A ∩ B) ≤ P.restrict B := Measure.restrict_mono_set P inter_subset_right
  have hG' : Integrable G (P.restrict B) := hG
  have hbound : ∀ᵐ ω ∂P.restrict (A ∩ B), ∀ s ≤ t, ‖Y s ω‖ ≤ G ω := ae_mono hν hYbound
  have hInt (s : Time) (hs : s ≤ t) : IntegrableOn (Y s) (A ∩ B) P :=
    (hG'.mono_measure hν).mono' ((hYa s).mono (F.le s)).aestronglyMeasurable
      (hbound.mono fun ω hω => hω s hs)
  have hre := isLocalMartingale_setIntegral_eq_of_event_envelope hY.1 hrt hA hB hG
    (hYbound.mono fun ω hω s hs => (Complex.abs_re_le_norm _).trans (hω s hs))
  have him := isLocalMartingale_setIntegral_eq_of_event_envelope hY.2 hrt hA hB hG
    (hYbound.mono fun ω hω s hs => (Complex.abs_im_le_norm _).trans (hω s hs))
  apply Complex.ext
  · exact (Complex.reCLM.integral_comp_comm (hInt r hrt)).symm.trans
      (hre.trans (Complex.reCLM.integral_comp_comm (hInt t le_rfl)))
  · exact (Complex.imCLM.integral_comp_comm (hInt r hrt)).symm.trans
      (him.trans (Complex.imCLM.integral_comp_comm (hInt t le_rfl)))

end LaguerrePolyaEvolutions
