module

public import GLNSpde.Stochastic.StoppedMartingale
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Continuous-time optional sampling for a localized process whose stopped
values are uniformly bounded. Used when passing local martingale identities
through a limit of path laws. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace GLNSpde

open Draft

private theorem continuous_stoppedProcess_path {Ω : Type} {Y : Process Ω ℝ}
    {τ : Ω → WithTop Time} (ω : Ω) (hc : Continuous (fun t => Y t ω)) :
    Continuous (fun t => stoppedProcess Y τ t ω) := by
  by_cases h : τ ω = ⊤
  · convert hc using 1
    funext t
    apply stoppedProcess_eq_of_le
    rw [h]
    exact le_top
  · let u := (τ ω).untop h
    have he : τ ω = (u : WithTop Time) := (WithTop.coe_untop _ h).symm
    have hCont := hc.comp (continuous_id.min (continuous_const (y := u)))
    convert hCont using 1
    funext t
    change stoppedProcess Y τ t ω = Y (min t u) ω
    by_cases ht : t ≤ u
    · rw [min_eq_left ht]
      apply stoppedProcess_eq_of_le
      rw [he]
      exact WithTop.coe_le_coe.mpr ht
    · have hu := le_of_not_ge ht
      rw [min_eq_right hu, stoppedProcess_eq_of_ge (show τ ω ≤ (t : WithTop Time) from
        he.symm ▸ WithTop.coe_le_coe.mpr hu), WithTop.untopA_eq_untop h]

theorem martingale_stoppedLocal_of_ae_uniformBound {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration Time mΩ} {Y : Process Ω ℝ}
    (ha : StronglyAdapted F Y) (hc : ∀ ω, Continuous (fun t => Y t ω))
    (hY : isLocalMartingale P F Y) {σ : Ω → WithTop Time} (hσ : IsStoppingTime F σ)
    (C : ℝ) (hC : ∀ᵐ ω ∂P, ∀ (t : Time), (t : WithTop Time) ≤ σ ω → ‖Y t ω‖ ≤ C) :
    Martingale (stoppedProcess Y σ) F P := by
  obtain ⟨τ, hτ, hEx, hM⟩ := hY
  let Z := stoppedProcess Y σ
  let ZN (n : ℕ) := stoppedProcess (stoppedProcess Y (τ n)) σ
  have hZa : StronglyAdapted F Z := ha.stoppedProcess hc hσ
  have hZN (n : ℕ) : Martingale (ZN n) F P :=
    martingale_stoppedProcess_of_ae_eq ((hM n).stronglyAdapted)
      (fun ω => continuous_stoppedProcess_path ω (hc ω)) (hM n)
      (ae_of_all _ fun ω => continuous_stoppedProcess_path ω (hc ω)) hσ (fun _ => EventuallyEq.rfl)
  have hb (u : Time) (ω : Ω) (hω : ∀ (t : Time), (t : WithTop Time) ≤ σ ω → ‖Y t ω‖ ≤ C)
      (ρ : WithTop Time) (h : ρ ≤ σ ω) :
      ‖Y (min (u : WithTop Time) ρ).untopA ω‖ ≤ C := by
    have hn : min (u : WithTop Time) ρ ≠ ⊤ :=
      (lt_of_le_of_lt (min_le_left _ _) (WithTop.coe_lt_top u)).ne
    apply hω
    rw [WithTop.untopA_eq_untop hn, WithTop.coe_untop]
    exact (min_le_right _ _).trans h
  have hi (u : Time) : Integrable (Z u) P :=
    (integrable_const C).mono' ((hZa u).mono (F.le u)).aestronglyMeasurable
      (hC.mono fun ω hω => hb u ω hω (σ ω) le_rfl)
  refine ⟨hZa, fun s t hst => (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hi t)
    (fun _ _ _ => (hi s).integrableOn) ?_ (hZa s).aestronglyMeasurable).symm⟩
  intro A hA _
  have hLim (u : Time) :
      Tendsto (fun n => ∫ ω in A, ZN n u ω ∂P) atTop (𝓝 (∫ ω in A, Z u ω ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => C)
    · exact fun n => (hZN n).integrable u |>.integrableOn.aestronglyMeasurable
    · exact integrable_const _
    · intro n
      apply ae_restrict_of_ae
      filter_upwards [hC] with ω hω
      change ‖(stoppedProcess (stoppedProcess Y (τ n)) σ) u ω‖ ≤ C
      rw [stoppedProcess_stoppedProcess', stoppedProcess]
      exact hb u ω hω (min (σ ω) (τ n ω)) (min_le_left _ _)
    · apply ae_restrict_of_ae
      filter_upwards [hEx] with ω hω
      obtain ⟨k, hk⟩ := exists_nat_gt (u : ℝ)
      have hk' : (u : WithTop Time) ≤ ((k : Time) : WithTop Time) := by
        exact_mod_cast hk.le
      apply tendsto_const_nhds.congr'
      filter_upwards [hω.2 k] with n hn
      symm
      change (stoppedProcess (stoppedProcess Y (τ n)) σ) u ω = Z u ω
      rw [stoppedProcess_stoppedProcess', stoppedProcess, show Z u ω =
        Y (min (u : WithTop Time) (σ ω)).untopA ω from rfl, ← min_assoc,
        min_eq_left ((min_le_left _ _).trans (hk'.trans hn))]
  have hEq : (fun n => ∫ ω in A, ZN n s ω ∂P) =
      fun n => ∫ ω in A, ZN n t ω ∂P := funext fun n => (hZN n).setIntegral_eq hst hA
  have hs := hLim s
  rw [hEq] at hs
  exact tendsto_nhds_unique hs (hLim t)

theorem martingale_stoppedLocal_of_uniformBound {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration Time mΩ} {Y : Process Ω ℝ}
    (ha : StronglyAdapted F Y) (hc : ∀ ω, Continuous (fun t => Y t ω))
    (hY : isLocalMartingale P F Y) {σ : Ω → WithTop Time} (hσ : IsStoppingTime F σ)
    (C : ℝ) (hC : ∀ (ω : Ω) (t : Time), (t : WithTop Time) ≤ σ ω → ‖Y t ω‖ ≤ C) :
    Martingale (stoppedProcess Y σ) F P :=
  martingale_stoppedLocal_of_ae_uniformBound ha hc hY hσ C (ae_of_all _ hC)

end GLNSpde
