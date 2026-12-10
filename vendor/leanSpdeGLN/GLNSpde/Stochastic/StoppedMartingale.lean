module

public import GLNSpde.Draft.Processes
import LaguerreEvolution.Internal.CountableStoppingApproximation
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Stopped martingale test identities and transport to the canonical path
law. Continuous-time optional sampling is used in the raw filtration. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators
open LaguerreGeneral.Internal

namespace GLNSpde

open Draft

variable {Ω : Type} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {F : Filtration Time mΩ}

/-- The bounded-stopping expectation theorem implies the full conditional
test identity by pasting two stopping times on the test event. -/
theorem stoppedMartingale_setIntegral_eq [IsProbabilityMeasure P] {M : Process Ω ℝ}
    (hM : Martingale M F P) (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    {τ : Ω → WithTop Time} (hτ : IsStoppingTime F τ) {s t : Time} (hst : s ≤ t)
    {A : Set Ω} (hA : MeasurableSet[F s] A) :
    (∫ ω in A, stoppedProcess M τ s ω ∂P) =
      ∫ ω in A, stoppedProcess M τ t ω ∂P := by
  classical
  let σ (v : Time) := fun ω => min (v : WithTop Time) (τ ω)
  let E := A ∩ {ω | (s : WithTop Time) < τ ω}
  have hE : MeasurableSet[F s] E := hA.inter (hτ.measurableSet_gt s)
  let ρ := E.piecewise (σ t) (σ s)
  have hσ (v : Time) : IsStoppingTime F (σ v) := (isStoppingTime_const F v).min hτ
  have hρ : IsStoppingTime F ρ := by
    intro u
    by_cases hsu : s ≤ u
    · have he : {ω | ρ ω ≤ u} =
          (({ω | σ t ω ≤ u} ∩ E) ∪ ({ω | σ s ω ≤ u} ∩ Eᶜ)) := by
        ext ω
        by_cases hω : ω ∈ E <;> simp [ρ, hω]
      rw [he]
      have hEu := F.mono hsu _ hE
      exact ((hσ t u).inter hEu).union ((hσ s u).inter hEu.compl)
    · have hu : (u : WithTop Time) < (s : WithTop Time) :=
        WithTop.coe_lt_coe.mpr (lt_of_not_ge hsu)
      have hu' := hu.trans_le (WithTop.coe_le_coe.mpr hst)
      have he : {ω | ρ ω ≤ u} = {ω | τ ω ≤ u} := by
        ext ω
        by_cases hω : ω ∈ E
        · simp only [mem_ofPred_eq, ρ, Set.piecewise_eq_of_mem _ _ _ hω, σ]
          exact min_le_iff.trans (or_iff_right (not_le_of_gt hu'))
        · simp only [mem_ofPred_eq, ρ, Set.piecewise_eq_of_notMem _ _ _ hω, σ]
          exact min_le_iff.trans (or_iff_right (not_le_of_gt hu))
      rw [he]
      exact hτ u
  have hρt (ω : Ω) : ρ ω ≤ t := by
    by_cases hω : ω ∈ E
    · simpa only [ρ, Set.piecewise_eq_of_mem E (σ t) (σ s) hω] using
        (min_le_left (t : WithTop Time) (τ ω))
    · simpa only [ρ, Set.piecewise_eq_of_notMem E (σ t) (σ s) hω] using
        (min_le_left (s : WithTop Time) (τ ω)).trans (WithTop.coe_le_coe.mpr hst)
  obtain ⟨hintρ, heρ⟩ := continuous_martingale_bounded_stopped_mean F M hM hMc ρ hρ t hρt
  obtain ⟨hints, hes⟩ := continuous_martingale_bounded_stopped_mean F M hM hMc
    (σ s) (hσ s) s (fun ω => min_le_left _ _)
  have hmeas : MeasurableSet A := F.le s _ hA
  have hleft : (∫ ω in A, stoppedValue M ρ ω ∂P) =
      ∫ ω in A, stoppedValue M (σ t) ω ∂P := by
    apply setIntegral_congr_fun hmeas
    intro ω hω
    by_cases h : (s : WithTop Time) < τ ω
    · simp only [stoppedValue, ρ, Set.piecewise_eq_of_mem E (σ t) (σ s)
        (show ω ∈ E from ⟨hω, h⟩)]
    · have hnot : ω ∉ E := fun he => h he.2
      have hle : τ ω ≤ (s : WithTop Time) := le_of_not_gt h
      simp only [stoppedValue, ρ, Set.piecewise_eq_of_notMem E (σ t) (σ s) hnot,
        σ, min_eq_right hle, min_eq_right (hle.trans (WithTop.coe_le_coe.mpr hst))]
  have hright : (∫ ω in Aᶜ, stoppedValue M ρ ω ∂P) =
      ∫ ω in Aᶜ, stoppedValue M (σ s) ω ∂P := by
    apply setIntegral_congr_fun hmeas.compl
    intro ω hω
    have hnot : ω ∉ E := fun he => hω he.1
    simp only [stoppedValue, ρ, Set.piecewise_eq_of_notMem E (σ t) (σ s) hnot]
  rw [← integral_add_compl hmeas hintρ, hleft, hright] at heρ
  rw [← integral_add_compl hmeas hints] at hes
  simpa only [stoppedProcess_eq_stoppedValue] using
    add_right_cancel (hes.trans heρ.symm)

private theorem stoppedMartingale_integrable [IsProbabilityMeasure P] {M : Process Ω ℝ}
    (hM : Martingale M F P) (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    {τ : Ω → WithTop Time} (hτ : IsStoppingTime F τ) (t : Time) :
    Integrable (stoppedProcess M τ t) P :=
  (continuous_martingale_bounded_stopped_mean F M hM hMc _ ((isStoppingTime_const F t).min hτ)
    t (fun _ => min_le_left _ _)).1

/-- A continuous adapted target has a true stopped martingale whenever its
stopped values agree with those of a continuous true martingale. The
comparison martingale can have only almost surely continuous paths. -/
theorem martingale_stoppedProcess_of_ae_eq [IsProbabilityMeasure P] {Y M : Process Ω ℝ}
    (hYa : StronglyAdapted F Y) (hYc : ∀ ω, Continuous (fun t => Y t ω))
    (hM : Martingale M F P) (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    {τ : Ω → WithTop Time} (hτ : IsStoppingTime F τ)
    (hEq : ∀ t, stoppedProcess M τ t =ᵐ[P] stoppedProcess Y τ t) :
    Martingale (stoppedProcess Y τ) F P := by
  have ha := hYa.stoppedProcess hYc hτ
  have hi (t : Time) := (stoppedMartingale_integrable hM hMc hτ t).congr (hEq t)
  refine ⟨ha, fun s t hst => (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hi t)
    (fun _ _ _ => (hi s).integrableOn) ?_ (ha s).aestronglyMeasurable).symm⟩
  intro A hA _
  have hm : MeasurableSet A := F.le s _ hA
  rw [← setIntegral_congr_ae hm ((hEq s).mono fun _ h _ => h),
    ← setIntegral_congr_ae hm ((hEq t).mono fun _ h _ => h)]
  exact stoppedMartingale_setIntegral_eq hM hMc hτ hst hA

/-- Martingales on the realization descend through a measurable path map.
The filtration condition uses the actual past of the image. -/
theorem martingale_of_map {Ξ : Type} {mΞ : MeasurableSpace Ξ}
    [IsProbabilityMeasure P] {G : Filtration Time mΞ} {Z : Ω → Ξ}
    (hZ : Measurable Z) (hFil : ∀ t, (G t).comap Z ≤ F t) {Y : Process Ξ ℝ}
    (hY : StronglyAdapted G Y)
    (h : Martingale (fun t ω => Y t (Z ω)) F P) :
    Martingale Y G (P.map Z) := by
  have hi (t : Time) : Integrable (Y t) (P.map Z) :=
    (integrable_map_measure ((hY t).mono (G.le t)).aestronglyMeasurable hZ.aemeasurable).mpr
      (h.integrable t)
  refine ⟨hY, fun s t hst => (ae_eq_condExp_of_forall_setIntegral_eq (G.le s) (hi t)
    (fun _ _ _ => (hi s).integrableOn) ?_ (hY s).aestronglyMeasurable).symm⟩
  intro A hA _
  rw [setIntegral_map (G.le s A hA) (hi s).aestronglyMeasurable hZ.aemeasurable,
    setIntegral_map (G.le s A hA) (hi t).aestronglyMeasurable hZ.aemeasurable]
  exact h.setIntegral_eq hst (hFil s _ ⟨A, hA, rfl⟩)

end GLNSpde
