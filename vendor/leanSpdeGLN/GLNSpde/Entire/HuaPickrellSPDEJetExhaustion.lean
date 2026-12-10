import GLNSpde.Entire.HuaPickrellSPDEJetCompactClock
import GLNSpde.Entire.HuaPickrellSPDEJetBorel
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! Deterministic probability quantiles for common compact spectral clocks
when the chosen spectral ball may grow with the contour catalogue. -/

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace GLNSpde
open Draft LaguerreGeneral.Internal

private theorem hpCompactJetStartEvent_mono (s : ℂ) (L : ℝ) (safe : LP (1/2) → ℝ)
    {b c : ℝ≥0} (hbc : b ≤ c) :
    hpCompactJetStartEvent s L b safe ⊆ hpCompactJetStartEvent s L c safe := by
  intro p hp
  change 0 < min ((b : ℝ) - _) (safe (p 0)) at hp
  change 0 < min ((c : ℝ) - _) (safe (p 0))
  exact hp.trans_le (min_le_min (sub_le_sub_right (show (b : ℝ) ≤ (c : ℝ) from hbc) _) le_rfl)

private theorem hpCompactJetStop_cap_mono (s : ℂ) (L : ℝ) (safe : LP (1/2) → ℝ)
    (T : Time) {b c : ℝ≥0} (hbc : b ≤ c) (p : HPJetPath) :
    hpCompactJetStop s L b safe T p ≤ hpCompactJetStop s L c safe T p := by
  unfold hpCompactJetStop boundedClosedExitTime
  apply csInf_le_csInf' ⟨T, Or.inr (mem_singleton T)⟩
  rintro t (ht | hT)
  · refine Or.inl ⟨ht.1, ?_⟩
    have h := ht.2
    change min ((c : ℝ) - _) (safe (p t)) ≤ 0 at h
    change min ((b : ℝ) - _) (safe (p t)) ≤ 0
    exact (min_le_min (sub_le_sub_right (show (b : ℝ) ≤ (c : ℝ) from hbc) _) le_rfl).trans h
  · exact Or.inr hT

/-- A deterministic cap sequence for arbitrary spectral radii. Almost surely
all sufficiently late stages admit the entire deterministic time horizon. -/
theorem exists_hpCompactJetStop_exhaustion (s : ℂ) (L : ℕ → ℝ)
    (P : Measure HPJetPath) [IsFiniteMeasure P] :
    ∃ C : ℕ → ℕ, ∀ᵐ p ∂P, ∀ᶠ n in atTop,
      p ∈ hpCompactJetStartEvent s (L n) (C n : ℝ≥0) (fun _ => 1) ∧
        hpCompactJetStop s (L n) (C n : ℝ≥0) (fun _ => 1) (n : Time) p = n := by
  let E (n c : ℕ) := hpCompactJetStartEvent s (L n) (c : ℝ≥0) (fun _ => 1)
  let τ (n c : ℕ) := hpCompactJetStop s (L n) (c : ℝ≥0) (fun _ => 1) (n : Time)
  let Bad (n c : ℕ) : Set HPJetPath := {p | ¬ (p ∈ E n c ∧ τ n c p = n)}
  have hE (n c : ℕ) : MeasurableSet (E n c) :=
    (pathFiltration (S := LP (1/2))).le 0 _
      (measurableSet_hpCompactJetStartEvent s (L n) (c : ℝ≥0) continuous_const)
  have hτ (n c : ℕ) : Measurable (τ n c) := by
    have h := measurable_stoppedTime_pathFiltration
      (isStoppingTime_hpCompactJetStop s (L n) (c : ℝ≥0) (safe := fun _ => 1)
        continuous_const (n : Time)) (n : Time)
    have he : (fun p : HPJetPath => min (n : Time) (τ n c p)) = τ n c :=
      funext fun p => min_eq_right (hpCompactJetStop_le s (L n) (c : ℝ≥0) (fun _ => 1) (n : Time) p)
    rw [he] at h
    exact h.mono (pathFiltration.le _) le_rfl
  have hm (n c : ℕ) : MeasurableSet (Bad n c) :=
    ((hE n c).inter (measurableSet_eq_fun (hτ n c) measurable_const)).compl
  have hanti (n : ℕ) : Antitone (Bad n) := by
    intro b c h p hp hp'
    change ¬ (p ∈ E n c ∧ τ n c p = n) at hp
    change p ∈ E n b ∧ τ n b p = n at hp'
    have hbc : (b : ℝ≥0) ≤ c := by exact_mod_cast h
    apply hp
    refine ⟨hpCompactJetStartEvent_mono s (L n) (fun _ => 1) hbc hp'.1, ?_⟩
    apply le_antisymm (hpCompactJetStop_le s (L n) (c : ℝ≥0) (fun _ => 1) (n : Time) p)
    calc
      (n : Time) = τ n b p := hp'.2.symm
      _ ≤ τ n c p := hpCompactJetStop_cap_mono s (L n) (fun _ => 1) (n : Time) hbc p
  have hEmpty (n : ℕ) : (⋂ c, Bad n c) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨c, hc, ht⟩ := exists_hpCompactJetStop_eq_horizon s (L n) (T := (n : Time))
      (p := p) (safe := fun _ => 1) (fun _ _ => zero_lt_one)
    exact (mem_iInter.mp hp c) ⟨hc, ht⟩
  have hlim (n : ℕ) : Tendsto (fun c => P (Bad n c)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := P) (fun c => (hm n c).nullMeasurableSet)
      (hanti n) ⟨0, measure_ne_top _ _⟩
    simpa only [Function.comp_def, hEmpty n, measure_empty] using h
  have hsmall (n : ℕ) : ∃ c, P (Bad n c) < (2⁻¹ : ℝ≥0∞) ^ n :=
    ((tendsto_order.mp (hlim n)).2 _ (ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) _)).exists
  choose C hC using hsmall
  have hsum : ∑' n, P (Bad n (C n)) ≠ ∞ := by
    refine ne_top_of_le_ne_top (by simp : (2 : ℝ≥0∞) ≠ ∞) ?_
    exact (ENNReal.tsum_le_tsum (fun n => (hC n).le)).trans_eq ENNReal.tsum_geometric_two
  refine ⟨C, ?_⟩
  filter_upwards [ae_eventually_notMem (μ := P) hsum] with p hp
  filter_upwards [hp] with n hn
  exact not_not.mp hn

end GLNSpde
