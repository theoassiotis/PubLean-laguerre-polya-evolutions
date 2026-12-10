import GLNSpde.Draft.Conditional
import LaguerreEvolution.Internal.JacobiClosedGapExit
import Mathlib.Probability.Process.Stopping

/-! Natural-filtration clocks for the rational contour windows in §3.3
of arXiv:2605.06429v1. Each raw exit starts at an observed stopping
time and uses only the selected contour's current margin. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Metric
open LaguerreGeneral.Internal
open scoped NNReal Topology

namespace GLNSpde
open Draft

/-- First hit of the nonpositive half-line at or after the observed
start, capped at the deterministic terminal time. -/
def huaPickrellMarginExitAfter {Ω : Type*} (g : Time → Ω → ℝ) (τ : Ω → Time)
    (T : Time) (ω : Ω) : Time :=
  sInf ({u | τ ω ≤ u ∧ u ≤ T ∧ g u ω ≤ 0} ∪ {T})

private theorem bddBelow_huaPickrellMarginExitSet {Ω : Type*}
    (g : Time → Ω → ℝ) (τ : Ω → Time) (T : Time) (ω : Ω) :
    BddBelow ({u | τ ω ≤ u ∧ u ≤ T ∧ g u ω ≤ 0} ∪ {T}) :=
  ⟨0, fun _ _ => bot_le⟩

theorem huaPickrellMarginExitAfter_le_cap {Ω : Type*} (g : Time → Ω → ℝ)
    (τ : Ω → Time) (T : Time) (ω : Ω) : huaPickrellMarginExitAfter g τ T ω ≤ T :=
  csInf_le (bddBelow_huaPickrellMarginExitSet g τ T ω) (Or.inr (mem_singleton T))

theorem le_huaPickrellMarginExitAfter {Ω : Type*} (g : Time → Ω → ℝ)
    (τ : Ω → Time) (T : Time) (ω : Ω) (hτ : τ ω ≤ T) :
    τ ω ≤ huaPickrellMarginExitAfter g τ T ω := by
  apply le_csInf ⟨T, Or.inr (mem_singleton T)⟩
  rintro r (hr | hr)
  · exact hr.1
  · simpa only [mem_singleton_iff.mp hr] using hτ

theorem huaPickrellMarginExitAfter_le_of_hit {Ω : Type*} (g : Time → Ω → ℝ)
    (τ : Ω → Time) (T : Time) (ω : Ω) {u : Time}
    (hτ : τ ω ≤ u) (hT : u ≤ T) (hu : g u ω ≤ 0) :
    huaPickrellMarginExitAfter g τ T ω ≤ u :=
  csInf_le (bddBelow_huaPickrellMarginExitSet g τ T ω) (Or.inl ⟨hτ, hT, hu⟩)

theorem huaPickrellMarginExitAfter_pos_before {Ω : Type*} (g : Time → Ω → ℝ)
    (τ : Ω → Time) (T : Time) (ω : Ω) {u : Time}
    (hτ : τ ω ≤ u) (hu : u < huaPickrellMarginExitAfter g τ T ω) : 0 < g u ω :=
  lt_of_not_ge fun h => hu.not_ge (huaPickrellMarginExitAfter_le_of_hit g τ T ω hτ
    (hu.le.trans (huaPickrellMarginExitAfter_le_cap g τ T ω)) h)

theorem huaPickrellMarginExitAfter_hit {Ω : Type*} (g : Time → Ω → ℝ)
    (τ : Ω → Time) (T : Time) (ω : Ω) (hc : Continuous (fun t => g t ω))
    (h : huaPickrellMarginExitAfter g τ T ω < T) :
    τ ω ≤ huaPickrellMarginExitAfter g τ T ω ∧
      g (huaPickrellMarginExitAfter g τ T ω) ω ≤ 0 := by
  have hcl : IsClosed ({r : Time | τ ω ≤ r ∧ r ≤ T ∧ g r ω ≤ 0} ∪ {T}) :=
    (isClosed_Ici.inter (isClosed_Iic.inter (isClosed_le hc continuous_const))).union isClosed_singleton
  have hm := hcl.csInf_mem ⟨T, Or.inr (mem_singleton T)⟩
    (bddBelow_huaPickrellMarginExitSet g τ T ω)
  rcases hm with hm | hm
  · exact ⟨hm.1, hm.2.2⟩
  · exact False.elim (h.ne (mem_singleton_iff.mp hm))

theorem huaPickrellMarginExitAfter_le_iff {Ω : Type*} (g : Time → Ω → ℝ)
    (τ : Ω → Time) (T : Time) (ω : Ω) (hc : Continuous (fun t => g t ω))
    {t : Time} (ht : t < T) :
    huaPickrellMarginExitAfter g τ T ω ≤ t ↔ ∃ u ∈ Icc (τ ω) t, g u ω ≤ 0 := by
  constructor
  · intro h
    have hm := huaPickrellMarginExitAfter_hit g τ T ω hc (h.trans_lt ht)
    exact ⟨_, ⟨hm.1, h⟩, hm.2⟩
  · rintro ⟨u, hu, hg⟩
    exact (huaPickrellMarginExitAfter_le_of_hit g τ T ω hu.1 (hu.2.trans ht.le) hg).trans hu.2

theorem huaPickrellMarginExitAfter_gt_start {Ω : Type*} (g : Time → Ω → ℝ)
    (τ : Ω → Time) (T : Time) (ω : Ω) (hc : Continuous (fun t => g t ω))
    (hτ : τ ω < T) (hpos : 0 < g (τ ω) ω) :
    τ ω < huaPickrellMarginExitAfter g τ T ω := by
  apply lt_of_le_of_ne (le_huaPickrellMarginExitAfter g τ T ω hτ.le)
  intro he
  have h := (huaPickrellMarginExitAfter_hit g τ T ω hc (he ▸ hτ)).2
  exact hpos.not_ge (he.symm ▸ h)

/-- Closed-margin exit after a raw stopping time uses the raw filtration.
The test at a deterministic time (t) reads only the initial segment and
the start truncated at (t). No augmentation of the filtration is used. -/
theorem isStoppingTime_huaPickrellMarginExitAfter
    {Ω : Type*} {m : MeasurableSpace Ω} {F : Filtration Time m}
    (g : Time → Ω → ℝ) (ha : StronglyAdapted F g) (hc : ∀ ω, Continuous (fun t => g t ω))
    {τ : Ω → Time} (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop Time))) (T : Time) :
    IsStoppingTime F (fun ω => (huaPickrellMarginExitAfter g τ T ω : WithTop Time)) := by
  intro t
  by_cases ht : t < T
  · let K (ω : Ω) : Time := min (τ ω) t
    have hK : Measurable[F t] K := by
      have h := (hτ.min_const t).measurable_of_le (fun ω => min_le_right _ _)
      convert h.untopA using 1
      funext ω
      rw [← WithTop.coe_min]
      rfl
    let q (u : Time) (ω : Ω) : ℝ := max ((K ω : ℝ) - (u : ℝ)) (g (min u t) ω)
    have hqa : StronglyAdapted (Filtration.const Time (F t) (F.le t)) q := by
      intro u
      have h1 : Measurable[F t] (fun ω => ((K ω : Time) : ℝ) - (u : ℝ)) :=
        (NNReal.continuous_coe.measurable.comp hK).sub_const _
      have h2 := ((ha (min u t)).mono (F.mono (min_le_right _ _))).measurable
      exact (h1.max h2).stronglyMeasurable
    have hqc (ω : Ω) : Continuous (fun u => q u ω) :=
      (continuous_const.sub NNReal.continuous_coe).max ((hc ω).comp (continuous_id.min continuous_const))
    have hdet : MeasurableSet[F t] (closedPrefixEvent q t) :=
      closedPrefixEvent_measurable (Filtration.const Time (F t) (F.le t)) q hqa t
    have hEq : {ω | (huaPickrellMarginExitAfter g τ T ω : WithTop Time) ≤ t} =
        {ω | (τ ω : WithTop Time) ≤ t} ∩ closedPrefixEvent q t := by
      ext ω
      simp only [mem_ofPred_eq, WithTop.coe_le_coe, mem_inter_iff,
        huaPickrellMarginExitAfter_le_iff g τ T ω (hc ω) ht, closedPrefixEvent_iff q t ω (hqc ω)]
      constructor
      · rintro ⟨u, hu, hgu⟩
        have hτt := hu.1.trans hu.2
        refine ⟨hτt, u, hu.2, ?_⟩
        simp only [q, K, min_eq_left hτt, min_eq_left hu.2, max_le_iff, sub_nonpos]
        exact ⟨by exact_mod_cast hu.1, hgu⟩
      · rintro ⟨hτt, u, hut, hgu⟩
        simp only [q, K, min_eq_left hτt, min_eq_left hut, max_le_iff, sub_nonpos] at hgu
        exact ⟨u, ⟨by exact_mod_cast hgu.1, hut⟩, hgu.2⟩
    rw [hEq]
    exact (hτ.measurableSet_le t).inter hdet
  · have hEq : {ω | (huaPickrellMarginExitAfter g τ T ω : WithTop Time) ≤ t} = univ :=
      eq_univ_of_forall fun ω => WithTop.coe_le_coe.mpr
        ((huaPickrellMarginExitAfter_le_cap g τ T ω).trans (le_of_not_gt ht))
    rw [hEq]
    exact MeasurableSet.univ

/-- A countable contour choice made at the start can be frozen until its
own exit. The resulting clock is again a raw stopping time. -/
theorem isStoppingTime_huaPickrellSelectedMarginExitAfter
    {Ω I : Type*} {m : MeasurableSpace Ω} {F : Filtration Time m}
    [Countable I] [MeasurableSpace I] [MeasurableSingletonClass I]
    (g : I → Time → Ω → ℝ) (ha : ∀ i, StronglyAdapted F (g i))
    (hc : ∀ i ω, Continuous (fun t => g i t ω))
    {τ : Ω → Time} (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop Time)))
    (J : Ω → I) (hJ : Measurable[hτ.measurableSpace] J) (T : Time) :
    IsStoppingTime F (fun ω => (huaPickrellMarginExitAfter (g (J ω)) τ T ω : WithTop Time)) := by
  intro t
  by_cases ht : t < T
  · have hEq : {ω | (huaPickrellMarginExitAfter (g (J ω)) τ T ω : WithTop Time) ≤ t} =
        ⋃ i : I, (J ⁻¹' {i} ∩ {ω | (τ ω : WithTop Time) ≤ t}) ∩
          {ω | (huaPickrellMarginExitAfter (g i) τ T ω : WithTop Time) ≤ t} := by
      ext ω
      simp only [mem_ofPred_eq, WithTop.coe_le_coe, mem_iUnion, mem_inter_iff, mem_preimage,
        mem_singleton_iff]
      constructor
      · intro h
        obtain ⟨s, hs, _⟩ := (huaPickrellMarginExitAfter_le_iff (g (J ω)) τ T ω (hc _ _) ht).mp h
        exact ⟨J ω, ⟨rfl, hs.1.trans hs.2⟩, h⟩
      · rintro ⟨i, ⟨he, _⟩, h⟩
        rwa [he]
    rw [hEq]
    apply MeasurableSet.iUnion
    intro i
    have hj : MeasurableSet[hτ.measurableSpace] (J ⁻¹' {i}) :=
      hJ (measurableSet_singleton i)
    rw [IsStoppingTime.measurableSet] at hj
    exact (hj.2 t).inter
      ((isStoppingTime_huaPickrellMarginExitAfter (g i) (ha i) (hc i) hτ T).measurableSet_le t)
  · have hEq : {ω | (huaPickrellMarginExitAfter (g (J ω)) τ T ω : WithTop Time) ≤ t} = univ :=
      eq_univ_of_forall fun ω => WithTop.coe_le_coe.mpr
        ((huaPickrellMarginExitAfter_le_cap (g (J ω)) τ T ω).trans (le_of_not_gt ht))
    rw [hEq]
    exact MeasurableSet.univ

end GLNSpde
