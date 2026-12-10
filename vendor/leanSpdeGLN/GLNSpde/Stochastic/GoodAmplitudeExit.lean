module

public import GLNSpde.Draft.Processes
public import LaguerreEvolution.Internal.BoundedClosedExitTime
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Real.Cardinality

/-! A first-hit localization is continuous in the compact-open path topology
at paths that avoid its level as a rational-window maximum. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open LaguerreGeneral.Internal

namespace GLNSpde

open Draft

/-- The supremum of the absolute value over the compact prefix ending at
the specified time. -/
noncomputable def prefixNorm (T : Time) (p : Path ℝ) : ℝ :=
  let K := Icc (0 : Time) T
  letI : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  ‖p.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(K, Time))‖

theorem continuous_prefixNorm (T : Time) : Continuous (prefixNorm T) := by
  unfold prefixNorm
  exact (ContinuousMap.continuous_precomp _).norm

theorem prefixNorm_lt_iff {T : Time} {p : Path ℝ} {a : ℝ} :
    prefixNorm T p < a ↔ ∀ s ≤ T, ‖p s‖ < a := by
  let K := Icc (0 : Time) T
  let : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let : Nonempty K := ⟨⟨0, le_rfl, bot_le⟩⟩
  unfold prefixNorm
  rw [ContinuousMap.norm_lt_iff_of_nonempty]
  exact ⟨fun h s hs => h ⟨s, bot_le, hs⟩, fun h s => h s.val s.property.2⟩

/-- First closed hit of the real level, capped at the given horizon. -/
noncomputable def boundedLevelExit (a : ℝ) (T : Time) (p : Path ℝ) : Time :=
  boundedClosedExitTime (fun t (_ : Unit) => a - ‖p t‖) T ()

theorem boundedLevelExit_le (a : ℝ) (T : Time) (p : Path ℝ) : boundedLevelExit a T p ≤ T :=
  boundedClosedExitTime_le _ _ _

theorem boundedLevelExit_before {a : ℝ} {T : Time} {p : Path ℝ} {r : Time}
    (hr : r < boundedLevelExit a T p) : ‖p r‖ < a :=
  sub_pos.mp (boundedClosedExitTime_before _ _ _ _ hr)

theorem boundedLevelExit_touch {a : ℝ} {T : Time} {p : Path ℝ}
    (h : boundedLevelExit a T p < T) : a ≤ ‖p (boundedLevelExit a T p)‖ :=
  sub_nonpos.mp (boundedClosedExitTime_touch (fun t (_ : Unit) => a - ‖p t‖)
    T () (continuous_const.sub p.continuous.norm) h)

private theorem boundedLevelExit_le_of_hit {a : ℝ} {T : Time} {p : Path ℝ} {s : Time}
    (hs : s ≤ T) (ha : a ≤ ‖p s‖) : boundedLevelExit a T p ≤ s := by
  unfold boundedLevelExit boundedClosedExitTime
  exact csInf_le (OrderBot.bddBelow _) (Or.inl ⟨hs, sub_nonpos.mpr ha⟩)

theorem boundedLevelExit_le_iff {a : ℝ} {T r : Time} {p : Path ℝ} (hr : r < T) :
    boundedLevelExit a T p ≤ r ↔ a ≤ prefixNorm r p := by
  have he : a ≤ prefixNorm r p ↔ ∃ s : Time, s ≤ r ∧ a ≤ ‖p s‖ := by
    rw [← not_lt, prefixNorm_lt_iff]
    push Not
    rfl
  rw [he]
  constructor
  · intro h
    exact ⟨_, h, boundedLevelExit_touch (h.trans_lt hr)⟩
  · rintro ⟨s, hs, ha⟩
    exact (boundedLevelExit_le_of_hit (hs.trans hr.le) ha).trans hs

theorem boundedLevelExit_mono {a b : ℝ} {T U : Time} (p : Path ℝ)
    (hab : a ≤ b) (hTU : T ≤ U) : boundedLevelExit a T p ≤ boundedLevelExit b U p := by
  by_cases h : boundedLevelExit b U p < T
  · exact boundedLevelExit_le_of_hit h.le (hab.trans (boundedLevelExit_touch (h.trans_le hTU)))
  · exact (boundedLevelExit_le _ _ _).trans (le_of_not_gt h)

theorem boundedLevelExit_through {a : ℝ} {T : Time} {p : Path ℝ}
    (h₀ : ‖p 0‖ ≤ a) {s : Time} (hs : s ≤ boundedLevelExit a T p) :
    ‖p s‖ ≤ a := by
  by_cases hpos : 0 < boundedLevelExit a T p
  · have hc : IsClosed {r : Time | ‖p r‖ ≤ a} :=
      isClosed_le p.continuous.norm continuous_const
    have hsub : Iio (boundedLevelExit a T p) ⊆ {r : Time | ‖p r‖ ≤ a} :=
      fun _ h => (boundedLevelExit_before h).le
    apply hc.closure_subset_iff.mpr hsub
    rw [closure_Iio' (show (Iio (boundedLevelExit a T p)).Nonempty from ⟨0, hpos⟩)]
    exact hs
  · have h := le_antisymm (hs.trans (le_of_not_gt hpos)) (bot_le : 0 ≤ s)
    simpa [h] using h₀

theorem isStoppingTime_boundedLevelExit {Ω : Type} {mΩ : MeasurableSpace Ω}
    {F : Filtration Time mΩ} (Y : Ω → Path ℝ)
    (hY : ∀ t, Measurable[F t] (fun ω => Y ω t)) (a : ℝ) (T : Time) :
    IsStoppingTime F (fun ω => (boundedLevelExit a T (Y ω) : WithTop Time)) := by
  intro t
  by_cases ht : t < T
  · let K := Icc (0 : Time) t
    let : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
    let R : Ω → C(K, ℝ) := fun ω => (Y ω).comp ⟨Subtype.val, continuous_subtype_val⟩
    have hR : Measurable[F t] R := by
      rw [measurable_iff_comap_le, BorelSpace.measurable_eq (α := C(K, ℝ)),
        ContinuousMap.borel_eq_iSup_comap_eval, MeasurableSpace.comap_iSup]
      apply iSup_le
      intro s
      rw [MeasurableSpace.comap_comp]
      exact ((hY s.val).mono (F.mono s.property.2) le_rfl).comap_le
    have he : {ω | (boundedLevelExit a T (Y ω) : WithTop Time) ≤ t} =
        {ω | a ≤ ‖R ω‖} := by
      ext ω
      simp only [Set.mem_ofPred_eq, WithTop.coe_le_coe, boundedLevelExit_le_iff ht]
      rfl
    rw [he]
    let : MeasurableSpace Ω := F t
    exact measurableSet_le measurable_const hR.norm
  · have he : {ω | (boundedLevelExit a T (Y ω) : WithTop Time) ≤ t} = univ :=
      eq_univ_of_forall fun ω =>
        WithTop.coe_le_coe.mpr ((boundedLevelExit_le a T (Y ω)).trans (le_of_not_gt ht))
    rw [he]
    exact MeasurableSet.univ

/-- Avoiding the countable family of prefix maxima makes the stopped-time
functional continuous at the given path. -/
theorem continuousAt_boundedLevelExit (a : ℝ) (T : Time) (p : Path ℝ)
    (hgood : ∀ r : ℚ, prefixNorm (r : ℝ).toNNReal p ≠ a) :
    ContinuousAt (boundedLevelExit a T) p := by
  apply tendsto_order.mpr
  constructor
  · intro r hr
    have hrT := hr.trans_le (boundedLevelExit_le a T p)
    have hp : prefixNorm r p < a := (prefixNorm_lt_iff).mpr fun u hu =>
      boundedLevelExit_before (hu.trans_lt hr)
    filter_upwards [(continuous_prefixNorm r).continuousAt.eventually_lt
      continuousAt_const hp] with q hq
    exact lt_of_not_ge fun h => (not_le_of_gt hq) ((boundedLevelExit_le_iff hrT).mp h)
  · intro r hr
    by_cases hTr : T < r
    · exact Eventually.of_forall fun q => (boundedLevelExit_le a T q).trans_lt hTr
    have hrT := le_of_not_gt hTr
    have hre : (boundedLevelExit a T p : ℝ) < (r : ℝ) := by exact_mod_cast hr
    obtain ⟨b, hl, hu⟩ := exists_rat_btwn hre
    have hb : 0 ≤ (b : ℝ) := (NNReal.coe_nonneg _).trans hl.le
    have hl' : boundedLevelExit a T p < (b : ℝ).toNNReal := by
      exact_mod_cast (by rwa [Real.coe_toNNReal _ hb] : (boundedLevelExit a T p : ℝ) < ((b : ℝ).toNNReal : ℝ))
    have hu' : (b : ℝ).toNNReal < r := by
      exact_mod_cast (by rwa [Real.coe_toNNReal _ hb] : ((b : ℝ).toNNReal : ℝ) < (r : ℝ))
    have hbT := hu'.trans_le hrT
    have hle := (boundedLevelExit_le_iff hbT).mp hl'.le
    have hp := lt_of_le_of_ne hle (Ne.symm (hgood b))
    filter_upwards [continuousAt_const.eventually_lt (continuous_prefixNorm (b : ℝ).toNNReal).continuousAt hp]
      with q hq
    exact ((boundedLevelExit_le_iff hbT).mpr hq.le).trans_lt hu'

/-- Every interval of positive length contains a level that is good at
almost every path for any given finite measure of continuous paths. -/
theorem exists_ae_goodLevel {Ω : Type} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] (Y : Ω → Path ℝ) (hY : Measurable Y) {a b : ℝ} (hab : a < b) :
    ∃ c ∈ Ioo a b, ∀ᵐ ω ∂μ, ∀ r : ℚ, prefixNorm (r : ℝ).toNNReal (Y ω) ≠ c := by
  let B (r : ℚ) := {c : ℝ | 0 < μ {ω | prefixNorm (r : ℝ).toNNReal (Y ω) = c}}
  have hB (r : ℚ) : (B r).Countable :=
    Measure.countable_meas_level_set_pos ((continuous_prefixNorm _).measurable.comp hY)
  have hbig : (⋃ r, B r).Countable := countable_iUnion hB
  have hn : ¬ Ioo a b ⊆ ⋃ r, B r := fun h =>
    hab.not_ge (Cardinal.Real.Ioo_countable_iff.1 (hbig.mono h))
  obtain ⟨c, hc, hcb⟩ := not_subset.mp hn
  refine ⟨c, hc, ae_all_iff.mpr fun r => ?_⟩
  have h' : c ∉ B r := fun hr => hcb (mem_iUnion_of_mem r hr)
  exact ae_iff.mpr (by simpa [B, pos_iff_ne_zero] using h')

end GLNSpde
