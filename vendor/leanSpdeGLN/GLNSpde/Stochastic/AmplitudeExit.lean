module

public import GLNSpde.Draft.Processes
public import LaguerreEvolution.Internal.BoundedClosedExitTime
import Mathlib.Topology.ContinuousMap.Compact

/-! Stopping continuous paths on first hitting an amplitude, with a
deterministic time cap. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open LaguerreGeneral.Internal

namespace GLNSpde

open Draft

/-- First hit of norm at least `n`, capped at time `n`. -/
noncomputable def amplitudeExit (p : Path ℝ) (n : ℕ) : Time :=
  boundedClosedExitTime (fun t (_ : Unit) => (n : ℝ) - ‖p t‖) n ()

theorem amplitudeExit_le (p : Path ℝ) (n : ℕ) : amplitudeExit p n ≤ (n : Time) :=
  boundedClosedExitTime_le _ _ _

theorem amplitudeExit_before (p : Path ℝ) (n : ℕ) {t : Time} (ht : t < amplitudeExit p n) :
    ‖p t‖ < (n : ℝ) :=
  sub_pos.mp (boundedClosedExitTime_before _ _ _ _ ht)

private theorem amplitudeExit_touch (p : Path ℝ) (n : ℕ)
    (h : amplitudeExit p n < (n : Time)) :
    (n : ℝ) ≤ ‖p (amplitudeExit p n)‖ :=
  sub_nonpos.mp (boundedClosedExitTime_touch (fun t (_ : Unit) => (n : ℝ) - ‖p t‖)
    n () (continuous_const.sub p.continuous.norm) h)

private theorem amplitudeExit_le_of_hit (p : Path ℝ) {n : ℕ} {s : Time}
    (hs : s ≤ (n : Time)) (hp : (n : ℝ) ≤ ‖p s‖) : amplitudeExit p n ≤ s := by
  unfold amplitudeExit boundedClosedExitTime
  exact csInf_le (OrderBot.bddBelow _) (Or.inl ⟨hs, sub_nonpos.mpr hp⟩)

private theorem amplitudeExit_le_iff {n : ℕ} {t : Time} (ht : t < (n : Time)) (p : Path ℝ) :
    amplitudeExit p n ≤ t ↔ ∃ s : Time, s ≤ t ∧ (n : ℝ) ≤ ‖p s‖ := by
  constructor
  · intro h
    exact ⟨amplitudeExit p n, h, amplitudeExit_touch p n (h.trans_lt ht)⟩
  · rintro ⟨s, hs, hp⟩
    exact (amplitudeExit_le_of_hit p (hs.trans ht.le) hp).trans hs

/-- The bound also holds at positive exit times by continuity. -/
theorem amplitudeExit_through (p : Path ℝ) (n : ℕ) (hpos : 0 < amplitudeExit p n)
    {s : Time} (hs : s ≤ amplitudeExit p n) : ‖p s‖ ≤ (n : ℝ) := by
  have hc : IsClosed {s : Time | ‖p s‖ ≤ (n : ℝ)} :=
    isClosed_le p.continuous.norm continuous_const
  have hsub : Iio (amplitudeExit p n) ⊆ {s : Time | ‖p s‖ ≤ (n : ℝ)} :=
    fun _ h => (amplitudeExit_before p n h).le
  have hcl := hc.closure_subset_iff.mpr hsub
  apply hcl
  rw [closure_Iio' (show (Iio (amplitudeExit p n)).Nonempty from ⟨0, hpos⟩)]
  exact hs

theorem amplitudeExit_mono (p : Path ℝ) : Monotone (amplitudeExit p) := by
  intro n m hnm
  by_cases h : amplitudeExit p m < (n : Time)
  · have hn : (n : Time) ≤ (m : Time) := by exact_mod_cast hnm
    exact amplitudeExit_le_of_hit p h.le
      ((Nat.cast_le.mpr hnm).trans (amplitudeExit_touch p m (h.trans_le hn)))
  · exact (amplitudeExit_le p n).trans (le_of_not_gt h)

/-- The exit times eventually exceed every fixed continuous-path horizon. -/
theorem amplitudeExit_eventually_ge (p : Path ℝ) (T : Time) :
    ∀ᶠ n : ℕ in atTop, T ≤ amplitudeExit p n := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : Time)) (b := T)).exists_bound_of_continuousOn
    p.continuous.continuousOn
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (max C (T : ℝ))
  refine eventually_atTop.mpr ⟨n₀, fun n hn => ?_⟩
  by_contra! h
  have hn' : (T : ℝ) < (n : ℝ) :=
    ((le_max_right C (T : ℝ)).trans_lt hn₀).trans_le (Nat.cast_le.mpr hn)
  have ht : T < (n : Time) := by exact_mod_cast hn'
  have hh := amplitudeExit_touch p n (h.trans ht)
  have hbd := hC (amplitudeExit p n) ⟨bot_le, h.le⟩
  exact (not_lt_of_ge (hh.trans hbd)) (((le_max_left C (T : ℝ)).trans_lt hn₀).trans_le
    (Nat.cast_le.mpr hn))

/-- The compact-prefix supremum establishes the stopping-time property in
the original filtration. -/
theorem isStoppingTime_amplitudeExit {Ω : Type} {mΩ : MeasurableSpace Ω}
    {F : Filtration Time mΩ} (Y : Ω → Path ℝ)
    (hY : ∀ t, Measurable[F t] (fun ω => Y ω t)) (n : ℕ) :
    IsStoppingTime F (fun ω => (amplitudeExit (Y ω) n : WithTop Time)) := by
  intro t
  by_cases ht : t < (n : Time)
  · let K := Icc (0 : Time) t
    let : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
    let : Nonempty K := ⟨⟨t, bot_le, le_rfl⟩⟩
    let R : Ω → C(K, ℝ) := fun ω => (Y ω).comp ⟨Subtype.val, continuous_subtype_val⟩
    have hR : Measurable[F t] R := by
      rw [measurable_iff_comap_le, BorelSpace.measurable_eq (α := C(K, ℝ)),
        ContinuousMap.borel_eq_iSup_comap_eval, MeasurableSpace.comap_iSup]
      apply iSup_le
      intro s
      rw [MeasurableSpace.comap_comp]
      exact ((hY s.1).mono (F.mono s.2.2) le_rfl).comap_le
    have he : {ω | (amplitudeExit (Y ω) n : WithTop Time) ≤ t} =
        {ω | (n : ℝ) ≤ ‖R ω‖} := by
      ext ω
      simp only [Set.mem_ofPred_eq, WithTop.coe_le_coe, amplitudeExit_le_iff ht]
      rw [← not_lt, (R ω).norm_lt_iff_of_nonempty]
      push Not
      exact ⟨fun ⟨s, hs, h⟩ => ⟨⟨s, bot_le, hs⟩, h⟩,
        fun ⟨s, hs⟩ => ⟨s.1, s.2.2, hs⟩⟩
    rw [he]
    let : MeasurableSpace Ω := F t
    exact measurableSet_le measurable_const hR.norm
  · have he : {ω | (amplitudeExit (Y ω) n : WithTop Time) ≤ t} = univ :=
      eq_univ_of_forall fun ω => WithTop.coe_le_coe.mpr
        ((amplitudeExit_le (Y ω) n).trans (le_of_not_gt ht))
    rw [he]
    exact MeasurableSet.univ

end GLNSpde
