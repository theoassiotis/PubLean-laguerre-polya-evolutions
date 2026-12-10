module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftMovingWalls
public import InterlacingDiffusions.Stochastic.YamadaWatanabeLifetime

/-! The literal uncapped wall lifetime restarts on its surviving prefix,
including trajectories with infinite lifetime. -/

@[expose] public section
noncomputable section

open Set
open scoped NNReal Topology
open InterlacingDiffusions.Reflection

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- Translation by a time preceding the first hit preserves the infimum
of the literal hit set after subtracting the rebase time. This includes
the empty hit set and does not use attainment of the infimum. -/
theorem firstHitInf_timeShift (A : Set ℝ≥0) (s : ℝ≥0)
    (hs : (s : WithTop ℝ≥0) ≤ sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' A)) :
    (s : WithTop ℝ≥0) +
        sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' ((fun t : ℝ≥0 => s+t) ⁻¹' A)) =
      sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' A) := by
  let τ := sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' A)
  let ρ := sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' ((fun t : ℝ≥0 => s+t) ⁻¹' A))
  change (s : WithTop ℝ≥0) + ρ = τ
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨t,ht,rfl⟩
    have hτt : τ ≤ (t : WithTop ℝ≥0) := sInf_le ⟨t,ht,rfl⟩
    have hst : s ≤ t := WithTop.coe_le_coe.mp (hs.trans hτt)
    have hhit : s+(t-s) ∈ A := by rwa [add_tsub_cancel_of_le hst]
    calc
      _ ≤ (s : WithTop ℝ≥0) + (↑(t-s) : WithTop ℝ≥0) :=
        add_le_add_right (show ρ ≤ (↑(t-s) : WithTop ℝ≥0) from sInf_le ⟨t-s,hhit,rfl⟩) _
      _ = _ := by rw [← WithTop.coe_add,add_tsub_cancel_of_le hst]
  · by_cases htop : τ = ⊤
    · have hA : A = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro t ht
        have h := (show τ ≤ (t : WithTop ℝ≥0) from sInf_le ⟨t,ht,rfl⟩)
        rw [htop] at h
        exact WithTop.coe_ne_top (top_le_iff.mp h)
      simp only [ρ,hA,preimage_empty,image_empty,WithTop.sInf_empty,WithTop.add_top,le_top]
    · obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp htop
      have hst : s ≤ t := WithTop.coe_le_coe.mp (hs.trans_eq ht.symm)
      have hρ : (↑(t-s) : WithTop ℝ≥0) ≤ ρ := by
        apply le_sInf
        rintro _ ⟨u,hu,rfl⟩
        apply WithTop.coe_le_coe.mpr
        have hτu : τ ≤ (↑(s+u) : WithTop ℝ≥0) := sInf_le ⟨s+u,hu,rfl⟩
        exact tsub_le_iff_right.mpr (by
          rw [← ht, WithTop.coe_le_coe, add_comm] at hτu
          exact hτu)
      calc
        τ = (s : WithTop ℝ≥0) + (↑(t-s) : WithTop ℝ≥0) := by
          rw [← WithTop.coe_add,add_tsub_cancel_of_le hst,ht]
        _ ≤ _ := add_le_add_right hρ _

/-- The exact true collapse lifetime of two moving walls rebases at a
valid restarting time. Both clocks may be infinite. -/
theorem reflectedWallCollapse_stoppingShift {Ω : Type*}
    (l u : Ω → C(ℝ≥0,ℝ)) (r : Ω → ℝ≥0) (ω : Ω)
    (hs : (r ω : WithTop ℝ≥0) ≤ reflectedWallCollapse l u ω) :
    (r ω : WithTop ℝ≥0) + reflectedWallCollapse
        (fun ω => restartContinuous (l ω) (r ω))
        (fun ω => restartContinuous (u ω) (r ω)) ω =
      reflectedWallCollapse l u ω :=
  firstHitInf_timeShift {t | u ω t ≤ l ω t} (r ω) hs

/-- Strict survival through a restart and further duration is exactly
survival under the actual shifted wall-collapse clock. -/
theorem reflectedWallCollapse_survives_stoppingShift_iff {Ω : Type*}
    (l u : Ω → C(ℝ≥0,ℝ)) (r : Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    ((r ω+t : ℝ≥0) : WithTop ℝ≥0) < reflectedWallCollapse l u ω ↔
      (r ω : WithTop ℝ≥0) < reflectedWallCollapse l u ω ∧
      (t : WithTop ℝ≥0) < reflectedWallCollapse
        (fun ω => restartContinuous (l ω) (r ω))
        (fun ω => restartContinuous (u ω) (r ω)) ω := by
  have hst : (r ω : WithTop ℝ≥0) ≤ (↑(r ω+t) : WithTop ℝ≥0) :=
    WithTop.coe_le_coe.mpr le_self_add
  have hcompare (hs : (r ω : WithTop ℝ≥0) ≤ reflectedWallCollapse l u ω) :
      ((r ω+t : ℝ≥0) : WithTop ℝ≥0) < reflectedWallCollapse l u ω ↔
      (t : WithTop ℝ≥0) < reflectedWallCollapse
        (fun ω => restartContinuous (l ω) (r ω))
        (fun ω => restartContinuous (u ω) (r ω)) ω := by
    rw [← reflectedWallCollapse_stoppingShift l u r ω hs]
    let ρ := reflectedWallCollapse
        (fun ω => restartContinuous (l ω) (r ω))
        (fun ω => restartContinuous (u ω) (r ω)) ω
    change ((r ω+t : ℝ≥0) : WithTop ℝ≥0) < (r ω : WithTop ℝ≥0) + ρ ↔ (t : WithTop ℝ≥0) < ρ
    by_cases htop : ρ = ⊤
    · rw [htop, WithTop.add_top]
      exact iff_of_true (WithTop.coe_lt_top _) (WithTop.coe_lt_top _)
    · obtain ⟨a,ha⟩ := WithTop.ne_top_iff_exists.mp htop
      rw [← ha, ← WithTop.coe_add, WithTop.coe_lt_coe, WithTop.coe_lt_coe, add_lt_add_iff_left]
  constructor
  · intro h
    have hs := hst.trans_lt h
    exact ⟨hs,(hcompare hs.le).mp h⟩
  · rintro ⟨hs,ht⟩
    exact (hcompare hs.le).mpr ht

end InterlacingDiffusions.Stochastic.ScalarStartLaw
