import ISDE.Intertwiners.PathExitTimes

/-! A deterministic modulus bound by successive closed exits of a
continuous observable. Two successive exits must be close if a path has a
large oscillation and the prescribed number of exits has not occurred. -/

open Set TopologicalSpace
open scoped NNReal Topology

namespace ISDE

variable {E : Type*} [TopologicalSpace E]

/-- Pairs at distance at most `δ` in the time interval `[0,T]` that exhibit
an observable change larger than `ε`. -/
def pathOscillationEvent (g : C(E, ℝ)) (T δ : Time) (ε : ℝ) : Set (Path E) :=
  {p | ∃ s t : Time, s ≤ t ∧ t ≤ T ∧ t-s ≤ δ ∧ ε < ‖g (p t) - g (p s)‖}

theorem isClosed_compl_pathOscillationEvent (g : C(E, ℝ)) (T δ : Time) (ε : ℝ) :
    IsClosed (pathOscillationEvent g T δ ε)ᶜ := by
  have he : (pathOscillationEvent g T δ ε)ᶜ =
      ⋂ (s : Time), ⋂ (t : Time), ⋂ (_h : s ≤ t), ⋂ (_h : t ≤ T), ⋂ (_h : t-s ≤ δ),
        {p : Path E | ‖g (p t)-g (p s)‖ ≤ ε} := by
    ext p
    simp [pathOscillationEvent, not_lt]
  rw [he]
  exact isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le
      (((g.continuous.comp (continuous_id.eval continuous_const)).sub
        (g.continuous.comp (continuous_id.eval continuous_const))).norm) continuous_const

/-- The `j`-th exit starts before `T` and the next exit follows within `δ`. -/
def pathShortExitEvent (g : C(E, ℝ)) (ε : ℝ) (T C δ : Time) (j : ℕ) : Set (Path E) :=
  {p | pathTestExitTimes g ε C j p ≤ T ∧
    pathTestExitTimes g ε C (j+1) p - pathTestExitTimes g ε C j p ≤ δ}

variable [MeasurableSpace E] [BorelSpace E] [MetrizableSpace E] [SecondCountableTopology E]

theorem pathOscillationEvent_subset_exitEvents (g : C(E, ℝ)) {ε : ℝ} (hε : 0 < ε)
    (T C δ : Time) (N : ℕ) : pathOscillationEvent g T δ (3*ε) ⊆
      {p | pathTestExitTimes g ε C N p ≤ T} ∪ ⋃ j ∈ Finset.range N, pathShortExitEvent g ε T C δ j := by
  classical
  rintro p ⟨s,t,hst,htT,hδ,hOsc⟩
  let u (j : ℕ) := pathTestExitTimes g ε C j p
  by_cases hN : u N ≤ T
  · exact Or.inl hN
  let h := show ∃ j, s < u j from ⟨N,hst.trans_lt (htT.trans_lt (lt_of_not_ge hN))⟩
  have hs₀ : Nat.find h ≠ 0 := by
    intro he
    have hs := Nat.find_spec h
    rw [he] at hs
    exact (not_lt_of_ge (show u 0 ≤ s from zero_le)) hs
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hs₀
  have hm : Monotone u := monotone_pathTestExitTimes g hε C p
  have hs₁ : s < u (j+1) := by simpa only [hj] using Nat.find_spec h
  have hs₂ : u j ≤ s := le_of_not_gt (Nat.find_min h (by omega))
  have hsC : ‖g (p s) - g (p (u j))‖ < ε := norm_before_pathTestExitTime g ε C _ p hs₂ hs₁
  have hsC' : ‖g (p (u j)) - g (p s)‖ < ε := by rwa [norm_sub_rev]
  by_cases ht₁ : t < u (j+1)
  · have htC : ‖g (p t) - g (p (u j))‖ < ε :=
      norm_before_pathTestExitTime g ε C _ p (hs₂.trans hst) ht₁
    have hTri := norm_sub_le_norm_sub_add_norm_sub (g (p t)) (g (p (u j))) (g (p s))
    exfalso
    linarith
  by_cases ht₂ : t < u (j+2)
  · have hjump : ‖g (p (u (j+1))) - g (p (u j))‖ ≤ ε :=
      norm_through_pathTestExitTime g hε.le C _ p (hm (Nat.le_succ j)) le_rfl
    have htC : ‖g (p t) - g (p (u (j+1)))‖ < ε :=
      norm_before_pathTestExitTime g ε C _ p (le_of_not_gt ht₁) ht₂
    have hTri₁ := norm_sub_le_norm_sub_add_norm_sub (g (p t)) (g (p (u (j+1)))) (g (p s))
    have hTri₂ := norm_sub_le_norm_sub_add_norm_sub (g (p (u (j+1)))) (g (p (u j))) (g (p s))
    exfalso
    linarith
  · have hjN : j+1 < N := by
      by_contra! hjN
      exact hN ((hm hjN).trans ((le_of_not_gt ht₁).trans htT))
    have hdelay : u (j+2) - u (j+1) ≤ δ :=
      (tsub_le_tsub (le_of_not_gt ht₂) hs₁.le).trans hδ
    exact Or.inr (mem_iUnion₂.mpr ⟨j+1,Finset.mem_range.mpr hjN,(le_of_not_gt ht₁).trans htT,hdelay⟩)

end ISDE
