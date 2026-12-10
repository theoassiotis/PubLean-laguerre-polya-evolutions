module

public import InterlacingDiffusions.Reflection.TwoWallExistence
public import InterlacingDiffusions.Reflection.Concatenation
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! Constructive finite-prefix existence by a uniform finite partition.
Only strictly separated compact prefixes are considered. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped NNReal ENNReal Topology

namespace InterlacingDiffusions.Reflection

def restartAt (f : C(ℝ≥0, ℝ)) (a : ℝ≥0) (x : ℝ) : C(ℝ≥0, ℝ) where
  toFun s := f (a + s) - f a + x
  continuous_toFun := ((f.continuous.comp (continuous_const.add continuous_id)).sub
    continuous_const).add continuous_const

@[simp] theorem restartAt_zero (f : C(ℝ≥0, ℝ)) (a : ℝ≥0) (x : ℝ) :
    restartAt f a x 0 = x := by simp [restartAt]

theorem glue_stopped_restart_eq (f : C(ℝ≥0, ℝ)) (a d : ℝ≥0) (x : ℝ) :
    glueContinuous (stoppedContinuous f a) (stoppedContinuous (restartAt f a x) d) a =
      stoppedContinuous f (a + d) := by
  ext t
  change f (min (min t a) a) + (f (a + min (t - a) d) - f a + x) -
    (f (a + min 0 d) - f a + x) = f (min t (a + d))
  simp only [min_assoc, min_self, zero_min, add_zero]
  by_cases hta : t ≤ a
  · have htad : t ≤ a + d := hta.trans (le_add_of_nonneg_right (show 0 ≤ d from zero_le))
    rw [min_eq_left hta, tsub_eq_zero_of_le hta, zero_min, add_zero, min_eq_left htad]
    ring
  · have hat : a ≤ t := le_of_not_ge hta
    rw [min_eq_right hat]
    have hid : a + min (t - a) d = min t (a + d) := by
      by_cases htd : t ≤ a + d
      · rw [min_eq_left (tsub_le_iff_left.mpr htd), min_eq_left htd,
          add_tsub_cancel_of_le hat]
      · have had : a + d ≤ t := le_of_not_ge htd
        rw [min_eq_right ((le_tsub_iff_left hat).mpr had), min_eq_right had]
    rw [hid]
    ring

/-- Finite induction over an explicitly controlled mesh. -/
theorem exists_twoWallSolution_uniform_mesh (z l r : C(ℝ≥0, ℝ))
    (N : ℕ) (d : ℝ≥0) {δ : ℝ} (hδ : 0 ≤ δ)
    (hinitL : l 0 ≤ z 0) (hinitU : z 0 ≤ r 0)
    (hwidth : ∀ a, a ≤ (N : ℝ≥0) * d → 4 * δ ≤ r a - l a)
    (hosc : ∀ a, a + d ≤ (N : ℝ≥0) * d → ∀ s, s ≤ d →
      |z (a + s) - z a| ≤ δ ∧ |l (a + s) - l a| ≤ δ ∧ |r (a + s) - r a| ≤ δ) :
    Nonempty (TwoWallSolution (stoppedContinuous z ((N : ℝ≥0) * d))
      (stoppedContinuous l ((N : ℝ≥0) * d))
      (stoppedContinuous r ((N : ℝ≥0) * d))) := by
  have hsol : ∀ m : ℕ, m ≤ N → Nonempty (TwoWallSolution
      (stoppedContinuous z ((m : ℝ≥0) * d)) (stoppedContinuous l ((m : ℝ≥0) * d))
      (stoppedContinuous r ((m : ℝ≥0) * d))) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Nat.cast_zero, zero_mul]
      apply exists_stopped_twoWallSolution_of_small_oscillation z l r 0 (δ := 0)
        (by norm_num) (by linarith) hinitL hinitU
      all_goals intro t ht; have he : t = 0 := le_antisymm ht zero_le; subst t; simp
    | succ m ih =>
      intro hm
      obtain ⟨S⟩ := ih (Nat.le_of_succ_le hm)
      let a : ℝ≥0 := (m : ℝ≥0) * d
      let x : ℝ := S.path a
      have ha : a + d ≤ (N : ℝ≥0) * d := by
        have hc : ((m + 1 : ℕ) : ℝ≥0) ≤ (N : ℝ≥0) := by exact_mod_cast hm
        have hd := mul_le_mul_of_nonneg_right hc (show 0 ≤ d from zero_le)
        simpa [a, Nat.cast_add, add_mul] using hd
      have hwa : 4 * δ ≤ r a - l a := hwidth a
        ((le_add_of_nonneg_right (show 0 ≤ d from zero_le)).trans ha)
      have hL : l a ≤ x := by have h := S.lower_bound a; simpa [a, x] using h
      have hU : x ≤ r a := by have h := S.upper_bound a; simpa [a, x] using h
      obtain ⟨R⟩ := exists_stopped_twoWallSolution_of_small_oscillation
        (restartAt z a x) (restartAt l a (l a)) (restartAt r a (r a)) d hδ
        (by simpa using hwa) (by simpa using hL) (by simpa using hU)
        (fun s hs => by
          have h := (hosc a ha s hs).1
          simpa [restartAt] using h)
        (fun s hs => by
          have h := (hosc a ha s hs).2.1
          simpa [restartAt] using h)
        (fun s hs => by
          have h := (hosc a ha s hs).2.2
          simpa [restartAt] using h)
      have hp : S.path a = R.path 0 := by rw [R.path_zero]; simp [x]
      have hl : stoppedContinuous l a a = stoppedContinuous (restartAt l a (l a)) d 0 := by simp
      have hr : stoppedContinuous r a a = stoppedContinuous (restartAt r a (r a)) d 0 := by simp
      have htime : ((m + 1 : ℕ) : ℝ≥0) * d = a + d := by
        simp [a, Nat.cast_add, add_mul]
      rw [htime]
      exact ⟨(S.concatenate R a hp hl hr).reframe
        (glue_stopped_restart_eq z a d x) (glue_stopped_restart_eq l a d (l a))
        (glue_stopped_restart_eq r a d (r a))⟩
  exact hsol N le_rfl

theorem uniform_increment_control (f : C(ℝ≥0, ℝ)) (T : ℝ≥0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a s : ℝ≥0, a + s ≤ T → (s : ℝ) < ε →
      |f (a + s) - f a| ≤ δ := by
  have hu : UniformContinuousOn f (Icc 0 T) :=
    isCompact_Icc.uniformContinuousOn_of_continuous f.continuous.continuousOn
  obtain ⟨ε, hε, hcontrol⟩ := Metric.uniformContinuousOn_iff.mp hu δ hδ
  refine ⟨ε, hε, ?_⟩
  intro a s has hs
  have ha : a ≤ T := (le_add_of_nonneg_right (show 0 ≤ s from zero_le)).trans has
  have hd : dist (a + s) a = (s : ℝ) := by
    rw [NNReal.dist_eq]
    have he : (↑(a + s) : ℝ) - a = s := by push_cast; ring
    rw [he, abs_of_nonneg s.coe_nonneg]
  have h := hcontrol (a + s) ⟨zero_le, has⟩ a ⟨zero_le, ha⟩ (by simpa only [hd] using hs)
  simpa only [Real.dist_eq] using h.le

/-- Actual two-wall existence on any compact strictly separated prefix.
The walls need only be strictly separated through the supplied endpoint T. -/
theorem exists_twoWallSolution_on_prefix (z l r : C(ℝ≥0, ℝ)) (T : ℝ≥0)
    (hsep : ∀ t, t ≤ T → l t < r t)
    (hinitL : l 0 ≤ z 0) (hinitU : z 0 ≤ r 0) :
    Nonempty (TwoWallSolution (stoppedContinuous z T)
      (stoppedContinuous l T) (stoppedContinuous r T)) := by
  obtain ⟨a₀, ha₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (show (0 : ℝ≥0) ≤ T from zero_le))
    (r.continuous.sub l.continuous).continuousOn
  let δ : ℝ := (r a₀ - l a₀) / 8
  have hδ : 0 < δ := div_pos (sub_pos.mpr (hsep a₀ ha₀.2)) (by norm_num)
  have hwidth : ∀ a, a ≤ T → 4 * δ ≤ r a - l a := by
    intro a ha
    have hm := hmin (show a ∈ Icc 0 T from ⟨zero_le, ha⟩)
    change r a₀ - l a₀ ≤ r a - l a at hm
    have hp := sub_pos.mpr (hsep a₀ ha₀.2)
    dsimp [δ]
    linarith
  obtain ⟨εz, hεz, hoscZ⟩ := uniform_increment_control z T hδ
  obtain ⟨εl, hεl, hoscL⟩ := uniform_increment_control l T hδ
  obtain ⟨εr, hεr, hoscR⟩ := uniform_increment_control r T hδ
  let ε : ℝ := min εz (min εl εr)
  have hε : 0 < ε := lt_min hεz (lt_min hεl hεr)
  obtain ⟨n, hn⟩ := exists_nat_gt ((T : ℝ) / ε)
  let N : ℕ := n + 1
  let d : ℝ≥0 := T / (N : ℝ≥0)
  have hN : 0 < (N : ℝ≥0) := by dsimp [N]; exact_mod_cast Nat.succ_pos n
  have hNd : (N : ℝ≥0) * d = T := by
    dsimp [d]
    simpa only [mul_comm] using div_mul_cancel₀ T hN.ne'
  have hdε : (d : ℝ) < ε := by
    have hNr : 0 < (N : ℝ) := by dsimp [N]; exact_mod_cast Nat.succ_pos n
    have hnN : (T : ℝ) / ε < (N : ℝ) := hn.trans_le (by
      dsimp [N]
      exact_mod_cast Nat.le_succ n)
    have hh := (div_lt_iff₀ hε).mp hnN
    have hd : (d : ℝ) = (T : ℝ) / (N : ℝ) := by simp [d]
    rw [hd, div_lt_iff₀ hNr]
    simpa only [mul_comm] using hh
  have hsol := exists_twoWallSolution_uniform_mesh z l r N d hδ.le hinitL hinitU
    (fun a ha => hwidth a (by simpa only [hNd] using ha))
    (fun a ha s hs => by
      have haT : a + d ≤ T := by simpa only [hNd] using ha
      have has : a + s ≤ T := by
        calc
          a + s ≤ a + d := by gcongr
          _ ≤ T := haT
      have hsR : (s : ℝ) ≤ (d : ℝ) := by exact_mod_cast hs
      have hse : (s : ℝ) < ε := hsR.trans_lt hdε
      refine ⟨hoscZ a s has (hse.trans_le (min_le_left _ _)),
        hoscL a s has (hse.trans_le ((min_le_right _ _).trans (min_le_left _ _))),
        hoscR a s has (hse.trans_le ((min_le_right _ _).trans (min_le_right _ _)))⟩)
  simpa only [hNd] using hsol

end InterlacingDiffusions.Reflection
