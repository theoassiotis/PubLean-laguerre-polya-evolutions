module

public import Mathlib.MeasureTheory.Measure.GiryMonad

/-! Exhaustion of a genuine killed restart identity at the measure level. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped ENNReal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- Countably increasing measurable survival events and nonnegative
integrands can be exhausted together. Both event properties may hold almost
everywhere under the original measure. -/
private theorem lintegral_restrict_eq_iSup_of_exhaustion
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A : ℕ → Set Ω) (D : Set Ω) (hA : ∀ n, MeasurableSet (A n)) (hD : MeasurableSet D)
    (hEvents : ∀ᵐ ω ∂P, (ω ∈ D ↔ ∃ n, ω ∈ A n) ∧ Monotone (fun n => ω ∈ A n))
    (f : ℕ → Ω → ℝ≥0∞) (g : Ω → ℝ≥0∞) (hf : ∀ n, Measurable (f n))
    (hmono : Monotone f) (hg : ∀ ω, g ω = ⨆ n, f n ω) :
    (∫⁻ ω in D, g ω ∂P) = ⨆ n, ∫⁻ ω in A n, f n ω ∂P := by
  let H (n : ℕ) : Ω → ℝ≥0∞ := (A n).indicator (f n)
  have hHm (n : ℕ) : Measurable (H n) := (hf n).indicator (hA n)
  have hHmono : ∀ n, ∀ᵐ ω ∂P, H n ω ≤ H n.succ ω := fun n => by
    filter_upwards [hEvents] with ω hω
    by_cases ha : ω ∈ A n
    · simpa only [H, indicator_of_mem ha, indicator_of_mem (hω.2 (Nat.le_succ n) ha)] using
        hmono (Nat.le_succ n) ω
    · simpa only [H, indicator_of_notMem ha] using (zero_le : 0 ≤ H n.succ ω)
  have hEq : D.indicator g =ᵐ[P] fun ω => ⨆ n, H n ω := by
    filter_upwards [hEvents] with ω hω
    by_cases hd : ω ∈ D
    · obtain ⟨i, hi⟩ := hω.1.mp hd
      rw [indicator_of_mem hd, hg]
      apply le_antisymm
      · apply iSup_le
        intro j
        refine (hmono (le_max_right i j) ω).trans ?_
        have hm := hω.2 (le_max_left i j) hi
        exact le_iSup_of_le (max i j) (by simp only [H, indicator_of_mem hm, le_refl])
      · apply iSup_le
        intro j
        exact ((indicator_le_self (A j) (f j)) ω).trans (le_iSup (fun n => f n ω) j)
    · rw [indicator_of_notMem hd]
      apply le_antisymm (zero_le)
      apply iSup_le
      intro j
      have hj : ω ∉ A j := fun h => hd (hω.1.mpr ⟨j,h⟩)
      simp only [H, indicator_of_notMem hj, le_refl]
  rw [← lintegral_indicator hD, lintegral_congr_ae hEq, lintegral_iSup_ae hHm hHmono]
  exact iSup_congr fun n => lintegral_indicator (hA n) (f n)

/-- A sequence of exact killed conditional laws on the same probability space
passes to the actual limiting survival events and limiting transition family.
Each stage uses the same evaluation maps on its own alive events. -/
theorem map_restrict_eq_bind_of_killed_exhaustion
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] (P : Measure Ω)
    (X Y : Ω → E) (hX : Measurable X) (hY : Measurable Y)
    (U V : ℕ → Set Ω) (Ulimit Vlimit : Set Ω)
    (hU : ∀ n, MeasurableSet (U n)) (hV : ∀ n, MeasurableSet (V n))
    (hUlimit : MeasurableSet Ulimit) (hVlimit : MeasurableSet Vlimit)
    (hUE : ∀ᵐ ω ∂P, (ω ∈ Ulimit ↔ ∃ n, ω ∈ U n) ∧ Monotone (fun n => ω ∈ U n))
    (hVE : ∀ᵐ ω ∂P, (ω ∈ Vlimit ↔ ∃ n, ω ∈ V n) ∧ Monotone (fun n => ω ∈ V n))
    (κ : ℕ → E → Measure E) (κlimit : E → Measure E)
    (hκ : ∀ n, Measurable (κ n)) (hκlimit : Measurable κlimit) (hmono : Monotone κ)
    (hlim : ∀ z S, MeasurableSet S → κlimit z S = ⨆ n, κ n z S)
    (hRestart : ∀ n, Measure.map Y (P.restrict (V n)) =
      (Measure.map X (P.restrict (U n))).bind (κ n)) :
    Measure.map Y (P.restrict Vlimit) = (Measure.map X (P.restrict Ulimit)).bind κlimit := by
  apply Measure.ext
  intro S hS
  let f : Ω → ℝ≥0∞ := (Y ⁻¹' S).indicator 1
  have hf : Measurable f := measurable_const.indicator (hY hS)
  have hLeft (D : Set Ω) : Measure.map Y (P.restrict D) S = ∫⁻ ω in D, f ω ∂P := by
    rw [Measure.map_apply hY hS, lintegral_indicator_one (hY hS)]
  have hRight (k : E → Measure E) (hk : Measurable k) (D : Set Ω) :
      ((Measure.map X (P.restrict D)).bind k) S = ∫⁻ ω in D, k (X ω) S ∂P := by
    rw [Measure.bind_apply hS hk.aemeasurable]
    exact lintegral_map (f := fun a => k a S) ((Measure.measurable_coe hS).comp hk) hX
  have hL : (∫⁻ ω in Vlimit, f ω ∂P) = ⨆ n, ∫⁻ ω in V n, f ω ∂P :=
    lintegral_restrict_eq_iSup_of_exhaustion P V Vlimit hV hVlimit hVE (fun _ => f) f
      (fun _ => hf) (fun _ _ _ => le_rfl) (fun _ => iSup_const.symm)
  have hR : (∫⁻ ω in Ulimit, κlimit (X ω) S ∂P) = ⨆ n, ∫⁻ ω in U n, κ n (X ω) S ∂P :=
    lintegral_restrict_eq_iSup_of_exhaustion P U Ulimit hU hUlimit hUE
      (fun n ω => κ n (X ω) S) (fun ω => κlimit (X ω) S)
      (fun n => ((Measure.measurable_coe hS).comp (hκ n)).comp hX)
      (fun _ _ h ω => hmono h (X ω) S) (fun ω => hlim (X ω) S hS)
  rw [hLeft, hRight κlimit hκlimit, hL, hR]
  apply iSup_congr
  intro n
  rw [← hLeft, ← hRight (κ n) (hκ n), hRestart n]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
