import ISDE.Finite.JointParticlePathDrivers
import MatrixBougerol.RelativeNullAugmentation

/-! Compatible continuous driver paths on exhausting stopped prefixes
determine one measurable continuous driver for each label. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace ISDE

open MatrixBougerol.RelativeNullAugmentation

/-- Adding the ambient-measurable null sets to the filtration twice gives
the same filtration. -/
theorem relativeFiltration_idempotent {Ω ι : Type*} [Preorder ι] {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (ℱ : Filtration ι mΩ) :
    relativeFiltration P (relativeFiltration P ℱ) = relativeFiltration P ℱ := by
  apply Filtration.ext
  funext t
  change relativeCompletion P (relativeCompletion P (ℱ t)) = relativeCompletion P (ℱ t)
  apply le_antisymm
  · intro A hA
    obtain ⟨hAm, B, hBm, hAB⟩ :=
      (measurableSet_relativeCompletion_iff P (relativeCompletion P (ℱ t)) A).mp hA
    obtain ⟨_, C, hCm, hBC⟩ := (measurableSet_relativeCompletion_iff P (ℱ t) B).mp hBm
    exact (measurableSet_relativeCompletion_iff P (ℱ t) A).mpr ⟨hAm, C, hCm, hAB.trans hBC⟩
  · exact le_relativeCompletion P _ (relativeCompletion_le P (ℱ t))

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Glue local drivers on all finite prefixes without changing their
values on any local stopped interval, on one common full-measure event.
The global paths are defined and continuous everywhere. -/
theorem exists_gluedStoppedPathFamily
    (ℱ : Filtration Time (inferInstance : MeasurableSpace Ω)) (P : Measure Ω)
    (B : (k m : ℕ) → Fin (k + 1) → Ω → Path ℝ) (τ : ℕ → ℕ → Ω → Time)
    (hBa : ∀ k m i, StronglyAdapted ℱ (fun t w => B k m i w t))
    (hExhaust : ∀ k, ∀ᵐ w ∂P, Tendsto (fun m => τ k m w) atTop atTop)
    (hCompat : ∀ᵐ w ∂P, ∀ k m l n (i : Fin (k+1)) (j : Fin (l+1)), i.val = j.val →
      ∀ t, t ≤ min (τ k m w) (τ l n w) → B k m i w t = B l n j w t) :
    ∃ J : ℕ → Ω → Path ℝ, (∀ i, Measurable (J i)) ∧
      (∀ i, StronglyAdapted (relativeFiltration P ℱ) (fun t w => J i w t)) ∧
      ∀ᵐ w ∂P, ∀ k m (i : Fin (k+1)) t, t ≤ τ k m w → J i.val w t = B k m i w t := by
  let Y (i : ℕ) (t : Time) (w : Ω) := limUnder atTop fun m => B i m (Fin.last i) w t
  have hYa (i : ℕ) : StronglyAdapted ℱ (Y i) := by
    intro t
    let : MeasurableSpace Ω := ℱ t
    exact StronglyMeasurable.limUnder fun m => hBa i m (Fin.last i) t
  have hAgree : ∀ᵐ w ∂P, ∀ k m (i : Fin (k+1)) t, t ≤ τ k m w → Y i.val t w = B k m i w t := by
    filter_upwards [ae_all_iff.mpr hExhaust, hCompat] with w hE hC k m i t ht
    have h : Tendsto (fun n => B i.val n (Fin.last i.val) w t) atTop (𝓝 (B k m i w t)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [(hE i.val).eventually (eventually_ge_atTop t)] with n hn
      exact (hC i.val n k m (Fin.last i.val) i (by simp) t (le_min hn ht)).symm
    exact h.limUnder_eq
  have hYc : ∀ᵐ w ∂P, ∀ i, Continuous (fun t => Y i t w) := by
    filter_upwards [ae_all_iff.mpr hExhaust, hAgree] with w hE hA i
    apply continuous_iff_continuousAt.mpr
    intro t
    obtain ⟨m, hm⟩ := ((hE i).eventually (eventually_ge_atTop (t+1))).exists
    have he : (fun r => Y i r w) =ᶠ[𝓝 t] (fun r => B i m (Fin.last i) w r) := by
      filter_upwards [Iio_mem_nhds (lt_add_of_pos_right t zero_lt_one)] with r hr
      simpa only [Fin.val_last] using hA i m (Fin.last i) r (hr.le.trans hm)
    exact (B i m (Fin.last i) w).continuous.continuousAt.congr_of_eventuallyEq he
  choose J hJ hEq using fun i => Finite.exists_continuousPath_version (P := P) 0 (Y i)
    (fun t => ((hYa i t).mono (ℱ.le t)).measurable) (hYc.mono fun _ hw => hw i)
  refine ⟨J, hJ, fun i => ?_, ?_⟩
  · exact stronglyAdapted_of_measurable_modifications P ℱ _ (fun t => (ContinuousMap.measurable_eval t).comp (hJ i))
      (fun t => ⟨Y i t, hYa i t, (hEq i).mono fun _ hw => hw t⟩)
  · filter_upwards [ae_all_iff.mpr hEq, hAgree] with w hJw hAw k m i t ht
    exact (hJw i.val t).trans (hAw k m i t ht)

/-- A constant-after-stopping local path is recovered at every deterministic
time from the stopped global path. -/
theorem ae_stoppedProcess_gluedPath_eq
    (P : Measure Ω) (B : (k m : ℕ) → Fin (k+1) → Ω → Path ℝ)
    (τ : ℕ → ℕ → Ω → Time) (J : ℕ → Ω → Path ℝ)
    (hAgree : ∀ᵐ w ∂P, ∀ k m (i : Fin (k+1)) t,
      t ≤ τ k m w → J i.val w t = B k m i w t)
    (hConst : ∀ᵐ w ∂P, ∀ k m (i : Fin (k+1)) t,
      τ k m w ≤ t → B k m i w t = B k m i w (τ k m w)) :
    ∀ᵐ w ∂P, ∀ k m (i : Fin (k+1)) t,
      stoppedProcess (fun r x => J i.val x r) (fun x => (τ k m x : WithTop Time)) t w =
        B k m i w t := by
  filter_upwards [hAgree,hConst] with w hA hC k m i t
  simp only [stoppedProcess, ← WithTop.coe_min, WithTop.untopA_eq_untop WithTop.coe_ne_top,
    WithTop.untop_coe]
  rw [hA k m i (min t (τ k m w)) (min_le_right _ _)]
  rcases le_total t (τ k m w) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, hC k m i t h]

end ISDE
