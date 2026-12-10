module

public import GLNSpde.Finite.ClosedKernelSemigroup
public import GLNSpde.Finite.LogGapOccupation

/-! The tied-positive transition laws enter the strict chamber at every
positive deterministic time. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal

namespace GLNSpde

open Draft

variable {n : ℕ}

private theorem measurableSet_strictClosedLogRows :
    MeasurableSet {z : ClosedLogRow n | StrictMono z.val} :=
  (isOpen_strictChamber n).measurableSet.preimage measurable_subtype_coe

private theorem closedLogTransitionKernel_strict_ae_from_strict (θ : ℝ) (u : Time)
    (x : ClosedLogRow n) (hx : StrictMono x.val) :
    ∀ᵐ y ∂closedLogTransitionKernel θ u x, StrictMono y.val := by
  let a : StrictY n := ⟨x.val, hx⟩
  have ha : x = strictToClosedLogRow a := Subtype.ext rfl
  rw [ha, closedLogTransitionKernel_strict]
  have hm : Measurable (strictToClosedLogRow (n := n)) :=
    (continuous_subtype_val.subtype_mk _).measurable
  apply (ae_map_iff hm.aemeasurable measurableSet_strictClosedLogRows).mpr
  exact ae_of_all _ fun y => y.property

private theorem closedLogTransitionKernel_ae_strict_times (θ : ℝ) (x : ClosedLogRow n) (T : Time) :
    ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)),
      ∀ᵐ y ∂closedLogTransitionKernel θ r.toNNReal x, StrictMono y.val := by
  have h := closedLogPathProbability_ae_strict_marginals θ x.val x.property T
  have hm : Measurable (forgetClosedLogPath (n := n)) :=
    (ContinuousMap.continuous_postcomp _).measurable
  rw [← closedLogStatePathLaw_forget] at h
  filter_upwards [h] with r hr
  have hr' := ae_of_ae_map hm.aemeasurable hr
  change ∀ᵐ y ∂(closedLogStatePathLaw θ x : Measure (Path (ClosedLogRow n))).map
      (fun p => p r.toNNReal), StrictMono y.val
  exact (ae_map_iff (ContinuousMap.measurable_eval r.toNNReal).aemeasurable
    measurableSet_strictClosedLogRows).mpr hr'

/-- The actual finite log kernel has no collision mass for any positive
deterministic time, starting from any weakly ordered finite log row. -/
theorem closedLogTransitionKernel_strict_ae (θ : ℝ) (x : ClosedLogRow n) {T : Time} (hT : 0 < T) :
    ∀ᵐ y ∂closedLogTransitionKernel θ T x, StrictMono y.val := by
  let ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (T : ℝ))
  have hν : ν ≠ 0 := by
    intro he
    have h := congrArg (fun μ : Measure ℝ => μ univ) he
    exact hT.ne' (by simpa [ν, Real.volume_Ioc] using h)
  let : NeBot (ae ν) := ae_neBot.mpr hν
  obtain ⟨r, hr, hrstrict⟩ := ((ae_restrict_mem measurableSet_Ioc).and
    (closedLogTransitionKernel_ae_strict_times θ x T)).exists
  let s : Time := (r : ℝ).toNNReal
  have hsT : s ≤ T := Real.toNNReal_le_iff_le_coe.mpr hr.2
  have he : s + (T - s) = T := add_tsub_cancel_of_le hsT
  let A : Set (ClosedLogRow n) := {z | ¬ StrictMono z.val}
  have hA : MeasurableSet A := measurableSet_strictClosedLogRows.compl
  rw [ae_iff, ← he, ← closedLogTransitionKernel_comp, Kernel.comp_apply' _ _ _ hA]
  apply lintegral_eq_zero_iff ((closedLogTransitionKernel θ (T - s)).measurable_coe hA) |>.mpr
  filter_upwards [hrstrict] with y hy
  exact (ae_iff.mp (closedLogTransitionKernel_strict_ae_from_strict θ (T - s) y hy))

/-- The physical transition row is simple and positive at every positive
deterministic time, also when the initial positive row has ties. -/
theorem positiveFiniteTransitionKernel_strict_ae (θ : ℝ) (x : PositiveFiniteRow n) {T : Time}
    (hT : 0 < T) : ∀ᵐ y ∂positiveFiniteTransitionKernel θ T x, StrictAnti y.val.val := by
  let e := closedPositiveLogHomeomorph n
  have h : ∀ᵐ z ∂closedLogTransitionKernel θ T (e.symm x), StrictMono z.val :=
    closedLogTransitionKernel_strict_ae θ (e.symm x) hT
  have he : {y : PositiveFiniteRow n | StrictAnti y.val.val} = e.symm ⁻¹'
      {z : ClosedLogRow n | StrictMono z.val} := by
    ext y
    constructor
    · intro hy i j hij
      exact Real.log_lt_log (y.property _) (hy (Fin.rev_strictAnti hij))
    · intro hy i j hij
      have hlog := hy (Fin.rev_strictAnti hij)
      change Real.log (y.val.val j.rev.rev) < Real.log (y.val.val i.rev.rev) at hlog
      rw [Fin.rev_rev, Fin.rev_rev] at hlog
      exact (Real.log_lt_log_iff (y.property _) (y.property _)).mp hlog
  rw [positiveFiniteTransitionKernel, transportKernel, Kernel.map_apply _ e.continuous.measurable,
    Kernel.comap_apply]
  apply (ae_map_iff e.continuous.measurable.aemeasurable
    (he ▸ measurableSet_strictClosedLogRows.preimage e.symm.continuous.measurable)).mpr
  filter_upwards [h] with z hz
  intro i j hij
  exact Real.exp_lt_exp.mpr (hz (Fin.rev_strictAnti hij))

end GLNSpde
