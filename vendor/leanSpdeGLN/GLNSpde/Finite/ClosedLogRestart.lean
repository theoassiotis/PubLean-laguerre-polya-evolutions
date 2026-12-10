module

public import GLNSpde.Finite.ClosedLogStrictMarginals
public import GLNSpde.Finite.ClosedLogSeparatedEquation
public import GLNSpde.Stochastic.PathRestart

/-! Restart on the whole logarithmic future and simultaneous separation at all
positive times for the actual entrance law of Proposition 2.1. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal

namespace GLNSpde
open Draft
variable {n : ℕ}

/-- The actual closed-log path probabilities form a measurable kernel. -/
def closedLogPathKernel (θ : ℝ) : Kernel (ClosedLogRow n) (Path (ClosedLogRow n)) where
  toFun x := closedLogStatePathLaw θ x
  measurable' := measurable_measure_of_continuous_probability _
    (continuous_closedLogStatePathLaw θ n)

instance closedLogPathKernel_markov (θ : ℝ) : IsMarkovKernel (closedLogPathKernel (n := n) θ) :=
  ⟨fun x => by change IsProbabilityMeasure (closedLogStatePathLaw θ x : Measure (Path (ClosedLogRow n))); infer_instance⟩

/-- The restricted complete future has the actual path law started from the
current row, mixed over the row under the same restriction. -/
theorem closedLogStatePathLaw_restart (θ : ℝ) (a : ClosedLogRow n) (s : Time)
    {B : Set (Path (ClosedLogRow n))} (hB : MeasurableSet[pathFiltration s] B) :
    ((closedLogStatePathLaw θ a : Measure (Path (ClosedLogRow n))).restrict B).map (pathShift s) =
      closedLogPathKernel θ ∘ₘ
        ((closedLogStatePathLaw θ a : Measure (Path (ClosedLogRow n))).restrict B).map (fun p => p s) := by
  refine pathMeasure_restart (closedLogPathKernel θ) (closedLogTransitionKernel θ) ?_ ?_ a s hB
  · intro x
    change closedLogTransitionKernel θ 0 x = Measure.dirac x
    rw [closedLogTransitionKernel_zero, Kernel.id_apply]
  · intro x t u A hA
    have h := closedLogStatePathLaw_terminal_event θ x t u hA
    rw [Measure.bind_map (ContinuousMap.measurable_eval t).aemeasurable (Kernel.aemeasurable _)]
    exact h

private theorem measurableSet_strictClosedLogPaths :
    MeasurableSet {p : Path (ClosedLogRow n) | ∀ t, StrictMono (p t).val} := by
  have hw (k : ℕ) : MeasurableSet {p : Path (ClosedLogRow n) |
      ∀ t : Time, t ≤ (k : Time) → StrictMono (p t).val} :=
    (measurableSet_strictOrderedPathWindow (n := n) k).preimage
      (show Measurable (forgetClosedLogPath (n := n)) from
        (ContinuousMap.continuous_postcomp _).measurable)
  have he : {p : Path (ClosedLogRow n) | ∀ t, StrictMono (p t).val} =
      ⋂ k : ℕ, {p : Path (ClosedLogRow n) | ∀ t : Time, t ≤ (k : Time) → StrictMono (p t).val} := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h _ t _ => h t, fun h t => let ⟨k,hk⟩ := exists_nat_ge t; h k t hk⟩
  rw [he]
  exact MeasurableSet.iInter hw

private theorem closedLogPathKernel_strict_from_strict (θ : ℝ) (a : ClosedLogRow n)
    (ha : StrictMono a.val) :
    ∀ᵐ p ∂closedLogPathKernel θ a, ∀ t, StrictMono (p t).val := by
  let x : StrictY n := ⟨a.val, ha⟩
  have he : a = strictToClosedLogRow x := Subtype.ext rfl
  change ∀ᵐ p ∂(closedLogStatePathLaw θ a : Measure (Path (ClosedLogRow n))), _
  rw [he, closedLogStatePathLaw_eq_strict]
  have hm : Measurable (strictToClosedLogPath (n := n)) := (ContinuousMap.continuous_postcomp _).measurable
  change ∀ᵐ p ∂(strictLogPathLaw θ x : Measure (Path (StrictY n))).map strictToClosedLogPath, _
  exact (ae_map_iff hm.aemeasurable measurableSet_strictClosedLogPaths).mpr
    (ae_of_all _ fun p t => (p t).property)

/-- Starting from any tied or untied log row, every positive time is strict
on a single probability-one event. -/
theorem closedLogStatePathLaw_ae_strict_after_zero (θ : ℝ) (a : ClosedLogRow n) :
    ∀ᵐ p ∂(closedLogStatePathLaw θ a : Measure (Path (ClosedLogRow n))),
      ∀ t : Time, 0 < t → StrictMono (p t).val := by
  have hpos (s : Time) (hs : 0 < s) :
      ∀ᵐ p ∂(closedLogStatePathLaw θ a : Measure (Path (ClosedLogRow n))),
        ∀ u : Time, StrictMono (p (s + u)).val := by
    have h := closedLogStatePathLaw_restart θ a s (B := univ) MeasurableSet.univ
    rw [Measure.restrict_univ] at h
    have hm : ∀ᵐ p ∂(closedLogStatePathLaw θ a : Measure (Path (ClosedLogRow n))).map (pathShift s),
        ∀ u, StrictMono (p u).val := by
      rw [h]
      apply Measure.ae_comp_of_ae_ae measurableSet_strictClosedLogPaths
      exact (closedLogTransitionKernel_strict_ae θ a hs).mono (closedLogPathKernel_strict_from_strict θ)
    exact ae_of_ae_map (measurable_pathShift s).aemeasurable hm
  let s (k : ℕ) : Time := 1 / ((k : Time) + 1)
  have hs (k : ℕ) : 0 < s k := by positivity
  filter_upwards [ae_all_iff.mpr (fun k => hpos (s k) (hs k))] with p hp
  intro t ht
  have hreal : 0 < (t : ℝ) := by exact_mod_cast ht
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hreal
  have hst : s k ≤ t := by
    have hk' : (1 : ℝ) / ((k : ℝ) + 1) ≤ (t : ℝ) := hk.le
    unfold s
    exact_mod_cast hk'
  simpa only [add_tsub_cancel_of_le hst] using hp k (t - s k)

end GLNSpde
