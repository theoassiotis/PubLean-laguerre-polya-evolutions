import ISDE.Finite.ContinuousClosedExitMartingale

/-! Joint measurability up to null sets for continuous processes and the
bounded raw closed-exit clock. -/

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
variable [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem aestronglyMeasurable_uncurry_realTime_of_aeContinuous
    (M : ℝ≥0 → Ω → E) (hm : ∀ t, Measurable (M t))
    (hc : ∀ᵐ w ∂P, Continuous (fun t => M t w)) :
    AEStronglyMeasurable (fun p : ℝ × Ω => M p.1.toNNReal p.2) (volume.prod P) := by
  classical
  let D := {w | ¬Continuous (fun t => M t w)}
  have hD : P D = 0 := ae_iff.mp hc
  obtain ⟨A,hDA,hA,hA0⟩ := exists_measurable_superset_of_null hD
  let F (t : ℝ) (w : Ω) := if w ∈ A then (0 : E) else M t.toNNReal w
  have hFc (w : Ω) : Continuous (fun t => F t w) := by
    by_cases hw : w ∈ A
    · simpa only [F,if_pos hw] using (continuous_const : Continuous (fun _ : ℝ => (0:E)))
    · have hmc : Continuous (fun t => M t w) := by
        by_contra hbad
        exact hw (hDA hbad)
      simpa only [F,if_neg hw,Function.comp_def] using hmc.comp continuous_real_toNNReal
  have hFm (t : ℝ) : Measurable (F t) := measurable_const.ite hA (hm t.toNNReal)
  have h := (measurable_uncurry_of_continuous_of_measurable hFc hFm).stronglyMeasurable
  have hGood : ∀ᵐ w ∂P, w ∉ A := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hA0
  apply h.aestronglyMeasurable.congr
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := P)).ae hGood]
    with p hp
  exact ite_eq_right hp

end ISDE.Finite
