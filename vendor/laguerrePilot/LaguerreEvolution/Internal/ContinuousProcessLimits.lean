module

public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Probability.Process.Indistinguishable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic

/-! Uniform series limits and uniqueness of continuous process modifications. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators NNReal

namespace LaguerreGeneral.Internal

lemma continuous_limsup_of_summable_increments {α : Type*} [TopologicalSpace α]
    (f : ℕ → α → ℝ) (hf : ∀ n, Continuous (f n)) (a : ℕ → ℝ) (ha : Summable a)
    (hbound : ∀ᶠ n in atTop, ∀ t, ‖f (n + 1) t - f n t‖ ≤ a n) :
    Continuous (fun t => limsup (fun n => f n t) atTop) ∧
      ∀ t, Tendsto (fun n => f n t) atTop (nhds (limsup (fun n => f n t) atTop)) := by
  let D : ℕ → α → ℝ := fun n t => f (n + 1) t - f n t
  have huni := tendstoUniformlyOn_tsum_nat_eventually (f := D) (s := univ) ha
    (hbound.mono fun _ hn t _ => hn t)
  have hcont : Continuous (fun t => ∑' n, D n t) := by
    apply continuousOn_univ.mp
    apply huni.continuousOn
    apply Filter.Eventually.frequently
    filter_upwards with N
    apply Continuous.continuousOn
    apply continuous_finsetSum
    intro n _
    simpa only [D, Pi.sub_def] using (hf (n + 1)).sub (hf n)
  have hconv (t) : Tendsto (fun N => f N t) atTop (nhds (f 0 t + ∑' n, D n t)) := by
    have h := (huni.tendsto_at (mem_univ t)).const_add (f 0 t)
    exact h.congr' (Filter.Eventually.of_forall fun N => by
      have htel : (∑ n ∈ Finset.range N, D n t) = f N t - f 0 t :=
        Finset.sum_range_sub (fun n => f n t) N
      rw [htel]
      ring)
  have heq : (fun t => limsup (fun n => f n t) atTop) = (fun t => f 0 t + ∑' n, D n t) :=
    funext fun t => (hconv t).limsup_eq
  constructor
  · rw [heq]
    simpa only [Pi.add_def] using (hf 0).add hcont
  · intro t
    rw [congrFun heq t]
    exact hconv t

lemma continuous_process_indistinguishable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (M N : ℝ≥0 → Ω → ℝ)
    (hM : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (hN : ∀ᵐ ω ∂P, Continuous (fun t => N t ω)) (heq : ∀ t, M t =ᵐ[P] N t) :
    M ≡ᵐ[P] N := by
  let u := TopologicalSpace.denseSeq ℝ≥0
  have hu : DenseRange u := TopologicalSpace.denseRange_denseSeq ℝ≥0
  filter_upwards [hM, hN, ae_all_iff.mpr (fun n => heq (u n))] with ω hMω hNω hω
  have hfun := hu.equalizer hMω hNω (funext fun n => hω n)
  exact fun t => congrFun hfun t

end LaguerreGeneral.Internal
