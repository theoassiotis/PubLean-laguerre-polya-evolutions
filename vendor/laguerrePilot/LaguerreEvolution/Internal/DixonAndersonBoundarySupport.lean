module

public import LaguerreEvolution.Internal.DixonAndersonBoundaryKernel
public import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Tactic

/-! Interlacing support of every weak-upper fiber, obtained from actual strict
laws by closed-set weak convergence. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace LaguerreGeneral.Internal

lemma dixonAndersonBoundaryFamily_ae_interlacing (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : orderedUnitCube (n + 1)) :
    ∀ᵐ y ∂(dixonAndersonBoundaryFamily n θ hθ x : Measure (orderedUnitCube n)),
      y.val ∈ interlacingRegion n x.val := by
  let z : ℕ → strictOrderedUnitCube (n + 1) := fun k =>
    ⟨orderedCubeStrictApprox (n + 1) x (1 / ((k : ℝ) + 1)),
      orderedCubeStrictApprox_mem (n + 1) x _ (by positivity)
        ((div_le_one (by positivity)).mpr (by have hk := Nat.cast_nonneg (α := ℝ) k; linarith))⟩
  have hz : Tendsto (fun k => strictOrderedCubeInclusion (n + 1) (z k)) atTop (𝓝 x) := by
    apply tendsto_subtype_rng.mpr
    exact (tendsto_orderedCubeStrictApprox (n + 1) x).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have ht := dixonAnderson_strict_laws_tendsto_cube_extension n θ hθ
    (dixonAndersonBoundaryFamily n θ hθ) (dixonAndersonBoundaryFamily_spec n θ hθ).1 atTop z x hz
  have hval : Tendsto (fun k => (z k).val) atTop (𝓝 x.val) :=
    continuous_subtype_val.tendsto x |>.comp hz
  have hsrc (k : ℕ) : ∀ᵐ y ∂(dixonAndersonOrderedCubeLaw n θ hθ (z k) : Measure (orderedUnitCube n)),
      y.val ∈ interlacingRegion n (z k).val := by
    apply (ae_map_iff measurable_subtype_coe.aemeasurable
      (measurableSet_interlacingRegion n (z k).val)).mp
    rw [dixonAndersonOrderedCubeLaw_map]
    exact dixonAndersonMeasureExpr_ae_mem n θ (z k).val
  have heps (ε : ℝ) (hε : 0 < ε) :
      ∀ᵐ y ∂(dixonAndersonBoundaryFamily n θ hθ x : Measure (orderedUnitCube n)),
        ∀ i : Fin n, x.val i.castSucc - ε ≤ y.val i ∧ y.val i ≤ x.val i.succ + ε := by
    let S : Set (orderedUnitCube n) := {y | ∀ i : Fin n,
      x.val i.castSucc - ε ≤ y.val i ∧ y.val i ≤ x.val i.succ + ε}
    have hS : IsClosed S := by
      change IsClosed {y : orderedUnitCube n | ∀ i : Fin n,
        x.val i.castSucc - ε ≤ y.val i ∧ y.val i ≤ x.val i.succ + ε}
      simp only [Set.ofPred_forall]
      apply isClosed_iInter
      intro i
      simpa only [Set.inter_def, Set.mem_ofPred_eq] using
        (isClosed_le (f := fun _ : orderedUnitCube n => x.val i.castSucc - ε)
          (g := fun y => y.val i) continuous_const ((continuous_apply i).comp continuous_subtype_val)).inter
          (isClosed_le (f := fun y : orderedUnitCube n => y.val i)
            (g := fun _ => x.val i.succ + ε) ((continuous_apply i).comp continuous_subtype_val) continuous_const)
    have hb : ∀ᶠ k in atTop, ∀ j : Fin (n + 1),
        x.val j - ε ≤ (z k).val j ∧ (z k).val j ≤ x.val j + ε := by
      apply Filter.eventually_all.mpr
      intro j
      have hj := tendsto_pi_nhds.mp hval j
      exact ((hj.eventually_const_lt (by linarith)).mono fun _ h => h.le).and
        ((hj.eventually_lt_const (by linarith)).mono fun _ h => h.le)
    have hm : ∀ᶠ k in atTop,
        (dixonAndersonOrderedCubeLaw n θ hθ (z k) : Measure (orderedUnitCube n)) S = 1 := by
      filter_upwards [hb] with k hk
      apply (mem_ae_iff_prob_eq_one hS.measurableSet).mp
      exact (hsrc k).mono fun y hy i =>
        ⟨(hk i.castSucc).1.trans (hy i).1, (hy i).2.trans (hk i.succ).2⟩
    have hl := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto ht hS
    have hl' : (1 : ℝ≥0∞) ≤ (dixonAndersonBoundaryFamily n θ hθ x : Measure (orderedUnitCube n)) S := by
      simpa only [Filter.limsup_congr hm, limsup_const] using hl
    exact (mem_ae_iff_prob_eq_one hS.measurableSet).mpr (le_antisymm (prob_le_one) hl')
  have hall : ∀ᵐ y ∂(dixonAndersonBoundaryFamily n θ hθ x : Measure (orderedUnitCube n)),
      ∀ k : ℕ, ∀ i : Fin n,
        x.val i.castSucc - 1 / ((k : ℝ) + 1) ≤ y.val i ∧
          y.val i ≤ x.val i.succ + 1 / ((k : ℝ) + 1) := by
    exact ae_all_iff.mpr fun k => heps _ (by positivity)
  filter_upwards [hall] with y hy
  intro i
  constructor
  · have hlim := (tendsto_const_nhds (x := x.val i.castSucc)).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa only [sub_zero] using le_of_tendsto' hlim (fun k => (hy k i).1)
  · have hlim := (tendsto_const_nhds (x := x.val i.succ)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa only [add_zero] using ge_of_tendsto' hlim (fun k => (hy k i).2)

lemma dixonAndersonBoundaryKernel_ae_interlacing (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : orderedUnitCube (n + 1)) :
    ∀ᵐ y ∂dixonAndersonBoundaryKernel n θ hθ x, y ∈ interlacingRegion n x.val := by
  rw [dixonAndersonBoundaryKernel_apply]
  exact (ae_map_iff measurable_subtype_coe.aemeasurable (measurableSet_interlacingRegion n x.val)).mpr
    (dixonAndersonBoundaryFamily_ae_interlacing n θ hθ x)

lemma dixonAndersonBoundaryKernel_collapsed (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : orderedUnitCube (n + 1)) (c : ℝ) (hx : x.val = fun _ => c) :
    dixonAndersonBoundaryKernel n θ hθ x = Measure.dirac (fun _ : Fin n => c) := by
  have heq : (id : (Fin n → ℝ) → Fin n → ℝ) =ᵐ[dixonAndersonBoundaryKernel n θ hθ x]
      (fun _ => fun _ => c) := by
    apply (dixonAndersonBoundaryKernel_ae_interlacing n θ hθ x).mono
    intro y hy
    funext i
    have hlo : c ≤ y i := by simpa only [hx] using (hy i).1
    have hhi : y i ≤ c := by simpa only [hx] using (hy i).2
    exact le_antisymm hhi hlo
  calc
    dixonAndersonBoundaryKernel n θ hθ x = (dixonAndersonBoundaryKernel n θ hθ x).map id := by
      rw [Measure.map_id]
    _ = (dixonAndersonBoundaryKernel n θ hθ x).map (fun _ => fun _ : Fin n => c) :=
      Measure.map_congr heq
    _ = Measure.dirac (fun _ : Fin n => c) := by simp

end LaguerreGeneral.Internal
