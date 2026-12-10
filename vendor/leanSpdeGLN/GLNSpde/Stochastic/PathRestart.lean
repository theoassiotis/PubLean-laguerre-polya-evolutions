module

public import GLNSpde.Stochastic.PathCylinderExt
public import GLNSpde.Entire.GLResidual
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Data.Finset.Max

/-! Deterministic restart on continuous path space from one-time Markov identities. -/

@[expose] public section

noncomputable section
open Set MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Classical

namespace GLNSpde
open Draft

variable {S : Type} [TopologicalSpace S]

/-- Shift a continuous path by a deterministic nonnegative time. -/
def pathShift (s : Time) (p : Path S) : Path S :=
  p.comp ⟨fun u => s + u, continuous_const.add continuous_id⟩

@[simp] theorem pathShift_apply (s : Time) (p : Path S) (u : Time) :
    pathShift s p u = p (s + u) := rfl

variable [MeasurableSpace S] [BorelSpace S]

theorem pathShift_measurable_past (s t : Time) :
    Measurable[pathFiltration (S := S) (s + t), pathFiltration t] (pathShift s) := by
  apply Measurable.of_comap_le
  change MeasurableSpace.comap (pathShift s)
      (⨆ r : Iic t, MeasurableSpace.comap (fun p : Path S => p r.val) ‹_›) ≤ _
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun r => ?_
  rw [MeasurableSpace.comap_comp]
  exact (pathFiltration_measurable_eval (s + r.val) (s + t) (add_le_add_right r.property s)).comap_le

private theorem measurableSet_pathRectangle_past (ts : Finset Time) (A : Time → Set S)
    (hA : ∀ t, MeasurableSet (A t)) {s : Time} (hs : ∀ t ∈ ts, t ≤ s) :
    MeasurableSet[pathFiltration s] {p : Path S | ∀ t ∈ ts, p t ∈ A t} := by
  have he : {p : Path S | ∀ t ∈ ts, p t ∈ A t} =
      ⋂ t ∈ ts, (fun p : Path S => p t) ⁻¹' A t := by ext p; simp
  rw [he]
  exact MeasurableSet.biInter ts.countable_toSet fun t ht => (pathFiltration_measurable_eval t s (hs t ht)) (hA t)

variable [SecondCountableTopology S] [PseudoMetrizableSpace S]

theorem measurable_pathShift (s : Time) : Measurable (pathShift (S := S) s) :=
  ContinuousMap.measurable_iff_eval.mpr (fun u => ContinuousMap.measurable_eval (s + u))

/-- The time-zero marginal and deterministic-time transition identities
determine the law on the compact-open path space. The measures may be subprobabilities. -/
theorem pathMeasure_ext_of_markov_terminals {P Q : Measure (Path S)}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (K : Time → Kernel S S)
    (h0 : P.map (fun p => p 0) = Q.map (fun p => p 0))
    (hP : ∀ (s u : Time) {A : Set (Path S)}, MeasurableSet[pathFiltration s] A →
      (P.restrict A).map (fun p => p (s + u)) =
        ((P.restrict A).map (fun p => p s)).bind (K u))
    (hQ : ∀ (s u : Time) {A : Set (Path S)}, MeasurableSet[pathFiltration s] A →
      (Q.restrict A).map (fun p => p (s + u)) =
        ((Q.restrict A).map (fun p => p s)).bind (K u)) : P = Q := by
  have hm (t : Time) : Measurable (fun p : Path S => p t) := ContinuousMap.measurable_eval t
  have h (A : Time → Set S) (hA : ∀ t, MeasurableSet (A t)) (ts : Finset Time) :
      ∀ s : Time, (∀ t ∈ ts, t ≤ s) →
        (P.restrict {p | ∀ t ∈ ts, p t ∈ A t}).map (fun p => p s) =
        (Q.restrict {p | ∀ t ∈ ts, p t ∈ A t}).map (fun p => p s) := by
    induction ts using Finset.induction_on_max with
    | empty =>
      intro s _
      simpa only [Finset.notMem_empty, false_implies, implies_true, Set.ofPred_true, Measure.restrict_univ,
        zero_add] using (hP 0 s MeasurableSet.univ).trans
          ((congrArg (fun μ : Measure S => (μ.bind (K s))) (by simpa using h0)).trans
            (hQ 0 s MeasurableSet.univ).symm)
    | insert t ts ht ih =>
      intro s hs
      let B : Set (Path S) := {p | ∀ r ∈ ts, p r ∈ A r}
      let C : Set (Path S) := {p | ∀ r ∈ insert t ts, p r ∈ A r}
      have hC : C = (fun p : Path S => p t) ⁻¹' A t ∩ B := by
        ext p
        simp [C, B]
      have hCt : MeasurableSet[pathFiltration t] C := by
        apply measurableSet_pathRectangle_past _ _ hA
        intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hr
        · exact le_rfl
        · exact (ht r hr).le
      have hre (μ : Measure (Path S)) :
          (μ.restrict C).map (fun p => p t) =
            ((μ.restrict B).map (fun p => p t)).restrict (A t) := by
        rw [hC, Measure.restrict_map (hm t) (hA t), Measure.restrict_restrict (hm t (hA t))]
      have hShift : t + (s - t) = s :=
        add_tsub_cancel_of_le (hs t (Finset.mem_insert_self _ _))
      calc
        _ = ((P.restrict C).map (fun p => p t)).bind (K (s - t)) := by
          simpa only [hShift] using hP t (s - t) hCt
        _ = ((Q.restrict C).map (fun p => p t)).bind (K (s - t)) := by
          rw [hre, hre, ih t (fun r hr => (ht r hr).le)]
        _ = _ := by simpa only [hShift] using (hQ t (s - t) hCt).symm
  apply pathMeasure_ext_of_finset_rectangles
  intro ts A hA
  let s := ts.sup id
  have hs : ∀ t ∈ ts, t ≤ s := fun _ ht => Finset.le_sup (f := id) ht
  have eq := congrArg (fun μ : Measure S => μ univ) (h A hA ts s hs)
  have hC := pathFiltration.le s _ (measurableSet_pathRectangle_past ts A hA hs)
  simpa only [Measure.map_apply (hm s) MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ] using eq


/-- Restart the complete continuous future after a deterministic time,
conditionally on an event in the natural past. -/
theorem pathMeasure_restart (L : Kernel S (Path S)) [IsMarkovKernel L] (K : Time → Kernel S S)
    (h0 : ∀ x, (L x).map (fun p => p 0) = Measure.dirac x)
    (hK : ∀ (x : S) (s u : Time) {A : Set (Path S)}, MeasurableSet[pathFiltration s] A →
      ((L x).restrict A).map (fun p => p (s + u)) =
        (((L x).restrict A).map (fun p => p s)).bind (K u))
    (x : S) (s : Time) {B : Set (Path S)} (hB : MeasurableSet[pathFiltration s] B) :
    ((L x).restrict B).map (pathShift s) = L ∘ₘ ((L x).restrict B).map (fun p => p s) := by
  let P := (L x).restrict B
  let M := P.map (fun p => p s)
  have hev (t : Time) : Measurable (fun p : Path S => p t) := ContinuousMap.measurable_eval t
  have hsh := measurable_pathShift (S := S) s
  have hM (t : Time) (A : Set (Path S)) (hA : MeasurableSet A) :
      Measurable (fun y => ((L y).restrict A).map (fun p => p t)) := by
    apply Measure.measurable_of_measurable_coe
    intro U hU
    simp_rw [Measure.map_apply (hev t) hU, Measure.restrict_apply (hev t hU)]
    exact L.measurable_coe ((hev t hU).inter hA)
  have hL (t : Time) (A : Set (Path S)) (hA : MeasurableSet A) :
      ((L ∘ₘ M).restrict A).map (fun p => p t) =
        M.bind (fun y => ((L y).restrict A).map (fun p => p t)) := by
    ext U hU
    rw [Measure.map_apply (hev t) hU, Measure.restrict_apply (hev t hU),
      Measure.bind_apply ((hev t hU).inter hA) L.aemeasurable, Measure.bind_apply hU]
    · simp_rw [Measure.map_apply (hev t) hU, Measure.restrict_apply (hev t hU)]
    · exact (hM t A hA).aemeasurable
  apply pathMeasure_ext_of_markov_terminals K
  · rw [Measure.map_map (hev 0) hsh]
    simp only [Function.comp_def, pathShift_apply, add_zero]
    change M = (L ∘ₘ M).map (fun p => p 0)
    rw [← Measure.restrict_univ (μ := L ∘ₘ M), hL 0 univ MeasurableSet.univ]
    simp_rw [Measure.restrict_univ, h0, Measure.bind_dirac]
  · intro t u A hA
    have hA' := pathShift_measurable_past (S := S) s t hA
    have hAS := pathFiltration.le t A hA
    have hAB : MeasurableSet[pathFiltration (s + t)] (pathShift s ⁻¹' A ∩ B) :=
      hA'.inter (pathFiltration.mono (le_add_of_nonneg_right (bot_le : (0 : Time) ≤ t)) B hB)
    simp only [Measure.restrict_map hsh hAS, Measure.map_map (hev _) hsh,
      Measure.restrict_restrict (hsh hAS), Function.comp_def, pathShift_apply]
    simpa only [add_assoc] using hK x (s+t) u hAB
  · intro t u A hA
    have hAm := pathFiltration.le t A hA
    rw [hL (t + u) A hAm, hL t A hAm, Measure.bind_bind (hM t A hAm).aemeasurable (K u).aemeasurable]
    exact Measure.bind_congr_right (ae_of_all _ fun y => hK y t u hA)

end GLNSpde
