import ISDE.Dynamics
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! The identification step of the continuous path-space limit.
Tightness produces cluster points, and finite evaluations distinguish them. -/

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

namespace ISDE

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  [MetrizableSpace E] [SecondCountableTopology E]

/-- Evaluate a continuous path at a finite set of specified times. -/
def finitePathEvaluation (I : Finset Time) (p : Path E) : I → E := fun i => p i.val

theorem continuous_finitePathEvaluation (I : Finset Time) :
    Continuous (finitePathEvaluation (E := E) I) :=
  continuous_pi fun i => continuous_id.eval (continuous_const (y := i.val))

/-- The finite-dimensional laws determine a measure on continuous paths. -/
theorem pathProbability_ext {μ ν : ProbabilityMeasure (Path E)}
    (h : ∀ I : Finset Time, μ.map (finitePathEvaluation I) = ν.map (finitePathEvaluation I)) : μ = ν := by
  let e : Path E → Time → E := fun p t => p t
  have he : Measurable e := Measurable.of_eval fun t => ContinuousMap.measurable_eval t
  have hP (I : Finset Time) : Measurable (I.restrict (π := fun _ => E)) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  let P (I : Finset Time) : Measure (I → E) := (ν.map (finitePathEvaluation I)).toMeasure
  haveI (I : Finset Time) : IsProbabilityMeasure (P I) :=
    (ν.map (finitePathEvaluation I)).property
  have hμP : IsProjectiveLimit ((μ : Measure (Path E)).map e) P := by
    intro I
    rw [Measure.map_map (hP I) he]
    exact (ProbabilityMeasure.toMeasure_map μ (f := finitePathEvaluation I)).symm.trans
      (congrArg ProbabilityMeasure.toMeasure (h I))
  have hνP : IsProjectiveLimit ((ν : Measure (Path E)).map e) P := by
    intro I
    rw [Measure.map_map (hP I) he]
    exact (ProbabilityMeasure.toMeasure_map ν (f := finitePathEvaluation I)).symm
  have hMap := hμP.unique hνP
  have hcomap : (inferInstance : MeasurableSpace (Path E)) = MeasurableSpace.comap e inferInstance := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_process_pi]
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext
  intro A hA
  have hAe : MeasurableSet[MeasurableSpace.comap e inferInstance] A := hcomap ▸ hA
  obtain ⟨B,hB,rfl⟩ := hAe
  rw [← Measure.map_apply he hB, ← Measure.map_apply he hB, hMap]

/-- Tight continuous path laws converge weakly when every finite-dimensional
law converges. The individual limiting laws need no separately assumed
projective consistency, since they are the evaluations of a cluster point. -/
theorem tendsto_pathLaws_of_tight_of_finiteEvaluationLimits
    (μn : ℕ → ProbabilityMeasure (Path E))
    (hT : IsTightMeasureSet (range fun n => (μn n : Measure (Path E))))
    (ν : ∀ I : Finset Time, ProbabilityMeasure (I → E))
    (hν : ∀ I, Tendsto (fun n => (μn n).map (finitePathEvaluation I)) atTop (𝓝 (ν I))) :
    ∃ μ : ProbabilityMeasure (Path E), Tendsto μn atTop (𝓝 μ) ∧
      ∀ I, μ.map (finitePathEvaluation I) = ν I := by
  let K := closure (range μn)
  have hK : IsCompact K := isCompact_closure_of_isTightMeasureSet (S := range μn) (by
    convert hT using 1
    ext m
    simp [Set.mem_range])
  have hmem : ∀ᶠ n in atTop, μn n ∈ K := Eventually.of_forall fun n => subset_closure (mem_range_self n)
  obtain ⟨μ, _, hμ⟩ := hK.exists_mapClusterPt (le_principal_iff.mpr (mem_map.mpr hmem))
  have he {m : ProbabilityMeasure (Path E)} (hm : MapClusterPt m atTop μn) (I : Finset Time) :
      m.map (finitePathEvaluation I) = ν I := by
    have hcont := ProbabilityMeasure.continuous_map (continuous_finitePathEvaluation (E := E) I)
    exact eq_of_nhds_neBot ((hm.continuousAt_comp hcont.continuousAt).clusterPt.mono (hν I))
  refine ⟨μ, hK.tendsto_nhds_of_unique_mapClusterPt hmem (fun m _ hm => ?_), he hμ⟩
  exact pathProbability_ext fun I => (he hm I).trans (he hμ I).symm

end ISDE
