import ISDE.Probability.SkorokhodPartitions
import ISDE.Probability.SkorokhodSampler
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! The common sample maps give the exact coupling law on the sequence
and limit values. Portmanteau supplies the inputs at every partition cell. -/

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

namespace ISDE.Skorokhod

/-- Weak convergence gives convergence of the real probabilities of every
cell of a partition tree whose frontiers are null for the limiting law. -/
theorem tendsto_cellProbability {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] (P : PartitionTree E)
    {ν : ℕ → ProbabilityMeasure E} {μ : ProbabilityMeasure E}
    (h : Tendsto ν atTop (𝓝 μ)) (hfrontier : ∀ p, μ.toMeasure (frontier (P.cell p)) = 0)
    (p : List ℕ) :
    Tendsto (fun n => (ν n).toMeasure.real (P.cell p)) atTop
      (𝓝 (μ.toMeasure.real (P.cell p))) :=
  (ENNReal.tendsto_toReal (measure_ne_top μ.toMeasure (P.cell p))).comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h (hfrontier p))

/-- Package almost sure convergence on a common source probability space
into a coupling with exactly the indicated joint-law marginals. -/
theorem coupling_of_samples {E Ω : Type*} [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q]
    (ν : ℕ → ProbabilityMeasure E) (μ : ProbabilityMeasure E)
    (f : ℕ → Ω → E) (g : Ω → E)
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (hν : ∀ n, Q.map (f n) = (ν n).toMeasure) (hμ : Q.map g = μ.toMeasure)
    (ha : ∀ᵐ u ∂Q, Tendsto (fun n => f n u) atTop (𝓝 (g u))) :
    ∃ c : ProbabilityMeasure ((ℕ → E) × E),
      (∀ n, c.map (fun p => p.1 n) = ν n) ∧ c.map Prod.snd = μ ∧
      ∀ᵐ p ∂c.toMeasure, Tendsto p.1 atTop (𝓝 p.2) := by
  let F (u : Ω) : (ℕ → E) × E := (fun n => f n u, g u)
  have hF : Measurable F := (measurable_pi_iff.mpr hf).prodMk hg
  let c : ProbabilityMeasure ((ℕ → E) × E) :=
    ⟨Q.map F, (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance⟩
  refine ⟨c, ?_, ?_, ?_⟩
  · intro n
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    change (Q.map F).map (fun p => p.1 n) = _
    have hEval : Measurable (fun p : (ℕ → E) × E => p.1 n) :=
      (measurable_pi_apply n).comp measurable_fst
    rw [Measure.map_map hEval hF]
    exact hν n
  · apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    change (Q.map F).map Prod.snd = _
    rw [Measure.map_map measurable_snd hF]
    exact hμ
  · have hS : MeasurableSet {p : (ℕ → E) × E | Tendsto p.1 atTop (𝓝 p.2)} :=
      measurableSet_tendsto_fun (fun n => (measurable_pi_apply n).comp measurable_fst)
        measurable_snd
    exact (ae_map_iff hF.aemeasurable hS).mpr ha

/-- Skorokhod representation for weak convergence of probability laws on a
Polish space, in the exact joint-law form. -/
theorem exists_coupling_of_weak_tendsto {E : Type*} [TopologicalSpace E]
    [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (ν : ℕ → ProbabilityMeasure E) (μ : ProbabilityMeasure E)
    (h : Tendsto ν atTop (𝓝 μ)) :
    ∃ c : ProbabilityMeasure ((ℕ → E) × E),
      (∀ n, c.map (fun p => p.1 n) = ν n) ∧ c.map Prod.snd = μ ∧
      ∀ᵐ p ∂c.toMeasure, Tendsto p.1 atTop (𝓝 p.2) := by
  letI := upgradeIsCompletelyMetrizable E
  letI : Nonempty E := nonempty_of_isProbabilityMeasure μ.toMeasure
  obtain ⟨P, hP⟩ := exists_partitionTree_null_frontier μ.toMeasure
  exact coupling_of_samples ν μ (fun n => P.sample (ν n).toMeasure) (P.sample μ.toMeasure)
    (fun n => P.measurable_sample (ν n).toMeasure) (P.measurable_sample μ.toMeasure)
    (fun n => P.map_sample (ν n).toMeasure) (P.map_sample μ.toMeasure)
    (P.ae_tendsto_sample (fun n => (ν n).toMeasure) μ.toMeasure (tendsto_cellProbability P h hP))

end ISDE.Skorokhod
