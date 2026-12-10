module

public import MatrixBougerol.PicardLawTransportBrownian
public import LaguerreEvolution.Internal.AdaptedTimePrimitive
public import LaguerreEvolution.Internal.VectorPicardGlobalLimit

/-!
Literal measurable path operations used by the Picard law induction.
The ordinary time primitive and global Picard limit are the existing limsup
of actual finite sums and actual iterates, respectively. These results say
nothing about a universal stochastic-integral map.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal

namespace MatrixBougerol.PicardLawTransportMaps

/-- The existing ordinary primitive is measurable as a map of its entire
real input path, including on paths where the sums fail to converge. -/
theorem measurable_timePrimitive_path :
    Measurable (fun f : ℝ≥0 → ℝ =>
      fun T => adaptedTimePrimitive (fun t (g : ℝ≥0 → ℝ) => g t) T f) := by
  apply Measurable.of_eval
  intro T
  apply Measurable.limsup
  intro k
  apply Finset.measurable_fun_sum
  intro i hi
  exact (measurable_pi_apply _).mul_const _

/-- Whole-path law transport for the actual ordinary primitive, retaining
any jointly known real observation field. -/
theorem timePrimitive_joint_identDistrib
    {Ω Ω' κ : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {Q : Measure Ω'}
    (K : ℝ≥0 → Ω → ℝ) (L : ℝ≥0 → Ω' → ℝ)
    (R : Ω → κ → ℝ) (S : Ω' → κ → ℝ)
    (h : IdentDistrib (fun ω => ((fun t => K t ω), R ω))
      (fun ω => ((fun t => L t ω), S ω)) P Q) :
    IdentDistrib (fun ω => ((fun t => adaptedTimePrimitive K t ω), R ω))
      (fun ω => ((fun t => adaptedTimePrimitive L t ω), S ω)) P Q := by
  exact h.comp (u := fun z : (ℝ≥0 → ℝ) × (κ → ℝ) =>
    ((fun t => adaptedTimePrimitive (fun s (f : ℝ≥0 → ℝ) => f s) t z.1), z.2))
    ((measurable_timePrimitive_path.comp measurable_fst).prodMk measurable_snd)

/-- A continuous coordinate coefficient applied to a path is measurable in
the product sigma algebra. No sample-path regularity is required here. -/
theorem measurable_coefficient_path {d : ℕ} (f : (Fin d → ℝ) → ℝ)
    (hf : Continuous f) :
    Measurable (fun x : ℝ≥0 → Fin d → ℝ => fun t => f (x t)) :=
  Measurable.of_eval fun t => hf.measurable.comp (measurable_pi_apply t)

/-- The already constructed global Picard limit is a literal measurable
map of the whole iterate sequence, not a separately chosen solution. -/
theorem measurable_globalLimit_path (d : ℕ) :
    Measurable (fun x : ℕ → ℝ≥0 → Fin d → ℝ =>
      fun t => vectorPicardGlobalLimit (fun k s (y : ℕ → ℝ≥0 → Fin d → ℝ) => y k s) t x) := by
  apply Measurable.of_eval
  intro t
  apply Measurable.of_eval
  intro i
  apply Measurable.limsup
  intro k
  exact (measurable_pi_apply i).comp
    ((measurable_pi_apply t).comp (measurable_pi_apply (k + 1)))

/-- Equal joint laws of actual complete Picard sequences give equal laws
of their actual limsup limits, retaining arbitrary real observations. -/
theorem globalLimit_joint_identDistrib
    {Ω Ω' κ : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {Q : Measure Ω'} (d : ℕ)
    (X : ℕ → ℝ≥0 → Ω → Fin d → ℝ) (Y : ℕ → ℝ≥0 → Ω' → Fin d → ℝ)
    (R : Ω → κ → ℝ) (S : Ω' → κ → ℝ)
    (h : IdentDistrib (fun ω => ((fun k t => X k t ω), R ω))
      (fun ω => ((fun k t => Y k t ω), S ω)) P Q) :
    IdentDistrib (fun ω => ((fun t => vectorPicardGlobalLimit X t ω), R ω))
      (fun ω => ((fun t => vectorPicardGlobalLimit Y t ω), S ω)) P Q := by
  exact h.comp (u := fun z : (ℕ → ℝ≥0 → Fin d → ℝ) × (κ → ℝ) =>
    ((fun t => vectorPicardGlobalLimit
      (fun k s (y : ℕ → ℝ≥0 → Fin d → ℝ) => y k s) t z.1), z.2))
    (((measurable_globalLimit_path d).comp measurable_fst).prodMk measurable_snd)

end MatrixBougerol.PicardLawTransportMaps
