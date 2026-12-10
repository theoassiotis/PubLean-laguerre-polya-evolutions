module

public import OrbitalBeta.Foundations.FellerWeakLimits
public import OrbitalBeta.Foundations.OrbitalPrefixTopology
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.DiracProba

/-! The actual finite orbital-prefix kernels are Feller, including their
fixed top row. Hence weak convergence of top-row laws implies weak convergence
of the full finite-prefix laws. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace OrbitalBeta.Foundations
open Draft

/-- A finite backward product of Feller links, with its upper row appended,
is itself Feller. -/
theorem continuous_finiteOrbital_probabilityMeasure (K : Links)
    [∀ n, IsMarkovKernel (K n)]
    (hK : ∀ n, Continuous (fun b : Row (n+2) => (K n b).toProbabilityMeasure)) :
    ∀ n, Continuous (fun b : Row (n+1) => (finiteOrbital K n b).toProbabilityMeasure) := by
  intro n
  induction n with
  | zero =>
      change Continuous (fun b : Row 1 => diracProba ((), b))
      exact continuous_diracProba.comp
        (continuous_const.prodMk continuous_id : Continuous (fun b : Row 1 => ((), b)))
  | succ n ih =>
      have : IsMarkovKernel (finiteOrbital K (n+1)) := finiteOrbital_isMarkov K (n+1)
      have hleft : Continuous (fun b : Row (n+2) =>
          ((finiteOrbital K n ∘ₖ K n) b).toProbabilityMeasure) := by
        simpa only [Function.comp_def, Measure.coe_toProbabilityMeasure, Kernel.comp_apply] using
          (continuous_comp_probabilityMeasure (finiteOrbital K n) ih).comp (hK n)
      have hprod := ProbabilityMeasure.continuous_prod.comp
        (hleft.prodMk (continuous_diracProba :
          Continuous (diracProba : Row (n+2) → ProbabilityMeasure (Row (n+2)))))
      have heq : (fun b : Row (n+2) => (finiteOrbital K (n+1) b).toProbabilityMeasure) =
          (fun b : Row (n+2) =>
            (((finiteOrbital K n ∘ₖ K n) b).toProbabilityMeasure).prod (diracProba b)) := by
        funext b
        apply ProbabilityMeasure.toMeasure_injective
        simp only [Measure.coe_toProbabilityMeasure, ProbabilityMeasure.toMeasure_prod]
        rw [finiteOrbital_succ, Kernel.prod_apply, Kernel.id_apply]
        rfl
      rw [heq]
      exact hprod

/-- The constructed orbital-beta finite-prefix law depends weakly
continuously on its upper row, for all theta and all weak row chambers. -/
theorem continuous_orbitalBetaPrefix_probabilityMeasure (θ : Theta) (n : ℕ) :
    Continuous (fun b : Row (n+1) => (orbitalBetaPrefix θ n b).toProbabilityMeasure) :=
  continuous_finiteOrbital_probabilityMeasure (dixonAnderson θ) (dixonAnderson_feller θ) n

/-- Weak convergence of top-row laws gives weak convergence of the actual
full finite orbital-prefix laws, without any extra Feller hypothesis. -/
theorem tendsto_orbitalBetaPrefixMeasure_probabilityMeasure (θ : Theta) (n : ℕ)
    {I : Type*} {l : Filter I}
    {μs : I → ProbabilityMeasure (Row (n+1))} {μ : ProbabilityMeasure (Row (n+1))}
    (hμ : Tendsto μs l (𝓝 μ)) :
    Tendsto (fun i => (orbitalBetaPrefixMeasure θ n (μs i : Measure (Row (n+1)))).toProbabilityMeasure)
      l (𝓝 (orbitalBetaPrefixMeasure θ n (μ : Measure (Row (n+1)))).toProbabilityMeasure) :=
  tendsto_comp_probabilityMeasure (orbitalBetaPrefix θ n)
    (continuous_orbitalBetaPrefix_probabilityMeasure θ n) hμ

end OrbitalBeta.Foundations
