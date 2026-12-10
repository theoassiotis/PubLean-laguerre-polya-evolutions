import ISDE.Finite.MatrixGramEquilibrium
import ISDE.Intertwiners.BoundaryEquilibrium
import ISDE.Intertwiners.PhysicalPositiveBoundary

/-! Equilibrium of the finite spectral and positive boundary semigroups,
represented respectively by the half-Gram laws and their coherent boundary law. -/

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory Topology ZeroAtInfty

namespace ISDE

private theorem isInvariant_of_lawAfter_tendsto {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] [PolishSpace E] [LocallyCompactSpace E]
    {Q : MarkovSemigroup E} (hF : IsFeller Q) (m : ProbabilityMeasure E)
    (hConv : ∀ ν, Tendsto (Q.lawAfter ν) atTop (𝓝 m)) : IsInvariant Q m := by
  intro s
  letI := Q.markov s
  apply measure_ext_of_integral_c0
  intro f
  let g := hF.operator s f
  have he (t : Time) : (∫ x, g x ∂(Q.lawAfter m t : Measure E)) =
      ∫ x, f x ∂(Q.lawAfter m (t+s) : Measure E) := by
    change (∫ x, c0Kernel (Q.kernel s) (hF.1 s) f x ∂(Q.lawAfter m t : Measure E)) = _
    rw [integral_c0Kernel_measure_comp (Q.kernel s) (hF.1 s), MarkovSemigroup.coe_lawAfter,
      Measure.comp_assoc, MarkovSemigroup.coe_lawAfter, Q.add]
  have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hConv m) g.toBCF).congr he
  have hShift : Tendsto (fun t : Time => t+s) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right s.coe_nonneg) tendsto_id
  have hs := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hConv m) f.toBCF).comp hShift
  exact (integral_c0Kernel_measure_comp (Q.kernel s) (hF.1 s) m f).symm.trans
    (tendsto_nhds_unique ht hs)

private theorem eq_of_isInvariant_of_lawAfter_tendsto {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] [PolishSpace E]
    {Q : MarkovSemigroup E} (m : ProbabilityMeasure E)
    (hConv : ∀ ν, Tendsto (Q.lawAfter ν) atTop (𝓝 m)) (ν : ProbabilityMeasure E)
    (hInv : IsInvariant Q ν) : ν = m := by
  have ht : Tendsto (Q.lawAfter ν) atTop (𝓝 ν) :=
    tendsto_const_nhds.congr fun t => ProbabilityMeasure.toMeasure_injective (hInv t).symm
  exact tendsto_nhds_unique ht (hConv ν)

namespace Finite

variable {N : ℕ}

theorem finiteMatrixEigenvalueSemigroup_lawAfter_tendsto_halfGramEquilibrium (η : ℝ)
    (hN : 0 < N) (hη : -1 < η) (ν : ProbabilityMeasure (WFin N)) :
    Tendsto ((finiteMatrixEigenvalueSemigroup η N).lawAfter ν) atTop
      (𝓝 (finiteMatrixHalfGramEquilibrium η N hN hη)) :=
  lawAfter_tendsto_of_point_tendsto (isFeller_finiteMatrixEigenvalueSemigroup η N) _
    (finiteMatrixEigenvalueSemigroup_tendsto_halfGramEquilibrium η hN hη) ν

theorem finiteMatrixHalfGramEquilibrium_isInvariant (η : ℝ) (hN : 0 < N) (hη : -1 < η) :
    IsInvariant (finiteMatrixEigenvalueSemigroup η N) (finiteMatrixHalfGramEquilibrium η N hN hη) :=
  isInvariant_of_lawAfter_tendsto (isFeller_finiteMatrixEigenvalueSemigroup η N) _
    (finiteMatrixEigenvalueSemigroup_lawAfter_tendsto_halfGramEquilibrium η hN hη)

theorem finiteMatrixHalfGramEquilibrium_eq_of_isInvariant (η : ℝ) (hN : 0 < N) (hη : -1 < η)
    (ν : ProbabilityMeasure (WFin N)) (hInv : IsInvariant (finiteMatrixEigenvalueSemigroup η N) ν) :
    ν = finiteMatrixHalfGramEquilibrium η N hN hη :=
  eq_of_isInvariant_of_lawAfter_tendsto _
    (finiteMatrixEigenvalueSemigroup_lawAfter_tendsto_halfGramEquilibrium η hN hη) ν hInv

end Finite

open ISDE.Finite

/-- The normalized finite Gram laws are coherent by finite intertwining
and by uniqueness of the finite invariant probabilities. -/
noncomputable def inverseLaguerreHalfGramCoherentFamily (η : ℝ) (hη : -1 < η) :
    CoherentFamily (E := fun n => WFin (n+1)) positiveDALink := by
  let m (n : ℕ) := finiteMatrixHalfGramEquilibrium η (n+1) (Nat.succ_pos n) hη
  refine ⟨m, fun n => ?_⟩
  let ν := (positiveDALink n ∘ₘ (m (n+1) : Measure (WFin (n+2)))).toProbabilityMeasure
  have hInv : IsInvariant (finiteMatrixEigenvalueSemigroup η (n+1)) ν := by
    intro t
    change (finiteMatrixEigenvalueSemigroup η (n+1)).kernel t ∘ₘ
      (positiveDALink n ∘ₘ (m (n+1) : Measure (WFin (n+2)))) =
        positiveDALink n ∘ₘ (m (n+1) : Measure (WFin (n+2)))
    rw [Measure.comp_assoc, ← finiteMatrixEigenvalueSemigroup_intertwines η n t,
      ← Measure.comp_assoc, finiteMatrixHalfGramEquilibrium_isInvariant η (Nat.succ_pos (n+1)) hη t]
  exact congrArg ProbabilityMeasure.toMeasure
    (finiteMatrixHalfGramEquilibrium_eq_of_isInvariant η (Nat.succ_pos n) hη ν hInv)

/-- The probability on the enhanced positive state space corresponding to
the coherent family of finite Gram equilibrium laws. -/
noncomputable def inverseLaguerreBoundaryHalfGramEquilibrium (η : ℝ) (hη : -1 < η) :
    ProbabilityMeasure OmegaPlus :=
  positiveOrbitalProbabilityBoundary.identify.symm (inverseLaguerreHalfGramCoherentFamily η hη)

theorem inverseLaguerreBoundaryHalfGramEquilibrium_link (η : ℝ) (hη : -1 < η) (n : ℕ) :
    positiveBoundaryLink n ∘ₘ
      (inverseLaguerreBoundaryHalfGramEquilibrium η hη : Measure OmegaPlus) =
      (finiteMatrixHalfGramEquilibrium η (n+1) (Nat.succ_pos n) hη : Measure (WFin (n+1))) := by
  let B := positiveOrbitalProbabilityBoundary
  change B.link n ∘ₘ _ = _
  rw [← B.identify_apply, inverseLaguerreBoundaryHalfGramEquilibrium, MeasurableEquiv.apply_symm_apply]
  rfl

theorem inverseLaguerreBoundarySemigroup_lawAfter_tendsto_halfGramEquilibrium (η : ℝ) (hη : -1 < η)
    (ν : ProbabilityMeasure OmegaPlus) :
    Tendsto ((inverseLaguerreBoundarySemigroup η).lawAfter ν) atTop
      (𝓝 (inverseLaguerreBoundaryHalfGramEquilibrium η hη)) :=
  positiveOrbitalProbabilityBoundary.tendsto_boundary_lawAfter
    (fun n => finiteMatrixEigenvalueSemigroup η (n+1)) (finiteMatrixEigenvalueSemigroup_intertwines η)
    preservesC0_positiveBoundaryLink (inverseLaguerreHalfGramCoherentFamily η hη)
    (fun ρ n => finiteMatrixEigenvalueSemigroup_lawAfter_tendsto_halfGramEquilibrium η
      (Nat.succ_pos n) hη (ρ.val n)) ν

theorem inverseLaguerreBoundaryHalfGramEquilibrium_isInvariant (η : ℝ) (hη : -1 < η) :
    IsInvariant (inverseLaguerreBoundarySemigroup η) (inverseLaguerreBoundaryHalfGramEquilibrium η hη) :=
  isInvariant_of_lawAfter_tendsto (isFeller_inverseLaguerreBoundarySemigroup η) _
    (inverseLaguerreBoundarySemigroup_lawAfter_tendsto_halfGramEquilibrium η hη)

theorem inverseLaguerreBoundaryHalfGramEquilibrium_eq_of_isInvariant (η : ℝ) (hη : -1 < η)
    (ν : ProbabilityMeasure OmegaPlus) (hInv : IsInvariant (inverseLaguerreBoundarySemigroup η) ν) :
    ν = inverseLaguerreBoundaryHalfGramEquilibrium η hη :=
  eq_of_isInvariant_of_lawAfter_tendsto _
    (inverseLaguerreBoundarySemigroup_lawAfter_tendsto_halfGramEquilibrium η hη) ν hInv

end ISDE
