module

public import GLNSpde.Finite.MatrixGLSpectralEdgeLogSDE
public import GLNSpde.Finite.MatrixGLTimeLogComparison

/-! Deterministic same-driver comparison of the actual source-normalized
log spectrum with any global strict reference. All regularity, strict order,
and drift integrability on the literal compact prefix are derived. -/

@[expose] public section
open Filter Set MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped BigOperators NNReal ENNReal Topology
namespace GLNSpde
open Draft

/-- The actual edge log spectrum is continuous on every live compact prefix. -/
theorem spectralChartEdgeLogProcess_continuousOn {n : ℕ} {Ω : Type}
    (M : Process Ω (ComplexMatrix n)) (m : ℕ) (T : Time) (ω : Ω)
    (hMc : Continuous (fun t => M t ω))
    (hzero : glGramCoordinates M 0 ω ∈ spectralChartCompactStratum n m)
    (R : Time) (hR : R/4 ≤ spectralChartStratumExit M m T ω) :
    ContinuousOn (fun t => spectralChartEdgeLogProcess M t ω) (Icc 0 R) := by
  apply continuousOn_pi.mpr
  intro i
  have hv : Continuous (fun t : Time => (glMatrix_sortedGram (M (t/4) ω)).1 i.rev) :=
    (continuous_apply i.rev).comp (continuous_subtype_val.comp
      (continuous_glMatrix_sortedGram.comp (hMc.comp (continuous_id.div_const 4))))
  have hl : ContinuousOn (fun t : Time => Real.log ((glMatrix_sortedGram (M (t/4) ω)).1 i.rev)) (Icc 0 R) :=
    hv.continuousOn.log (fun t ht =>
      ((spectralChartStratumExit_prefix_simple_positive M m T ω hMc hzero (t/4)
        ((by gcongr; exact ht.2 : t/4 ≤ R/4).trans hR)).2 i.rev).ne')
  exact hl.sub (by fun_prop)

/-- The actual edge logs are strictly increasing on the entire closed live
prefix, including its compact exit endpoint. -/
theorem spectralChartEdgeLogProcess_strictMono {n : ℕ} {Ω : Type}
    (M : Process Ω (ComplexMatrix n)) (m : ℕ) (T : Time) (ω : Ω)
    (hMc : Continuous (fun t => M t ω))
    (hzero : glGramCoordinates M 0 ω ∈ spectralChartCompactStratum n m)
    (S : Time) (hS : S/4 ≤ spectralChartStratumExit M m T ω) :
    StrictMono (spectralChartEdgeLogProcess M S ω) := by
  have hh := spectralChartStratumExit_prefix_simple_positive M m T ω hMc hzero (S/4) hS
  exact spectralChart_strictMono_reversed_log _ (glMatrix_sortedGram (M (S/4) ω)).2.1 hh.1 hh.2 _

/-- Once both checked equations use the same additive driver, the actual
normalized spectrum equals the strict reference throughout the live prefix. -/
theorem spectralChartEdgeLogProcess_eq_reference_onPrefix {n : ℕ} {Ω : Type}
    (θ : ℝ) (M : Process Ω (ComplexMatrix n)) (m : ℕ) (T : Time) (ω : Ω)
    (hMc : Continuous (fun t => M t ω))
    (hzero : glGramCoordinates M 0 ω ∈ spectralChartCompactStratum n m)
    (R : Time) (hR : R/4 ≤ spectralChartStratumExit M m T ω)
    (Y : Path (StrictY n)) (noise : Time → Fin n → ℝ)
    (hinit : spectralChartEdgeLogProcess M 0 ω = (Y 0).val)
    (hactual : ∀ t ≤ R, ∀ i,
      spectralChartEdgeLogProcess M t ω i-spectralChartEdgeLogProcess M 0 ω i =
        noise t i+timeIntegral (fun r => glLogParticleDrift θ (spectralChartEdgeLogProcess M r ω) i) t)
    (href : ∀ t ≤ R, ∀ i, (Y t).val i-(Y 0).val i =
      noise t i+timeIntegral (fun r => glLogParticleDrift θ (Y r).val i) t) :
    ∀ t ≤ R, spectralChartEdgeLogProcess M t ω = (Y t).val := by
  apply matrix_log_prefix_unique_time θ _ _ noise R
    (spectralChartEdgeLogProcess_continuousOn M m T ω hMc hzero R hR)
    (continuous_subtype_val.comp Y.continuous).continuousOn
    (fun t ht => spectralChartEdgeLogProcess_strictMono M m T ω hMc hzero t
      ((by gcongr : t/4 ≤ R/4).trans hR))
    (fun t _ => (Y t).property) hactual href hinit

end GLNSpde
