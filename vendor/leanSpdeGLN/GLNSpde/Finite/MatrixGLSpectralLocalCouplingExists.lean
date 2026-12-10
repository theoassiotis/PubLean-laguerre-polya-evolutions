module

public import GLNSpde.Finite.MatrixGLSpectralLocalCoupling

/-! The local coupling requires no displayed frame, chart, smooth test,
positive denominator floor, or log cutoff choice. Those are all constructed
from the actual compact spectral stratum in checked earlier leaves. -/

@[expose] public section
open Filter Set MeasureTheory ProbabilityTheory Matrix InterlacingDiffusions
open scoped BigOperators NNReal ENNReal Topology
namespace GLNSpde
open Draft
section Source
variable {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : MatrixDriver n → Time → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (F : Filtration Time mΩ) (hBa : ∀ a, StronglyAdapted F (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω-B a s ω) inferInstance) (F s) P)
    (M : Process Ω (ComplexMatrix n)) (hMa : StronglyAdapted F M)
    (hMc : ∀ ω, Continuous (fun t => M t ω))
    (m : ℕ) (T : Time)

variable
    (hcross : ∀ a b, a ≠ b → ∀ s t, s ≤ t →
      IndepFun (fun ω => B a t ω-B a s ω) (fun ω => B b t ω-B b s ω) P)
    (hjoint : ∀ a b, a ≠ b → ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => (B a t ω-B a s ω,B b t ω-B b s ω)) inferInstance) (F s) P)

include hB hBa hind hMa hMc hcross hjoint in
/-- The fixed-stratum actual/global strict coupling with all smooth chart
and log cutoff choices discharged by checked compact extensions. -/
theorem glMatrix_actualEdgeLog_exists_strictReference_onCompactPrefix (θ : ℝ) (x : StrictY n)
    (hzero : ∀ᵐ ω ∂P, glGramCoordinates M 0 ω ∈ spectralChartCompactStratum n m)
    (hinit : ∀ᵐ ω ∂P, spectralChartEdgeLogProcess M 0 ω = x.val)
    (hMI : ∀ j k S, TendstoInMeasure P (fun q => rawGLMatrixItoSum M B j k S q) atTop
      (fun ω => M S ω j k-M 0 ω j k-timeIntegral (fun t => (θ:ℂ)*M t ω j k) S)) :
    ∃ G : Set Ω, MeasurableSet G ∧ (∀ᵐ ω ∂P, ω ∈ G) ∧
      ∃ Y : G → Path (StrictY n), Measurable Y ∧
        (P.comap (Subtype.val : G → Ω)).map Y = (strictLogPathLaw θ x : Measure (Path (StrictY n))) ∧
          ∀ᵐ (ω : G) ∂(P.comap (Subtype.val : G → Ω)), ∀ S : Time,
            S/4 ≤ spectralChartStratumExit M m T ω →
              spectralChartEdgeLogProcess M S ω = (Y ω S).val := by
  obtain ⟨g,ε,hε,hg,hchart⟩ := spectralChartCompactStratum_noise_chart n m
  have hs := fun z hz => (spectralChartCompactStratum_simple_positive (n := n) (m := m) z hz).1
  have hp := fun z hz => (spectralChartCompactStratum_simple_positive (n := n) (m := m) z hz).2
  choose l hl hlc hlchart using fun i : Fin n =>
    spectralChartLogEigenvalue_exists_compact_extension (spectralChartCompactStratum n m)
      (isCompact_spectralChartCompactStratum n m) hs hp i.rev
  exact glMatrix_actualEdgeLog_exists_strictReference_onStratumPrefix B hB F hBa hind M hMa hMc m T
    g (fun i => (hg i).1.of_le (by simp)) ε hε hcross hjoint hchart hzero θ x
    l (fun i => (hl i).of_le (by simp)) hlchart hinit hMI

end Source
end GLNSpde
