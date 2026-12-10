module

public import GLNSpde.Finite.MatrixGLSpectralEdgeComparison
public import GLNSpde.Finite.MatrixGLRawStrictReference

/-! Actual local coupling of the normalized matrix spectrum with the global
strict canonical particle reference on precisely the constructed Brownian
basis. This proves comparison through a fixed compact exit; it does not yet
assert global exhaustion or identification of the full matrix spectral law. -/

@[expose] public section
open Filter Set MeasureTheory ProbabilityTheory Matrix InterlacingDiffusions
open scoped BigOperators NNReal ENNReal Topology
open InterlacingDiffusions.Stochastic
namespace GLNSpde
open Draft
set_option backward.isDefEq.respectTransparency false
section Source
variable {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : MatrixDriver n → Time → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (F : Filtration Time mΩ) (hBa : ∀ a, StronglyAdapted F (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω-B a s ω) inferInstance) (F s) P)
    (M : Process Ω (ComplexMatrix n)) (hMa : StronglyAdapted F M)
    (hMc : ∀ ω, Continuous (fun t => M t ω))
    (m : ℕ) (T : Time)
    (g : Fin n → (MatrixDriver n → ℝ) → ℝ) (hg : ∀ i, ContDiff ℝ 2 (g i))
    (ε : Fin n → ℝ) (hε : ∀ i, 0 < ε i)




variable
    (hcross : ∀ a b, a ≠ b → ∀ s t, s ≤ t →
      IndepFun (fun ω => B a t ω-B a s ω) (fun ω => B b t ω-B b s ω) P)
    (hjoint : ∀ a b, a ≠ b → ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => (B a t ω-B a s ω,B b t ω-B b s ω)) inferInstance) (F s) P)
    (hchart : ∀ w ∈ spectralChartCompactStratum n m,
      Function.Injective (fun j => spectralChartEigenvalue j w) ∧
        ∀ i, ε i ≤ spectralChartEigenvalue i w ∧ g i =ᶠ[𝓝 w] spectralChartEigenvalue i)
    (hzero : ∀ᵐ ω ∂P, glGramCoordinates M 0 ω ∈ spectralChartCompactStratum n m)




include hB hBa hind hMa hMc hg hε hcross hjoint hchart hzero in
/-- The actual edge spectrum and a genuine global canonical strict reference
agree on the entire closed compact prefix. Reference existence, law, driving
Brownian properties, and pathwise uniqueness are all derived. -/
theorem glMatrix_actualEdgeLog_exists_strictReference_onStratumPrefix (θ : ℝ) (x : StrictY n)
    (l : Fin n → (MatrixDriver n → ℝ) → ℝ) (hl : ∀ i, ContDiff ℝ 2 (l i))
    (hlchart : ∀ i w, w ∈ spectralChartCompactStratum n m →
      l i =ᶠ[𝓝 w] (fun z => Real.log (spectralChartEigenvalue i.rev z)))
    (hinit : ∀ᵐ ω ∂P, spectralChartEdgeLogProcess M 0 ω = x.val)
    (hMI : ∀ j k S, TendstoInMeasure P (fun q => rawGLMatrixItoSum M B j k S q) atTop
      (fun ω => M S ω j k-M 0 ω j k-timeIntegral (fun t => (θ:ℂ)*M t ω j k) S)) :
    ∃ G : Set Ω, MeasurableSet G ∧ (∀ᵐ ω ∂P, ω ∈ G) ∧
      ∃ Y : G → Path (StrictY n), Measurable Y ∧
        (P.comap (Subtype.val : G → Ω)).map Y = (strictLogPathLaw θ x : Measure (Path (StrictY n))) ∧
          ∀ᵐ (ω : G) ∂(P.comap (Subtype.val : G → Ω)), ∀ S : Time,
            S/4 ≤ spectralChartStratumExit M m T ω →
              spectralChartEdgeLogProcess M S ω = (Y ω S).val := by
  let D := spectralChartEdgeBrownianVector B hB F hBa hind M hMa hMc m T g hg ε hε
  have hDb (i : Fin n) : IsBrownianReal (fun t ω => D t ω i) P :=
    spectralChartEdgeBrownianVector_brownian B hB F hBa hind M hMa hMc m T g hg ε hε
      hcross hjoint hchart hzero i
  obtain ⟨G,hG,hfull,Y,hYm,hYlaw,hYeq⟩ := matrix_rawBrownian_exists_strictReference
    (matrixQuarterFiltration F) (fun i t ω => D t ω i) hDb
    (fun i => spectralChartEdgeBrownianVector_adapted B hB F hBa hind M hMa hMc m T g hg ε hε i)
    (spectralChartEdgeBrownianVector_independent B hB F hBa hind M hMa hMc m T g hg ε hε
      hcross hjoint hchart hzero)
    (fun s t hst => spectralChartEdgeBrownianVector_vector_increment_indep B hB F hBa hind M hMa hMc
      m T g hg ε hε hcross hjoint hchart hzero hst) θ x
  have hMP := fullMeasureTrace_inclusion P G hG hfull
  have hActual := ae_all_iff.mpr fun i =>
    glMatrix_leftGram_actualEdgeLogSDE_onStratumPrefix B hB F hBa hind M hMa hMc m T g hg ε hε
      hcross hjoint hchart hzero θ i (l i) (hl i) (hlchart i) hMI
  have hDz : ∀ᵐ ω ∂P, ∀ i, D 0 ω i = 0 :=
    ae_all_iff.mpr fun i => (hDb i).toIsPreBrownianReal.eval_zero_ae_eq_zero
  refine ⟨G,hG,hfull,Y,hYm,hYlaw,?_⟩
  filter_upwards [hYeq,hMP.quasiMeasurePreserving.ae hActual,
    hMP.quasiMeasurePreserving.ae hzero,hMP.quasiMeasurePreserving.ae hinit,
    hMP.quasiMeasurePreserving.ae hDz] with ω hY hA h0 hI hZ
  let τ := spectralChartStratumExit M m T ω.val
  have hR : (4*τ)/4 = τ := by ring
  have hprefix := spectralChartEdgeLogProcess_eq_reference_onPrefix θ M m T ω.val (hMc ω.val) h0
    (4*τ) (by rw [hR]) (Y ω) (fun t i => D t ω i)
    (hI.trans (congrArg Subtype.val hY.1).symm)
    (fun t ht i => hA i t ((by gcongr : t/4 ≤ (4*τ)/4).trans_eq hR))
    (fun t _ i => by
      have hh := hY.2 i t
      have hi0 := congrArg (fun z : StrictY n => z.val i) hY.1
      rw [hZ i] at hh
      linarith)
  intro S hS
  apply hprefix S
  have hh := (div_le_iff₀ (by norm_num : (0:Time) < 4)).mp hS
  simpa only [mul_comm] using hh

end Source
end GLNSpde
