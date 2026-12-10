module

public import GLNSpde.Finite.MatrixGLBrownianFamilyTrace
public import GLNSpde.Finite.StrictGLStrong

/-! A global strict canonical reference on the very same raw Brownian
sample paths, after measurable full-measure restriction. This discharges
reference existence and its law; comparison with a localized matrix spectrum
is a separate deterministic uniqueness step. -/

@[expose] public section
open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
namespace GLNSpde
open Draft

/-- On the exact full trace of a supplied raw Brownian vector there is a
global continuous strict reference, with its checked canonical law and its
all-time equation driven by those original raw paths. -/
theorem matrix_rawBrownian_exists_strictReference {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (F : Filtration Time mΩ) (B : Fin n → Time → Ω → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P) (hBa : ∀ i, StronglyAdapted F (B i))
    (hpath : iIndepFun (fun i ω t => B i t ω) P)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω i => B i t ω-B i s ω) inferInstance) (F s) P)
    (θ : ℝ) (x : StrictY n) :
    ∃ G : Set Ω, MeasurableSet G ∧ (∀ᵐ ω ∂P, ω ∈ G) ∧
      ∃ Y : G → Path (StrictY n), Measurable Y ∧
        (P.comap (Subtype.val : G → Ω)).map Y = (strictLogPathLaw θ x : Measure (Path (StrictY n))) ∧
          ∀ᵐ ω ∂(P.comap (Subtype.val : G → Ω)), Y ω 0 = x ∧ ∀ i t,
            (Y ω t).val i-x.val i-timeIntegral (fun r => glLogParticleDrift θ (Y ω r).val i) t =
              B i t ω-B i 0 ω := by
  obtain ⟨G,hG,hfull,C,hC,hCB⟩ := matrix_rawBrownian_exists_pathFamily F B hB hBa hpath hind
  haveI : IsProbabilityMeasure (P.comap (Subtype.val : G → Ω)) :=
    fullMeasureTrace_probability G hG hfull
  refine ⟨G,hG,hfull,strictLogStrongPath θ x C,measurable_strictLogStrongPath hC θ x,
    strictLogStrongPath_law hC θ x,?_⟩
  filter_upwards [strictLogStrongEval_equation hC θ x,strictLogStrongEval_ae_eq_path hC θ x]
    with ω heq hversion
  constructor
  · rw [← hversion 0]
    exact strictLogStrongEval_initial θ x ω
  · intro i t
    have hi := heq.2 i t
    simp_rw [hversion] at hi
    simpa only [hCB] using hi

end GLNSpde
