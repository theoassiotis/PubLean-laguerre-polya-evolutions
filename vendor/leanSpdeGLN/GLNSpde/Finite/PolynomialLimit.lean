module

public import GLNSpde.Finite.Proposition217
public import GLNSpde.Stochastic.LocalMartingaleWeakLimit
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! The martingale-identification step of Proposition 2.18. The weak path
limit is an explicit input, supplied by the positive boundary path theorem
and the canonical-product homeomorphism in the paper. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal Topology

namespace GLNSpde

open Draft

private instance : SecondCountableTopology Entire :=
  (Topology.IsEmbedding.subtypeVal :
    Topology.IsEmbedding (Subtype.val : Entire → C(ℂ, ℂ))).secondCountableTopology

private instance : SecondCountableTopology LPPlus :=
  (Topology.IsEmbedding.subtypeVal :
    Topology.IsEmbedding (Subtype.val : LPPlus → Entire)).secondCountableTopology

private instance : PseudoMetrizableSpace Entire :=
  (Topology.IsEmbedding.subtypeVal :
    Topology.IsEmbedding (Subtype.val : Entire → C(ℂ, ℂ))).isInducing.pseudoMetrizableSpace

private instance : PseudoMetrizableSpace LPPlus :=
  (Topology.IsEmbedding.subtypeVal :
    Topology.IsEmbedding (Subtype.val : LPPlus → Entire)).isInducing.pseudoMetrizableSpace

private theorem continuous_glResidual_joint_eval (θ : ℝ) (z : ℂ) :
    Continuous (fun q : Path LPPlus × Time => (glResidualPath θ q.1 q.2).1 z) :=
  ((continuous_eval_const z).comp continuous_subtype_val).comp (continuous_glResidualAt θ)

private theorem continuous_glCompensatedBracket_joint (θ : ℝ) (z w : ℂ) :
    Continuous (fun q : Path LPPlus × Time => glCompensatedBracket θ z w q.2 q.1) := by
  have hD : Continuous (fun f : LPPlus => covariationDensity f.1.1 z w) :=
    continuous_covariationDensity_entire.comp
      (continuous_subtype_val.prodMk (show Continuous (fun _ : LPPlus => (z, w)) from continuous_const))
  exact ((continuous_glResidual_joint_eval θ z).mul (continuous_glResidual_joint_eval θ w)).sub
    (continuous_path_timeIntegral hD)

private theorem complexLocalMartingale_of_weakLimit {μ : PathLaw LPPlus} {μN : ℕ → PathLaw LPPlus}
    (hμ : Tendsto μN atTop (𝓝 μ)) (X : Process (Path LPPlus) ℂ)
    (hX : Continuous (fun q : Path LPPlus × Time => X q.2 q.1))
    (hXa : ∀ t, Measurable[pathFiltration t] (X t)) (hX0 : ∀ p, X 0 p = 0)
    (hn : ∀ n, isComplexLocalMartingale (μN n : Measure _) pathFiltration X) :
    isComplexLocalMartingale (μ : Measure _) pathFiltration X := by
  have step (f : ℂ →L[ℝ] ℝ)
      (hf : ∀ n, isLocalMartingale (μN n : Measure _) pathFiltration (fun t p => f (X t p))) :
      isLocalMartingale (μ : Measure _) pathFiltration (fun t p => f (X t p)) := by
    let Y (p : Path LPPlus) : Path ℝ :=
      ⟨fun t => f (X t p), (f.continuous.comp hX).comp (continuous_const.prodMk continuous_id)⟩
    have hY : Continuous Y := ContinuousMap.continuous_of_continuous_uncurry _ (f.continuous.comp hX)
    exact isLocalMartingale_of_weakLimit hμ Y hY (fun t => f.continuous.measurable.comp (hXa t))
      (fun p => by change f (X 0 p) = 0; rw [hX0, map_zero]) hf
  exact ⟨step Complex.reCLM (fun n => (hn n).1), step Complex.imCLM (fun n => (hn n).2)⟩

/-- Any weak compact-open path limit of the finite GL polynomial laws
solves the GL SPDE, with the literal residual and compensated bilinear
bracket in the limiting canonical filtration. -/
theorem glSPDE_of_weakLimit_finiteGLPolynomialLaw_of_ranks (θ : ℝ) {μ : PathLaw LPPlus}
    {rank : ℕ → ℕ} (μN : (n : ℕ) → PathLaw (WPlus (rank n)))
    (hSDE : ∀ n, solvesSDE (μN n) (fun x i => x.1 i) (fun x i => x.1 i)
      (fun x i => glFiniteDrift θ x.1 i))
    (hμ : Tendsto (fun n => finiteGLPolynomialLaw (μN n)) atTop (𝓝 μ)) :
    solvesSPDE Subtype.val μ (glDrift θ) 1 := by
  have hN (n : ℕ) := finiteGLPolynomialLaw_isSPDEMartingale θ (μN n) (hSDE n)
  refine ⟨glResidualPath θ, (continuous_glResidualPath θ).measurable, ?_, ?_, ?_⟩
  · refine Eventually.of_forall fun p t z => ?_
    rw [glResidualPath_eval]
    ring
  · intro z
    exact complexLocalMartingale_of_weakLimit hμ (fun t p => (glResidualPath θ p t).1 z)
      (continuous_glResidual_joint_eval θ z) (fun t => measurable_glResidual_eval θ t z)
      (fun p => glResidualPath_eval_zero θ p z) (fun n => (hN n).2.2.1 z)
  · intro z w
    simp only [Complex.ofReal_one, one_mul]
    exact complexLocalMartingale_of_weakLimit hμ (glCompensatedBracket θ z w)
      (continuous_glCompensatedBracket_joint θ z w) (measurable_glCompensatedBracket θ z w)
      (fun p => glCompensatedBracket_zero θ p z w) (fun n => by
        change isComplexLocalMartingale (finiteGLPolynomialLaw (μN n) : Measure (Path LPPlus))
          pathFiltration (fun t p => (glResidualPath θ p t).1 z * (glResidualPath θ p t).1 w -
            timeIntegral (fun r => covariationDensity (p r).1.1 z w) t)
        simpa only [Complex.ofReal_one, one_mul] using (hN n).2.2.2 z w)

theorem glSPDE_of_weakLimit_finiteGLPolynomialLaw (θ : ℝ) {μ : PathLaw LPPlus}
    (μN : (n : ℕ) → PathLaw (WPlus n))
    (hSDE : ∀ n, solvesSDE (μN n) (fun x i => x.1 i) (fun x i => x.1 i)
      (fun x i => glFiniteDrift θ x.1 i))
    (hμ : Tendsto (fun n => finiteGLPolynomialLaw (μN n)) atTop (𝓝 μ)) :
    solvesSPDE Subtype.val μ (glDrift θ) 1 :=
  glSPDE_of_weakLimit_finiteGLPolynomialLaw_of_ranks (rank := id) θ μN hSDE hμ

end GLNSpde
