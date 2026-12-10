module

public import GLNSpde.Entire.RiderValkoLimitFinite
public import GLNSpde.Entire.HPLimitWeak
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! Weak stability with a continuous inverse-rank coordinate. This uses
fixed continuous martingale tests and the actual finite bracket error. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal Topology

namespace GLNSpde

open Draft

private instance : SecondCountableTopology Entire :=
  (Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding (Subtype.val : Entire → C(ℂ, ℂ))).secondCountableTopology
private instance : SecondCountableTopology (LPPlus) :=
  (Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding (Subtype.val : LPPlus → Entire)).secondCountableTopology
private instance : PseudoMetrizableSpace Entire :=
  (Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding (Subtype.val : Entire → C(ℂ, ℂ))).isInducing.pseudoMetrizableSpace
private instance : PseudoMetrizableSpace (LPPlus) :=
  (Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding (Subtype.val : LPPlus → Entire)).isInducing.pseudoMetrizableSpace

/-- Attach the inverse-rank coordinate by an ordinary product law and a
fixed continuous map; this proves joint weak continuity of the lift. -/
theorem rvLimitAugLaw_eq_product (u : ℝ) (μ : PathLaw (LPPlus)) :
    rvLimitAugLaw u μ = ((diracProba u).prod μ).map (fun q => rvLimitAugPath q.1 q.2) := by
  apply Subtype.ext
  change (μ : Measure (Path (LPPlus))).map (rvLimitAugPath u) =
    ((Measure.dirac u).prod (μ : Measure (Path (LPPlus)))).map (fun q => rvLimitAugPath q.1 q.2)
  rw [Measure.dirac_prod, Measure.map_map continuous_rvLimitAugPath.measurable measurable_prodMk_left]
  rfl

theorem continuous_rvLimitAugLaw : Continuous (fun q : ℝ × PathLaw (LPPlus) => rvLimitAugLaw q.1 q.2) := by
  simp_rw [rvLimitAugLaw_eq_product]
  exact (ProbabilityMeasure.continuous_map continuous_rvLimitAugPath).comp
    (ProbabilityMeasure.continuous_prod.comp
      ((continuous_diracProba.comp continuous_fst).prodMk continuous_snd))

/-- The supplied finite weak laws and polynomial weak limit identify the
exact limiting Rider–Valkó tests on the zero-inverse-rank lifted law. -/
theorem rvLimitAugLimit_martingales (ν : ℝ) {rank : ℕ → ℕ}
    (μN : (k : ℕ) → PathLaw (WPlus (rank k))) (hrank : ∀ k, rank k ≠ 0)
    (hRank : Tendsto (fun k => 1 / (rank k : ℝ)) atTop (𝓝 0))
    (hSDE : ∀ k, solvesSDE (μN k) (fun x i => x.1 i) (fun x i => rvItoDiffusion x.1 i)
      (fun x i => rvFiniteDrift ν x.1 i))
    (μ : PathLaw (LPPlus))
    (hμ : Tendsto (fun k => finiteGLPolynomialLaw (μN k)) atTop (𝓝 μ)) :
    (∀ z, isComplexLocalMartingale (rvLimitAugLaw 0 μ : Measure (Path RVApproxState)) pathFiltration
      (fun t p => (rvLimitAugResidualPath ν p t).1 z)) ∧
    (∀ z w, isComplexLocalMartingale (rvLimitAugLaw 0 μ : Measure (Path RVApproxState)) pathFiltration
      (rvLimitAugCompensatedBracket ν z w)) := by
  let νN (k : ℕ) := rvLimitAugLaw (1 / (rank k : ℝ)) (finiteGLPolynomialLaw (μN k))
  have hν : Tendsto νN atTop (𝓝 (rvLimitAugLaw 0 μ)) :=
    (continuous_rvLimitAugLaw.tendsto (0, μ)).comp (hRank.prodMk_nhds hμ)
  have hFin (k : ℕ) := rvLimitFiniteAugLaw_martingales ν (hrank k) (μN k) (hSDE k)
  have hM (k : ℕ) :
      (∀ z, isComplexLocalMartingale (νN k : Measure (Path RVApproxState)) pathFiltration
        (fun t p => (rvLimitAugResidualPath ν p t).1 z)) ∧
      (∀ z w, isComplexLocalMartingale (νN k : Measure (Path RVApproxState)) pathFiltration
        (rvLimitAugCompensatedBracket ν z w)) := by
    have he := congrArg (fun ν : PathLaw RVApproxState => (ν : Measure (Path RVApproxState)))
      (rvLimitFiniteAugLaw_eq (μN k))
    change ((μN k : Measure (Path (WPlus (rank k)))).map (fun p => (rvLimitFiniteAugState (rank k)).comp p)) =
      (νN k : Measure (Path RVApproxState)) at he
    simpa only [he] using hFin k

  constructor
  · intro z
    exact hp_complexLocalMartingale_of_weakLimit hν _ (continuous_rvLimitAugResidual_eval ν z)
      (fun t => measurable_rvLimitAugResidual_eval ν z t) (fun p => rvLimitAugResidualPath_zero ν p z)
      (fun k => (hM k).1 z)
  · intro z w
    exact hp_complexLocalMartingale_of_weakLimit hν _ (continuous_rvLimitAugCompensatedBracket ν z w)
      (measurable_rvLimitAugCompensatedBracket ν z w) (rvLimitAugCompensatedBracket_zero ν z w)
      (fun k => (hM k).2 z w)

end GLNSpde
