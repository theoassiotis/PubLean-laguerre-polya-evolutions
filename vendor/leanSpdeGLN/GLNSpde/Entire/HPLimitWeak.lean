module

public import GLNSpde.Entire.HPLimitFinite
public import GLNSpde.Stochastic.LocalMartingaleWeakLimit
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
private instance : SecondCountableTopology (LP (1 / 2)) :=
  (Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding (Subtype.val : LP (1 / 2) → Entire)).secondCountableTopology
private instance : PseudoMetrizableSpace Entire :=
  (Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding (Subtype.val : Entire → C(ℂ, ℂ))).isInducing.pseudoMetrizableSpace
private instance : PseudoMetrizableSpace (LP (1 / 2)) :=
  (Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding (Subtype.val : LP (1 / 2) → Entire)).isInducing.pseudoMetrizableSpace

/-- Attach the inverse-rank coordinate by an ordinary product law and a
fixed continuous map; this proves joint weak continuity of the lift. -/
theorem hpAugLaw_eq_product (u : ℝ) (μ : PathLaw (LP (1 / 2))) :
    hpAugLaw u μ = ((diracProba u).prod μ).map (fun q => hpAugPath q.1 q.2) := by
  apply Subtype.ext
  change (μ : Measure (Path (LP (1 / 2)))).map (hpAugPath u) =
    ((Measure.dirac u).prod (μ : Measure (Path (LP (1 / 2))))).map (fun q => hpAugPath q.1 q.2)
  rw [Measure.dirac_prod, Measure.map_map continuous_hpAugPath.measurable measurable_prodMk_left]
  rfl

theorem continuous_hpAugLaw : Continuous (fun q : ℝ × PathLaw (LP (1 / 2)) => hpAugLaw q.1 q.2) := by
  simp_rw [hpAugLaw_eq_product]
  exact (ProbabilityMeasure.continuous_map continuous_hpAugPath).comp
    (ProbabilityMeasure.continuous_prod.comp
      ((continuous_diracProba.comp continuous_fst).prodMk continuous_snd))

/-- The fixed continuous real/imaginary tests pass to a weak path limit. -/
theorem hp_complexLocalMartingale_of_weakLimit
    {S : Type} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S] [PseudoMetrizableSpace S]
    {μ : PathLaw S} {μN : ℕ → PathLaw S} (hμ : Tendsto μN atTop (𝓝 μ))
    (X : Process (Path S) ℂ) (hX : Continuous (fun q : Path S × Time => X q.2 q.1))
    (hXa : ∀ t, Measurable[pathFiltration t] (X t)) (hX0 : ∀ p, X 0 p = 0)
    (hn : ∀ n, isComplexLocalMartingale (μN n : Measure (Path S)) pathFiltration X) :
    isComplexLocalMartingale (μ : Measure (Path S)) pathFiltration X := by
  have step (L : ℂ →L[ℝ] ℝ)
      (hL : ∀ n, isLocalMartingale (μN n : Measure (Path S)) pathFiltration (fun t p => L (X t p))) :
      isLocalMartingale (μ : Measure (Path S)) pathFiltration (fun t p => L (X t p)) := by
    let Y (p : Path S) : Path ℝ :=
      ⟨fun t => L (X t p),
        Continuous.comp (g := fun q : Path S × Time => L (X q.2 q.1))
          (f := fun t : Time => (p, t)) (L.continuous.comp hX) (continuous_const.prodMk continuous_id)⟩
    have hY : Continuous Y := ContinuousMap.continuous_of_continuous_uncurry _ (L.continuous.comp hX)
    exact isLocalMartingale_of_weakLimit hμ Y hY (fun t => L.continuous.measurable.comp (hXa t))
      (fun p => by change L (X 0 p) = 0; rw [hX0, map_zero]) hL
  exact ⟨step Complex.reCLM (fun n => (hn n).1), step Complex.imCLM (fun n => (hn n).2)⟩

/-- The supplied finite weak laws and polynomial weak limit identify the
exact limiting Cauchy tests on the zero-inverse-rank lifted law. -/
theorem hpAugLimit_martingales (s : ℂ) {rank : ℕ → ℕ}
    (μN : (k : ℕ) → PathLaw (W (rank k))) (hrank : ∀ k, rank k ≠ 0)
    (hRank : Tendsto (fun k => 1 / (rank k : ℝ)) atTop (𝓝 0))
    (hSDE : ∀ k, solvesSDE (μN k) (fun x i => x.1 i) (fun x i => hpFiniteDiffusion x.1 i)
      (fun x i => hpFiniteDrift s x.1 i))
    (μ : PathLaw (LP (1 / 2)))
    (hμ : Tendsto (fun k => finiteSignedPolynomialLaw (μN k)) atTop (𝓝 μ)) :
    (∀ z, isComplexLocalMartingale (hpAugLaw 0 μ : Measure (Path HPApproxState)) pathFiltration
      (fun t p => (hpAugResidualPath s p t).1 z)) ∧
    (∀ z w, isComplexLocalMartingale (hpAugLaw 0 μ : Measure (Path HPApproxState)) pathFiltration
      (hpAugCompensatedBracket s z w)) := by
  let νN (k : ℕ) := hpAugLaw (1 / (rank k : ℝ)) (finiteSignedPolynomialLaw (μN k))
  have hν : Tendsto νN atTop (𝓝 (hpAugLaw 0 μ)) :=
    (continuous_hpAugLaw.tendsto (0, μ)).comp (hRank.prodMk_nhds hμ)
  have hFin (k : ℕ) := hpFiniteAugLaw_martingales s (hrank k) (μN k) (hSDE k)
  have hM (k : ℕ) :
      (∀ z, isComplexLocalMartingale (νN k : Measure (Path HPApproxState)) pathFiltration
        (fun t p => (hpAugResidualPath s p t).1 z)) ∧
      (∀ z w, isComplexLocalMartingale (νN k : Measure (Path HPApproxState)) pathFiltration
        (hpAugCompensatedBracket s z w)) := by
    have he := congrArg (fun ν : PathLaw HPApproxState => (ν : Measure (Path HPApproxState)))
      (hpFiniteAugLaw_eq (μN k))
    change ((μN k : Measure (Path (W (rank k)))).map (fun p => (hpFiniteAugState (rank k)).comp p)) =
      (νN k : Measure (Path HPApproxState)) at he
    simpa only [he] using hFin k

  constructor
  · intro z
    exact hp_complexLocalMartingale_of_weakLimit hν _ (continuous_hpAugResidual_eval s z)
      (fun t => measurable_hpAugResidual_eval s z t) (fun p => hpAugResidualPath_zero s p z)
      (fun k => (hM k).1 z)
  · intro z w
    exact hp_complexLocalMartingale_of_weakLimit hν _ (continuous_hpAugCompensatedBracket s z w)
      (measurable_hpAugCompensatedBracket s z w) (hpAugCompensatedBracket_zero s z w)
      (fun k => (hM k).2 z w)

end GLNSpde
