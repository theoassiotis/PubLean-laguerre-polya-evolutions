module

public import GLNSpde.Boundary.PositiveGLEvolution
public import OrbitalBeta.Foundations.FellerWeakLimits

/-! Actual all-rank downward positive Haar projections and their GL
intertwining, for the projection approximation argument in ISDE §2. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
namespace GLNSpde
open Draft OrbitalBeta.Draft OrbitalBeta.Foundations

/-- The true iterated closed Haar corner, from paper rank k+m+1 to k+1.
The value m=0 is exactly the identity; there is no extra rank scaling here. -/
def glPositiveDownRowKernel (k : ℕ) : (m : ℕ) → Kernel (WPlus (k+m+1)) (WPlus (k+1))
  | 0 => Kernel.id
  | m+1 => glPositiveDownRowKernel k m ∘ₖ glClosedOrbitalLink (k+m)

instance glPositiveDownRowKernel_markov (k : ℕ) :
    (m : ℕ) → IsMarkovKernel (glPositiveDownRowKernel k m)
  | 0 => by unfold glPositiveDownRowKernel; infer_instance
  | m+1 => by
      have := glPositiveDownRowKernel_markov k m
      unfold glPositiveDownRowKernel
      infer_instance

private theorem bind_map_preserving {A B C D : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] (μ : Measure A) (K : Kernel A B) (L : Kernel C D)
    {f : A → C} {g : B → D} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ x, L (f x) = (K x).map g) :
    (μ.map f).bind L = (μ.bind K).map g := by
  rw [Measure.bind_map hf.aemeasurable L.aemeasurable, Measure.map_bind K.aemeasurable hg.aemeasurable]
  exact Measure.bind_congr_right (ae_of_all _ h)

/-- Every iterated positive Haar projection has exactly the checked signed
iterated Dixon–Anderson law after forgetting its nonnegative carrier. -/
theorem glPositiveDownRowKernel_map_signed (k m : ℕ) (x : WPlus (k+m+1)) :
    (glPositiveDownRowKernel k m x).map glOrbitalRow =
      downRowKernel (OrbitalBeta.dixonAnderson (.finite glOrbitalTheta)) k m (glOrbitalRow x) := by
  induction m with
  | zero =>
      rw [glPositiveDownRowKernel, downRowKernel, Kernel.id_apply, Kernel.id_apply,
        Measure.map_dirac' continuous_glOrbitalRow.measurable]
  | succ m ih =>
      rw [glPositiveDownRowKernel, downRowKernel, Kernel.comp_apply, Kernel.comp_apply,
        ← bind_map_preserving _ (glPositiveDownRowKernel k m)
          (downRowKernel (OrbitalBeta.dixonAnderson (.finite glOrbitalTheta)) k m)
          continuous_glOrbitalRow.measurable continuous_glOrbitalRow.measurable
          (fun y => (ih y).symm), glClosedOrbitalLink_map_signed]

/-- Exact all-rank intertwining of the actual finite GL semigroups. -/
theorem glPositiveDownRowKernel_intertwines (θ : ℝ) (k m : ℕ) (t : Time) :
    glPositiveDownRowKernel k m ∘ₖ closedGLTransitionKernel θ t =
      closedGLTransitionKernel θ t ∘ₖ glPositiveDownRowKernel k m := by
  induction m with
  | zero => simp only [glPositiveDownRowKernel, Kernel.id_comp, Kernel.comp_id]
  | succ m ih =>
      rw [glPositiveDownRowKernel, Kernel.comp_assoc, closedGLTransitionKernel_intertwining,
        ← Kernel.comp_assoc, ih, Kernel.comp_assoc]

/-- The all-rank Haar projection of a row, as an actual probability. -/
def glPositiveFiniteOrbitalLaw (k m : ℕ) (x : WPlus (k+m+1)) : ProbabilityMeasure (WPlus (k+1)) :=
  (glPositiveDownRowKernel k m x).toProbabilityMeasure

/-- Weak continuity of the actual all-rank Haar corner probabilities. -/
theorem continuous_glPositiveDownRowKernel (k m : ℕ) :
    Continuous (fun x : WPlus (k+m+1) => (glPositiveDownRowKernel k m x).toProbabilityMeasure) := by
  induction m with
  | zero =>
      change Continuous (diracProba : WPlus (k+1) → ProbabilityMeasure (WPlus (k+1)))
      exact continuous_diracProba
  | succ m ih =>
      have h := (continuous_comp_probabilityMeasure (glPositiveDownRowKernel k m) ih).comp
        (continuous_glClosedOrbitalLink (k+m))
      exact h

private theorem positivePart_comp_glOrbitalRow (n : ℕ) :
    glOrbitalPositivePart ∘ glOrbitalRow = (id : WPlus n → WPlus n) := by
  funext x
  apply Subtype.ext
  funext i
  exact max_eq_left (x.property.2 i)

/-- The actual positive projected law is precisely the positive restriction
of the signed orbital row law, at the identical finite source index. -/
theorem glPositiveFiniteOrbitalLaw_eq_signed (a : (n : ℕ) → WPlus (n+1)) (k m : ℕ) :
    glPositiveFiniteOrbitalLaw k m (a (k+m)) =
      (orbitalRowLaw (.finite glOrbitalTheta) k m (fun n => glOrbitalRow (a n))).map glOrbitalPositivePart := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, orbitalRowLaw_coe_eq_downRowKernel,
    ← glPositiveDownRowKernel_map_signed, Measure.map_map continuous_glOrbitalPositivePart.measurable
      continuous_glOrbitalRow.measurable, positivePart_comp_glOrbitalRow, Measure.map_id]
  rfl

/-- Positive initial enhanced convergence gives the exact pure Haar corner
limit at every fixed lower rank. -/
theorem glPositiveFiniteOrbitalLaw_tendsto (a : (n : ℕ) → WPlus (n+1)) (v : UpsilonPlus)
    (ha : Tendsto (fun n => positiveEmbedding (a n).val) atTop (𝓝 v.val)) (k : ℕ) :
    Tendsto (fun m => glPositiveFiniteOrbitalLaw k m (a (k+m))) atTop
      (𝓝 (glPositiveOrbitalBoundaryLink k v).toProbabilityMeasure) := by
  have ht := (ProbabilityMeasure.continuous_map continuous_glOrbitalPositivePart).tendsto
    (lawRowMarginals (glOrbitalBoundary.pure (positiveOrbitalParameter v)) k)
  have he : (lawRowMarginals (glOrbitalBoundary.pure (positiveOrbitalParameter v)) k).map glOrbitalPositivePart =
      (glPositiveOrbitalBoundaryLink k v).toProbabilityMeasure := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    change _ = glPositiveOrbitalBoundaryLink k v
    rw [glPositiveOrbitalBoundaryLink, Kernel.map_apply _ continuous_glOrbitalPositivePart.measurable,
      Kernel.comap_apply, glSignedOrbitalBoundaryLink_apply]
  simpa only [Function.comp_def, ← he, glPositiveFiniteOrbitalLaw_eq_signed] using ht.comp (glPositiveOrbitalRowLaw_tendsto a v ha k)

/-- The same all-rank Haar projections carry the boundary pure laws to
one another, as actual Markov kernels. -/
theorem glPositiveDownRowKernel_boundary_coherent (k m : ℕ) :
    glPositiveDownRowKernel k m ∘ₖ glPositiveOrbitalBoundaryLink (k+m) = glPositiveOrbitalBoundaryLink k := by
  induction m with
  | zero => simp only [glPositiveDownRowKernel, Nat.add_zero, Kernel.id_comp]
  | succ m ih =>
      rw [glPositiveDownRowKernel, Kernel.comp_assoc]
      have h := congrArg (fun K : Kernel UpsilonPlus (WPlus (k+m+1)) => glPositiveDownRowKernel k m ∘ₖ K)
        (glPositiveOrbitalBoundaryLink_coherent (k+m))
      exact h.trans ih

end GLNSpde
