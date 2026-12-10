import ISDE.Finite.MatrixAffineFeller
import Mathlib.Probability.Kernel.Composition.Prod

/-! The direct Markov kernel construction for the affine matrix formula.
The semigroup calculation reduces to the joint law of the past state
and the independent restart parameters. -/

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder Matrix.Norms.L2Operator NNReal ProbabilityTheory

namespace ISDE.Finite

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

abbrev PositiveMatrixAffineParameters (N : ℕ) := ComplexMatrix N × PositiveHermitian N

/-- Evaluation of the affine formula with its initial point and its sampled parameters. -/
noncomputable def matrixAffineEvaluate
    (p : PositiveHermitian N × PositiveMatrixAffineParameters N) : PositiveHermitian N :=
  positiveHermitianAffine p.2.1 p.2.2 p.1

theorem continuous_matrixAffineEvaluate :
    Continuous (@matrixAffineEvaluate N) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  have hK : Continuous (fun p : PositiveHermitian N × PositiveMatrixAffineParameters N => p.2.1) :=
    continuous_fst.comp continuous_snd
  have hH : Continuous (fun p : PositiveHermitian N × PositiveMatrixAffineParameters N =>
      (p.1.val : ComplexMatrix N)) := continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)
  have hJ : Continuous (fun p : PositiveHermitian N × PositiveMatrixAffineParameters N =>
      (p.2.2.val : ComplexMatrix N)) := continuous_subtype_val.comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
  change Continuous (fun p : PositiveHermitian N × PositiveMatrixAffineParameters N =>
    ((positiveHermitianAffine p.2.1 p.2.2 p.1).val : ComplexMatrix N))
  simp only [positiveHermitianAffine_coe]
  exact (hK.matrix_mul (hH.add hJ)).matrix_mul hK.matrix_conjTranspose

/-- A probability law of affine parameters gives a kernel on the nonnegative
Hermitian cone, in the exact matrix coordinates of the paper. -/
noncomputable def positiveMatrixAffineKernel (μ : Measure (PositiveMatrixAffineParameters N)) :
    Kernel (PositiveHermitian N) (PositiveHermitian N) :=
  (Kernel.id ×ₖ Kernel.const (PositiveHermitian N) μ).map matrixAffineEvaluate

instance positiveMatrixAffineKernel_isMarkov (μ : Measure (PositiveMatrixAffineParameters N))
    [IsProbabilityMeasure μ] : IsMarkovKernel (positiveMatrixAffineKernel μ) :=
  Kernel.IsMarkovKernel.map _ continuous_matrixAffineEvaluate.measurable

theorem positiveMatrixAffineKernel_apply (μ : Measure (PositiveMatrixAffineParameters N))
    [IsFiniteMeasure μ] (H : PositiveHermitian N) :
    positiveMatrixAffineKernel μ H = μ.map (fun q => matrixAffineEvaluate (H,q)) := by
  have hm := (continuous_matrixAffineEvaluate (N := N)).measurable
  have hEval : Measurable (fun q : PositiveMatrixAffineParameters N => matrixAffineEvaluate (H,q)) :=
    hm.comp (measurable_const.prodMk measurable_id)
  ext A hA
  rw [positiveMatrixAffineKernel, Kernel.map_apply' _ hm _ hA,
    Kernel.id_prod_apply' _ _ (hm hA), Kernel.const_apply, Measure.map_apply hEval hA]
  rfl

/-- The actual additive kernel identity follows from the literal affine
composition and the independent future parameter law. -/
theorem positiveMatrixAffineKernel_add_of_restart
    (qₛ qₜ qₛₜ qnew : Ω → PositiveMatrixAffineParameters N)
    (hs : Measurable qₛ) (ht : Measurable qₜ) (hst : Measurable qₛₜ) (hn : Measurable qnew)
    (hlaw : P.map qnew = P.map qₜ) (hind : IndepFun qₛ qnew P)
    (hcomp : ∀ᵐ w ∂P, ∀ H : PositiveHermitian N,
      matrixAffineEvaluate (H,qₛₜ w) = matrixAffineEvaluate
        (matrixAffineEvaluate (H,qₛ w),qnew w)) :
    positiveMatrixAffineKernel (P.map qₛₜ) =
      positiveMatrixAffineKernel (P.map qₜ) ∘ₖ positiveMatrixAffineKernel (P.map qₛ) := by
  let E := PositiveHermitian N
  let W := PositiveMatrixAffineParameters N
  have he : Measurable (@matrixAffineEvaluate N) := continuous_matrixAffineEvaluate.measurable
  let : IsProbabilityMeasure (P.map qₛ) := (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure (P.map qₜ) := (Measure.isProbabilityMeasure_map_iff ht.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure (P.map qₛₜ) := (Measure.isProbabilityMeasure_map_iff hst.aemeasurable).2 inferInstance
  ext H S hS
  let U (w : Ω) : E := matrixAffineEvaluate (H,qₛ w)
  have hU : Measurable U := he.comp (measurable_const.prodMk hs)
  have hi : IndepFun U qnew P :=
    hind.comp (he.comp (measurable_const.prodMk measurable_id)) measurable_id
  have hJoint : P.map (fun w => (U w, qnew w)) = (P.map U).prod (P.map qnew) :=
    hi.map_prod_eq_prod_map_map hU.aemeasurable hn.aemeasurable
  have hEval (X : E) : Measurable (fun q : W => matrixAffineEvaluate (X,q)) :=
    he.comp (measurable_const.prodMk measurable_id)
  rw [positiveMatrixAffineKernel_apply, Measure.map_map (hEval H) hst]
  have hL : ((fun q : W => matrixAffineEvaluate (H,q)) ∘ qₛₜ) =ᵐ[P]
      matrixAffineEvaluate ∘ (fun w => (U w,qnew w)) :=
    hcomp.mono fun _ hw => hw H
  rw [Measure.map_congr hL, ← Measure.map_map he (hU.prodMk hn), hJoint, hlaw,
    Measure.map_apply he hS, Measure.prod_apply (he hS), Kernel.comp_apply' _ _ _ hS,
    positiveMatrixAffineKernel_apply, Measure.map_map (hEval H) hs]
  apply lintegral_congr
  intro X
  rw [positiveMatrixAffineKernel_apply, Measure.map_apply (hEval X) hS]
  rfl

end ISDE.Finite
