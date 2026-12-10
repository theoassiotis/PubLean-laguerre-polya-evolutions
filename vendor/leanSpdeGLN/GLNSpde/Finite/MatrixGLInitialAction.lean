module

public import GLNSpde.Finite.MatrixGLLawUniqueness
public import Mathlib.Topology.ContinuousMap.Algebra

/-! The unique matrix laws share a common identity-start coupling by left
multiplication of continuous paths. This is the finite Feller branch's
initial-data continuity adapter. -/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators NNReal ENNReal Topology

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde

open Draft

local instance actionMatrixSecondCountable (n : ℕ) : SecondCountableTopology (ComplexMatrix n) :=
  inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℂ))

local instance actionMatrixPseudoMetrizable (n : ℕ) : TopologicalSpace.PseudoMetrizableSpace (ComplexMatrix n) :=
  inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin n → Fin n → ℂ))

/-- Initial matrix multiplication on actual continuous matrix paths. -/
noncomputable def glMatrix_leftMulPath {n : ℕ} (A : ComplexMatrix n) (p : Path (ComplexMatrix n)) :
    Path (ComplexMatrix n) := (ContinuousMap.const Time A) * p

@[simp] theorem glMatrix_leftMulPath_apply {n : ℕ} (A : ComplexMatrix n)
    (p : Path (ComplexMatrix n)) (t : Time) : glMatrix_leftMulPath A p t = A * p t := rfl

/-- Joint continuity uses the original compact-open path-space topology. -/
theorem continuous_glMatrix_leftMulPath {n : ℕ} :
    Continuous (fun q : ComplexMatrix n × Path (ComplexMatrix n) => glMatrix_leftMulPath q.1 q.2) :=
  (ContinuousMap.continuous_const'.comp continuous_fst).mul continuous_snd

/-- Fixed initial multiplication is continuous on matrix path space. -/
theorem continuous_glMatrix_leftMulPath_fixed {n : ℕ} (A : ComplexMatrix n) :
    Continuous (glMatrix_leftMulPath A) :=
  continuous_glMatrix_leftMulPath.comp (continuous_const.prodMk continuous_id)

/-- Deterministic starting points transform by exact left matrix multiplication. -/
theorem startsAt_glMatrix_leftMul {n : ℕ} (A C : ComplexMatrix n)
    {μ : PathLaw (ComplexMatrix n)} (hμ : startsAt μ C) :
    startsAt (μ.map (glMatrix_leftMulPath A)) (A*C) := by
  change ∀ᵐ p ∂(μ : Measure (Path (ComplexMatrix n))).map (glMatrix_leftMulPath A), p 0 = A*C
  rw [ae_map_iff (continuous_glMatrix_leftMulPath_fixed A).measurable.aemeasurable]
  · exact hμ.mono fun p hp => by simp only [glMatrix_leftMulPath_apply, hp]
  · exact measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const

/-- The right-multiplicative weak matrix equation is preserved by any fixed
invertible initial multiplier, in the exact receiving path-law definition. -/
theorem solvesGLMatrix_leftMul {n : ℕ} (A : ComplexMatrix n) (hA : IsUnit A)
    {θ : ℝ} {μ : PathLaw (ComplexMatrix n)} (hμ : solvesGLMatrix θ μ) :
    solvesGLMatrix θ (μ.map (glMatrix_leftMulPath A)) := by
  rcases hμ with ⟨Ω, m, P, F, Y, B, hY, hmap, hYa, hB, hYu, hYI⟩
  let Z := fun ω => glMatrix_leftMulPath A (Y ω)
  have hL : Measurable (glMatrix_leftMulPath A) := (continuous_glMatrix_leftMulPath_fixed A).measurable
  have hZ : Measurable Z := hL.comp hY
  have hZa (t) : Measurable[F t] (fun ω => Z ω t) :=
    (continuous_const.mul continuous_id : Continuous (fun M : ComplexMatrix n => A*M)).measurable.comp (hYa t)
  have hYc : ∀ᵐ ω ∂(P : Measure Ω), Continuous (fun t => Y ω t) :=
    Eventually.of_forall fun ω => (Y ω).continuous
  have hraw (i j) (T : Time) : TendstoInMeasure (P : Measure Ω)
      (fun q => rawGLMatrixItoSum (fun t ω => Y ω t) (fun a t ω => B a ω t) i j T q) atTop
      (fun ω => Y ω T i j - Y ω 0 i j - timeIntegral (fun t => (θ : ℂ) * Y ω t i j) T) :=
    (hYI i j T).congr (fun q => Eventually.of_forall fun ω =>
      (rawGLMatrixItoSum_eq Y B i j T q ω).symm) EventuallyEq.rfl
  have hMI := rawGLMatrix_leftMul_equation A θ (fun t ω => Y ω t) (fun a t ω => B a ω t)
    (fun t => (hYa t).mono (F.le t) le_rfl)
    (fun a t => (hB.2.2.2.1 a t).mono (F.le t) le_rfl) hYc hraw
  refine ⟨Ω, m, P, F, Z, B, hZ, ?_, hZa, hB, hYu.mono (fun ω h t => hA.mul (h t)), ?_⟩
  · change (P : Measure Ω).map Z = (μ : Measure (Path (ComplexMatrix n))).map (glMatrix_leftMulPath A)
    rw [← hmap, Measure.map_map hL hY]
    rfl
  · intro i j T
    apply (hMI i j T).congr
    · intro q
      exact Eventually.of_forall fun ω => by
        rw [← rawGLMatrixItoSum_eq Z B i j T q ω]
        rfl
    · exact EventuallyEq.rfl

/-- Every unique initial-A matrix law is the continuous left-multiplication
image of any identity-start matrix law, on one common probability space. -/
theorem glMatrix_law_eq_leftMul_identity {n : ℕ} {θ : ℝ}
    (A : ComplexMatrix n) (hA : IsUnit A) {μ ν : PathLaw (ComplexMatrix n)}
    (hμ0 : startsAt μ 1) (hμ : solvesGLMatrix θ μ)
    (hν0 : startsAt ν A) (hν : solvesGLMatrix θ ν) :
    ν = μ.map (glMatrix_leftMulPath A) := by
  have h0 : startsAt (μ.map (glMatrix_leftMulPath A)) A := by
    simpa only [Matrix.mul_one] using startsAt_glMatrix_leftMul A 1 hμ0
  exact glMatrix_law_unique A hν0 hν h0 (solvesGLMatrix_leftMul A hA hμ)

/-- The common initial-matrix coupling is weakly continuous on the full
compact-open matrix path space. This establishes continuous initial-data
dependence; the C₀ semigroup and Markov conclusions are separate obligations. -/
theorem continuous_glMatrix_leftMul_laws {n : ℕ} (μ : PathLaw (ComplexMatrix n)) :
    Continuous (fun A : ComplexMatrix n => μ.map (glMatrix_leftMulPath A)) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
  intro f
  have hc : Continuous (fun A : ComplexMatrix n =>
      ∫ p, f (glMatrix_leftMulPath A p) ∂(μ : Measure (Path (ComplexMatrix n)))) := by
    apply continuous_of_dominated
      (bound := fun _ : Path (ComplexMatrix n) => ‖f‖)
    · intro A
      exact (f.continuous.measurable.comp (continuous_glMatrix_leftMulPath_fixed A).measurable).aestronglyMeasurable
    · intro A
      exact Eventually.of_forall fun p => f.norm_coe_le_norm (glMatrix_leftMulPath A p)
    · exact integrable_const ‖f‖
    · exact Eventually.of_forall fun p => f.continuous.comp
        (continuous_glMatrix_leftMulPath.comp (continuous_id.prodMk continuous_const))
  convert hc using 1
  funext A
  exact integral_map (continuous_glMatrix_leftMulPath_fixed A).measurable.aemeasurable
    f.continuous.measurable.aestronglyMeasurable

end GLNSpde
