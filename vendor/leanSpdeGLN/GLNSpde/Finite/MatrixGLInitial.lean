module

public import GLNSpde.Finite.MatrixGLTrace
import Mathlib.Tactic.Ring

/-! Deterministic initial-matrix adapters for the actual right-multiplicative
GL Brownian construction. -/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators NNReal ENNReal Topology
open MatrixBougerol.FiniteBrownianFiltration
open InterlacingDiffusions.Stochastic

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde

open Draft

/-- Left multiplication of the initial matrix passes exactly through each
finite right-multiplicative stochastic mesh. -/
theorem rawGLMatrixItoSum_leftMul {n : ℕ} {Ω : Type} (A : ComplexMatrix n)
    (M : Process Ω (ComplexMatrix n)) (B : MatrixDriver n → Time → Ω → ℝ)
    (i j : Fin n) (T : Time) (m : ℕ) (ω : Ω) :
    rawGLMatrixItoSum (fun t ω => A * M t ω) B i j T m ω =
      ∑ l, A i l * rawGLMatrixItoSum M B l j T m ω := by
  simp only [rawGLMatrixItoSum, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  calc
    _ = ∑ k ∈ Finset.range (2^m), ∑ l, ∑ h,
      A i l * (M (grid T m k) ω l h *
        (Complex.mk (B (h,j,false) (grid T m (k+1)) ω) (B (h,j,true) (grid T m (k+1)) ω) -
          Complex.mk (B (h,j,false) (grid T m k) ω) (B (h,j,true) (grid T m k) ω))) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
    _ = _ := Finset.sum_comm

/-- The deterministic matrix drift has the same exact left-multiplication
compatibility as the finite stochastic mesh. -/
theorem timeIntegral_matrix_leftMul {n : ℕ} (A : ComplexMatrix n)
    (M : Time → ComplexMatrix n) (hM : Continuous M) (θ : ℝ) (i j : Fin n) (T : Time) :
    timeIntegral (fun t => (θ : ℂ) * (A * M t) i j) T =
      ∑ k, A i k * timeIntegral (fun t => (θ : ℂ) * M t k j) T := by
  unfold timeIntegral
  simp_rw [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum]
  · apply intervalIntegral.integral_congr
    intro x _
    simp only [Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  · intro k _
    exact ((continuous_const.mul (continuous_const.mul
      ((continuous_apply j).comp ((continuous_apply k).comp hM)))).comp
        continuous_real_toNNReal).intervalIntegrable _ _

/-- Complete matrix residuals, including their drift integrals, pass through
a fixed left initial multiplier. -/
theorem matrixResidual_leftMul {n : ℕ} (A : ComplexMatrix n)
    (M : Time → ComplexMatrix n) (hM : Continuous M) (θ : ℝ) (i j : Fin n) (T : Time) :
    (A * M T) i j - (A * M 0) i j -
      timeIntegral (fun t => (θ : ℂ) * (A * M t) i j) T =
      ∑ k, A i k * (M T k j - M 0 k j - timeIntegral (fun t => (θ : ℂ) * M t k j) T) := by
  rw [timeIntegral_matrix_leftMul A M hM θ i j T]
  simp only [Matrix.mul_apply, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]

/-- The actual dyadic weak matrix equation is preserved by a deterministic
left multiplier; no moment or amplitude bound is imposed. -/
theorem rawGLMatrix_leftMul_equation {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (A : ComplexMatrix n) (θ : ℝ)
    (M : Process Ω (ComplexMatrix n)) (B : MatrixDriver n → Time → Ω → ℝ)
    (hMm : ∀ t, Measurable (M t)) (hBm : ∀ a t, Measurable (B a t))
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (hMI : ∀ i j T, TendstoInMeasure P (fun m => rawGLMatrixItoSum M B i j T m) atTop
      (fun ω => M T ω i j - M 0 ω i j - timeIntegral (fun t => (θ : ℂ) * M t ω i j) T)) :
    ∀ i j T, TendstoInMeasure P
      (fun m => rawGLMatrixItoSum (fun t ω => A * M t ω) B i j T m) atTop
      (fun ω => (A * M T ω) i j - (A * M 0 ω) i j -
        timeIntegral (fun t => (θ : ℂ) * (A * M t ω) i j) T) := by
  intro i j T
  have hm (l : Fin n) (m : ℕ) : Measurable (rawGLMatrixItoSum M B l j T m) :=
    rawGLMatrixItoSum_measurable M B hMm hBm l j T m
  have hc (l : Fin n) := MatrixBougerol.JointInMeasureConvergence.continuous_comp_tendstoInMeasure
    _ _ (fun m => (hm l m).aestronglyMeasurable) (hMI l j T)
    (fun z : ℂ => A i l * z) (continuous_const.mul continuous_id)
  have hs := MatrixBougerol.JointInMeasureConvergence.finite_sum_tendstoInMeasure Finset.univ
    (fun l m ω => A i l * rawGLMatrixItoSum M B l j T m ω)
    (fun l ω => A i l * (M T ω l j - M 0 ω l j -
      timeIntegral (fun t => (θ : ℂ) * M t ω l j) T))
    (fun l _ m => (measurable_const.mul (hm l m)).aestronglyMeasurable)
    (fun l _ => hc l)
  apply hs.congr
  · intro m
    exact Eventually.of_forall fun ω => (rawGLMatrixItoSum_leftMul A M B i j T m ω).symm
  · filter_upwards [hMc] with ω hcω
    exact (matrixResidual_leftMul A (fun t => M t ω) hcω θ i j T).symm



theorem exists_glMatrix_law (n : ℕ) (θ : ℝ) (A : ComplexMatrix n) (hA : IsUnit A) :
    ∃ μ : PathLaw (ComplexMatrix n), startsAt μ A ∧ solvesGLMatrix θ μ := by
  let Ω := ConstructedBrownianDriverSpace (MatrixDriver n)
  let P := constructedBrownianDriverMeasure (MatrixDriver n)
  let B := constructedBrownianDriver (MatrixDriver n)
  letI := constructedBrownianDriverMeasure_probability (MatrixDriver n)
  have hB (a) : IsBrownianReal (B a) P := (constructedBrownianDrivers_contract (MatrixDriver n)).1 a
  have mB (a t) : Measurable (B a t) :=
    (((constructedBrownianDrivers_contract (MatrixDriver n)).2.1 a t).mono
      ((constructedBrownianDriverFiltration (MatrixDriver n)).le t)).measurable
  have hpath : iIndepFun (fun a ω t => B a t ω) P :=
    constructedBrownianDrivers_iIndepFun_paths (MatrixDriver n)
  obtain ⟨M, hMa, hMc, hM0, hMu, hMI⟩ := exists_paper_matrix_raw n B hB mB hpath θ
  let F := matrixDoubleFiltration (naturalFiltration mB)
  let D := fun a t ω => MatrixBougerol.InverseAlgebra.noiseScale * B a (2*t) ω
  have hMm (t) : Measurable (M t) := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    exact (((continuous_apply j).comp (continuous_apply i)).comp_stronglyMeasurable
      ((hMa t).mono (F.le t))).measurable
  have hYa : StronglyAdapted F (fun t ω => A * M t ω) := fun t =>
    (continuous_const.mul continuous_id).comp_stronglyMeasurable (hMa t)
  have hYc : ∀ᵐ ω ∂P, Continuous (fun t => A * M t ω) :=
    hMc.mono fun _ hc => continuous_const.mul hc
  have hY0 : ∀ᵐ ω ∂P, A * M 0 ω = A := hM0.mono fun _ h => by rw [h, Matrix.mul_one]
  have hYu : ∀ᵐ ω ∂P, ∀ t, IsUnit (A * M t ω) := hMu.mono fun _ h t => hA.mul (h t)
  exact paper_matrix_pathLaw_of_raw n θ A D (fun a => matrix_scaled_brownian (hB a)) F
    (fun a t => stronglyMeasurable_const.mul (stronglyAdapted_coordinate mB a (2*t)))
    (matrix_scaled_vector_increment_indep B hB mB hpath) (matrix_scaled_independent hpath)
    (fun t ω => A * M t ω) hYa hYc hY0 hYu
    (rawGLMatrix_leftMul_equation A θ M D hMm (fun a t => measurable_const.mul (mB a (2*t))) hMc hMI)

end GLNSpde
