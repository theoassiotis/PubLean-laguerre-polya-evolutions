module

public import GLNSpde.Finite.MatrixGLInitial
public import GLNSpde.Finite.MatrixGLGram
public import MatrixBougerol.MatrixProcessAdjoint
public import MatrixBougerol.MatrixProcessItoProduct
import Mathlib.Tactic.Ring

/-! The receiving dyadic weak matrix equation has the actual canonical
local-Itô representation required by the checked matrix product rule. -/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators NNReal ENNReal Topology
open LaguerreGeneral.Internal
open MatrixBougerol.MatrixItoProduct MatrixBougerol.ComplexItoProduct
open MatrixBougerol.MatrixProcessItoProduct

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde

open Draft

/-- The actual real-coordinate finite left sum for the paper matrix noise. -/
noncomputable def paperMatrixCoordinateSum {n : ℕ} {Ω : Type}
    (M : Process Ω (ComplexMatrix n)) (B : MatrixDriver n → Time → Ω → ℝ)
    (r : Bool) (i j : Fin n) (T : Time) (m : ℕ) (ω : Ω) : ℝ :=
  ∑ a, itoSum (matrixEntryCoordinate (fun t ω => glMatrixDiffusion a (M t ω)) r i j) (B a) T m ω

private theorem paper_step {n : ℕ} (A : ComplexMatrix n)
    (d : MatrixDriver n → ℝ) (i j : Fin n) (r : Bool) :
    (∑ a, (if r then (glMatrixDiffusion a A i j).im else (glMatrixDiffusion a A i j).re) * d a) =
      (if r then (∑ h, A i h * Complex.mk (d (h,j,false)) (d (h,j,true))).im
      else (∑ h, A i h * Complex.mk (d (h,j,false)) (d (h,j,true))).re) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  cases r <;>
    simp [glMatrixDiffusion, MatrixBougerol.NoiseAlgebra.direction, Matrix.mul_apply,
      Matrix.single, Complex.mul_re, Complex.mul_im, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, mul_sub, sub_mul, mul_add, add_mul, eq_comm, ite_and]
  all_goals simp only [apply_ite Complex.re, apply_ite Complex.im]
  all_goals simp [eq_comm, Finset.sum_neg_distrib]
  all_goals ring

/-- At every finite mesh, the real coordinates of the complex matrix sum
are exactly the sums of real Brownian coordinate integrals. -/
theorem paperMatrixCoordinateSum_expansion {n : ℕ} {Ω : Type}
    (M : Process Ω (ComplexMatrix n)) (B : MatrixDriver n → Time → Ω → ℝ)
    (r : Bool) (i j : Fin n) (T : Time) (m : ℕ) (ω : Ω) :
    paperMatrixCoordinateSum M B r i j T m ω =
      (if r then (rawGLMatrixItoSum M B i j T m ω).im
       else (rawGLMatrixItoSum M B i j T m ω).re) := by
  unfold paperMatrixCoordinateSum itoSum
  simp only [matrixEntryCoordinate, complexCoordinate]
  rw [Finset.sum_comm]
  simp_rw [paper_step]
  cases r <;>
    simp only [Bool.false_eq_true, ↓reduceIte, rawGLMatrixItoSum, Complex.re_sum, Complex.im_sum]
  all_goals apply Finset.sum_congr rfl; intro k _; congr 1

/-- Continuity of the paper's multiplicative matrix coefficient. -/
theorem continuous_glMatrixDiffusion {n : ℕ} (a : MatrixDriver n) :
    Continuous (glMatrixDiffusion a) := by
  unfold glMatrixDiffusion
  fun_prop

/-- Adaptedness of the actual paper matrix diffusion coefficient. -/
theorem glMatrixDiffusion_adapted {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
    (F : Filtration Time mΩ) (M : Process Ω (ComplexMatrix n))
    (hMa : StronglyAdapted F M) (a : MatrixDriver n) :
    StronglyAdapted F (fun t ω => glMatrixDiffusion a (M t ω)) := fun t =>
  (continuous_glMatrixDiffusion a).comp_stronglyMeasurable (hMa t)

/-- Continuity of the actual paper matrix diffusion coefficient. -/
theorem glMatrixDiffusion_continuous {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (M : Process Ω (ComplexMatrix n))
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (a : MatrixDriver n) :
    ∀ᵐ ω ∂P, Continuous (fun t => glMatrixDiffusion a (M t ω)) :=
  hMc.mono fun _ hc => (continuous_glMatrixDiffusion a).comp hc



theorem rawGLMatrix_canonical {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : MatrixDriver n → Time → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (F : Filtration Time mΩ) (hBa : ∀ a, StronglyAdapted F (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (F s) P)
    (M : Process Ω (ComplexMatrix n)) (hMa : StronglyAdapted F M)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (θ : ℝ)
    (hMI : ∀ i j T, TendstoInMeasure P (fun m => rawGLMatrixItoSum M B i j T m) atTop
      (fun ω => M T ω i j - M 0 ω i j - timeIntegral (fun t => (θ : ℂ) * M t ω i j) T)) :
    ∀ r i j T, (fun ω => matrixEntryCoordinate M r i j T ω - matrixEntryCoordinate M r i j 0 ω -
      ∫ u in Ioc (0 : ℝ) (T : ℝ),
        matrixEntryCoordinate (fun t ω => (θ : ℂ) • M t ω) r i j u.toNNReal ω) =ᵐ[P]
      MatrixBougerol.VariationIto.coordinateItoSum hB F hBa hind
        (fun a t ω => glMatrixDiffusion a (M t ω))
        (glMatrixDiffusion_adapted F M hMa) (glMatrixDiffusion_continuous M hMc) r i j T := by
  intro r i j T
  let K := fun a => matrixEntryCoordinate (fun t ω => glMatrixDiffusion a (M t ω)) r i j
  have hKa (a) : StronglyAdapted F (K a) :=
    matrixEntryCoordinate_adapted F _ (glMatrixDiffusion_adapted F M hMa a) r i j
  have hKc (a) : ∀ᵐ ω ∂P, Continuous (fun t => K a t ω) :=
    matrixEntryCoordinate_continuous _ (glMatrixDiffusion_continuous M hMc a) r i j
  have hBm (a t) : Measurable (B a t) := ((hBa a t).mono (F.le t)).measurable
  have hmesh (a m) : Measurable (itoSum (K a) (B a) T m) := by
    unfold itoSum
    apply Finset.measurable_sum
    intro k _
    exact (((hKa a _).mono (F.le _)).measurable.mul ((hBm a _).sub (hBm a _)))
  have hcan := MatrixBougerol.JointInMeasureConvergence.finite_sum_tendstoInMeasure Finset.univ
    (fun a m => itoSum (K a) (B a) T m)
    (fun a => continuousLocalIto (hB a) F (hBa a) (hind a) (K a) (hKa a) (hKc a) T)
    (fun a _ m => (hmesh a m).aestronglyMeasurable)
    (fun a _ => dyadicItoSum_tendstoInMeasure (hB a) F (hBa a) (hind a) (K a) (hKa a) (hKc a) T)
  have hMm (t) : Measurable (M t) := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    exact (((continuous_apply j).comp (continuous_apply i)).comp_stronglyMeasurable
      ((hMa t).mono (F.le t))).measurable
  let E : ℂ → ℝ := fun z => if r then z.im else z.re
  have hE : Continuous E := by cases r <;> simp [E] <;> fun_prop
  have hraw := MatrixBougerol.JointInMeasureConvergence.continuous_comp_tendstoInMeasure
    _ _ (fun m => (rawGLMatrixItoSum_measurable M B hMm hBm i j T m).aestronglyMeasurable)
    (hMI i j T) E hE
  have hres : (fun ω => E (M T ω i j - M 0 ω i j -
      timeIntegral (fun t => (θ : ℂ) * M t ω i j) T)) =ᵐ[P]
      (fun ω => matrixEntryCoordinate M r i j T ω - matrixEntryCoordinate M r i j 0 ω -
      ∫ u in Ioc (0 : ℝ) (T : ℝ),
        matrixEntryCoordinate (fun t ω => (θ : ℂ) • M t ω) r i j u.toNNReal ω) := by
    filter_upwards [hMc] with ω hc
    have hh : Continuous (fun t => (θ : ℂ) * M t ω i j) :=
      continuous_const.mul ((continuous_apply j).comp ((continuous_apply i).comp hc))
    cases r <;> simp only [E, Bool.false_eq_true, ↓reduceIte,
      Complex.sub_re, Complex.sub_im, matrixEntryCoordinate, complexCoordinate]
    · rw [timeIntegral_re _ hh]
      simp only [timeIntegral, intervalIntegral.integral_of_le T.coe_nonneg, Matrix.smul_apply,
        smul_eq_mul]
    · rw [timeIntegral_im _ hh]
      simp only [timeIntegral, intervalIntegral.integral_of_le T.coe_nonneg, Matrix.smul_apply,
        smul_eq_mul]
  have hr := hraw.congr (fun m => Eventually.of_forall fun ω =>
    (paperMatrixCoordinateSum_expansion M B r i j T m ω).symm) hres
  exact tendstoInMeasure_ae_unique hr hcan

end GLNSpde
