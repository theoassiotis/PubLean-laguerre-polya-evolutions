module

public import GLNSpde.Finite.MatrixGLMesh
import Mathlib.Tactic.Ring

/-! Exact conversion of the pinned multiplicative process to the paper's
Brownian normalization and matrix drift. -/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators NNReal ENNReal Topology
open MatrixBougerol.MultiplicativeCoordinates

namespace GLNSpde

open Draft

/-- Change of variables on the receiving time integral, including time zero. -/
theorem timeIntegral_double {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (f : Time → A) (T : Time) :
    timeIntegral f (2*T) = (2 : ℝ) • timeIntegral (fun t => f (2*t)) T := by
  unfold timeIntegral
  have harg (x : ℝ) : (2*x).toNNReal = 2*x.toNNReal := by
    rw [Real.toNNReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  simpa only [NNReal.coe_mul, NNReal.coe_ofNat, mul_zero, harg] using
    (intervalIntegral.smul_integral_comp_mul_left (fun x : ℝ => f x.toNNReal)
      (a := 0) (b := (T : ℝ)) (2 : ℝ)).symm

/-- The drift parameter is divided by two in the native construction,
then time doubling restores exactly θ. -/
theorem timeIntegral_native_drift (ν : ℝ) (f : Time → ℝ) (T : Time) :
    timeIntegral (fun t => (ν/2)*f t) (2*T) =
      timeIntegral (fun t => ν*f (2*t)) T := by
  rw [timeIntegral_double]
  unfold timeIntegral
  rw [← intervalIntegral.integral_smul]
  congr 1
  funext x
  simp only [smul_eq_mul]
  ring

/-- Under time doubling and Brownian scaling, the paper's complex matrix
mesh has exactly the native coordinate mesh as real and imaginary parts. -/
theorem scaledMatrixItoSum_coordinate {n : ℕ} {Ω : Type}
    (Z : Process Ω (MatrixDriver n → ℝ)) (B : MatrixDriver n → Time → Ω → ℝ)
    (i j : Fin n) (r : Bool) (T : Time) (m : ℕ) (ω : Ω) :
    coordinatesOfMatrix (fun i j =>
      rawGLMatrixItoSum (fun t ω => matrixOfCoordinates (Z (2*t) ω))
        (fun a t ω => MatrixBougerol.InverseAlgebra.noiseScale * B a (2*t) ω) i j T m ω)
      (i,j,r) = nativeMatrixCoordinateSum Z B (i,j,r) (2*T) m ω := by
  rw [nativeMatrixCoordinateSum_expansion]
  have hd := rawGLMatrixItoSum_doubleTime (fun t ω => matrixOfCoordinates (Z t ω)) B i j T m ω
  cases r
  · simpa [coordinatesOfMatrix] using congrArg Complex.re hd
  · simpa [coordinatesOfMatrix] using congrArg Complex.im hd

/-- Complex convergence in measure follows from its two actual real components. -/
theorem complex_tendstoInMeasure_of_parts {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (f : ℕ → Ω → ℂ) (g : Ω → ℂ)
    (hf : ∀ m, Measurable (f m))
    (hr : TendstoInMeasure P (fun m ω => (f m ω).re) atTop (fun ω => (g ω).re))
    (hi : TendstoInMeasure P (fun m ω => (f m ω).im) atTop (fun ω => (g ω).im)) :
    TendstoInMeasure P f atTop g := by
  have hp := MatrixBougerol.JointInMeasureConvergence.prod_tendstoInMeasure
    (fun m ω => (f m ω).re) (fun ω => (g ω).re)
    (fun m ω => (f m ω).im) (fun ω => (g ω).im)
    (fun m => (Complex.measurable_re.comp (hf m)).aestronglyMeasurable)
    (fun m => (Complex.measurable_im.comp (hf m)).aestronglyMeasurable) hr hi
  have hc : Continuous (fun p : ℝ × ℝ => Complex.mk p.1 p.2) := by
    convert (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul (continuous_const : Continuous (fun _ : ℝ × ℝ => Complex.I))) using 1
    funext p
    apply Complex.ext <;> simp
  have hh := MatrixBougerol.JointInMeasureConvergence.continuous_comp_tendstoInMeasure
    _ _ (fun m => ((Complex.measurable_re.comp (hf m)).prodMk
      (Complex.measurable_im.comp (hf m))).aestronglyMeasurable) hp _ hc
  simpa using hh

/-- Coordinate measurability of every finite complex matrix mesh. -/
theorem rawGLMatrixItoSum_measurable {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
    (M : Process Ω (ComplexMatrix n)) (B : MatrixDriver n → Time → Ω → ℝ)
    (hM : ∀ t, Measurable (M t)) (hB : ∀ a t, Measurable (B a t))
    (i j : Fin n) (T : Time) (m : ℕ) :
    Measurable (rawGLMatrixItoSum M B i j T m) := by
  unfold rawGLMatrixItoSum
  apply Finset.measurable_sum
  intro k _
  apply Finset.measurable_sum
  intro h _
  have hmk (a b : Ω → ℝ) (ha : Measurable a) (hb : Measurable b) :
      Measurable (fun ω => Complex.mk (a ω) (b ω)) := by
    convert (Complex.continuous_ofReal.measurable.comp ha).add
      ((Complex.continuous_ofReal.measurable.comp hb).mul (measurable_const : Measurable (fun _ : Ω => Complex.I))) using 1
    funext ω
    apply Complex.ext <;> simp
  exact (((measurable_pi_apply h).comp ((measurable_pi_apply i).comp (hM _))).mul
    ((hmk _ _ (hB _ _) (hB _ _)).sub (hmk _ _ (hB _ _) (hB _ _))))

/-- Real projection commutes with the continuous complex time integral. -/
theorem timeIntegral_re (f : Time → ℂ) (hf : Continuous f) (T : Time) :
    (timeIntegral f T).re = timeIntegral (fun t => (f t).re) T := by
  unfold timeIntegral
  have hi : IntervalIntegrable (fun x : ℝ => f x.toNNReal) volume 0 (T : ℝ) :=
    (hf.comp continuous_real_toNNReal).intervalIntegrable _ _
  exact (intervalIntegral.intervalIntegral_re hi).symm

/-- Imaginary projection commutes with the continuous complex time integral. -/
theorem timeIntegral_im (f : Time → ℂ) (hf : Continuous f) (T : Time) :
    (timeIntegral f T).im = timeIntegral (fun t => (f t).im) T := by
  unfold timeIntegral
  have hi : IntervalIntegrable (fun x : ℝ => f x.toNNReal) volume 0 (T : ℝ) :=
    (hf.comp continuous_real_toNNReal).intervalIntegrable _ _
  exact (intervalIntegral.intervalIntegral_im hi).symm

end GLNSpde
