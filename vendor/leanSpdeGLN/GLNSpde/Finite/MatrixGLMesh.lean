module

public import GLNSpde.Finite.MatrixGLNative
import Mathlib.Tactic.Ring

/-! Exact conversion between the checked coordinate left sums and the
complex right-multiplicative matrix left sums in (3). -/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators NNReal ENNReal Topology
open MatrixBougerol.MultiplicativeCoordinates

namespace GLNSpde

open Draft

/-- Right-multiplicative complex matrix left sum on raw processes. -/
noncomputable def rawGLMatrixItoSum {n : ℕ} {Ω : Type}
    (M : Process Ω (ComplexMatrix n)) (B : MatrixDriver n → Time → Ω → ℝ)
    (i j : Fin n) (T : Time) (m : ℕ) (ω : Ω) : ℂ :=
  ∑ k ∈ Finset.range (2 ^ m), ∑ h,
    M (grid T m k) ω i h *
      (Complex.mk (B (h,j,false) (grid T m (k+1)) ω) (B (h,j,true) (grid T m (k+1)) ω) -
        Complex.mk (B (h,j,false) (grid T m k) ω) (B (h,j,true) (grid T m k) ω))

private theorem native_step {n : ℕ} (z d : MatrixDriver n → ℝ) (i j : Fin n) (r : Bool) :
    (∑ a, diffusionCoordinates a z (i,j,r) * d a) =
      MatrixBougerol.InverseAlgebra.noiseScale * coordinatesOfMatrix
        (fun i j => ∑ h, matrixOfCoordinates z i h * Complex.mk (d (h,j,false)) (d (h,j,true))) (i,j,r) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, diffusionCoordinates]
  cases r <;>
    simp [coordinatesOfMatrix, matrixOfCoordinates, Complex.mul_re, Complex.mul_im,
      Finset.mul_sum, Finset.sum_mul, ite_and, eq_comm, mul_sub, sub_mul, mul_add, add_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc]
  ring

/-- The coordinate and complex matrix meshes are equal before taking limits. -/
theorem nativeMatrixCoordinateSum_expansion {n : ℕ} {Ω : Type}
    (Z : Process Ω (MatrixDriver n → ℝ)) (B : MatrixDriver n → Time → Ω → ℝ)
    (i j : Fin n) (T : Time) (m : ℕ) (ω : Ω) (r : Bool) :
    nativeMatrixCoordinateSum Z B (i,j,r) T m ω =
      MatrixBougerol.InverseAlgebra.noiseScale *
        coordinatesOfMatrix (fun i j => rawGLMatrixItoSum (fun t ω => matrixOfCoordinates (Z t ω)) B i j T m ω)
          (i,j,r) := by
  unfold nativeMatrixCoordinateSum itoSum
  rw [Finset.sum_comm]
  simp_rw [native_step]
  cases r <;>
    simp only [coordinatesOfMatrix, Bool.false_eq_true, ↓reduceIte, rawGLMatrixItoSum,
      Complex.re_sum, Complex.im_sum, Finset.mul_sum]
  all_goals apply Finset.sum_congr rfl; intro k _; congr 1

/-- Time doubling and the standard Brownian rescaling remove the native
noise factor exactly, before taking any limit. -/
theorem rawGLMatrixItoSum_doubleTime {n : ℕ} {Ω : Type}
    (M : Process Ω (ComplexMatrix n)) (B : MatrixDriver n → Time → Ω → ℝ)
    (i j : Fin n) (T : Time) (m : ℕ) (ω : Ω) :
    rawGLMatrixItoSum (fun t ω => M (2*t) ω)
      (fun a t ω => MatrixBougerol.InverseAlgebra.noiseScale * B a (2*t) ω) i j T m ω =
      (MatrixBougerol.InverseAlgebra.noiseScale : ℂ) * rawGLMatrixItoSum M B i j (2*T) m ω := by
  have hg (k : ℕ) : 2 * grid T m k = grid (2*T) m k := by unfold grid; ring
  simp only [rawGLMatrixItoSum, hg, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro h _
  apply Complex.ext <;> simp <;> ring

/-- The source mesh equals the receiving `matrixItoSum` when both use the
same bundled paths. -/
theorem rawGLMatrixItoSum_eq {n : ℕ} {Ω : Type} (Y : Ω → Path (ComplexMatrix n))
    (B : MatrixDriver n → Ω → Path ℝ) (i j : Fin n) (T : Time) (m : ℕ) (ω : Ω) :
    rawGLMatrixItoSum (fun t ω => Y ω t) (fun a t ω => B a ω t) i j T m ω =
      matrixItoSum Y B i j T m ω := by
  unfold rawGLMatrixItoSum matrixItoSum
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro h _
  apply congrArg (fun c : ℂ => Y ω (grid T m k) i h * c)
  apply congrArg₂ (· - ·) <;> apply Complex.ext <;> simp [complexDriver]

end GLNSpde
