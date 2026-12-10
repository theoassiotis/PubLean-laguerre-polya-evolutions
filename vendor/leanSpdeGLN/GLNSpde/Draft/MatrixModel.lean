module

public import GLNSpde.Draft.Statements
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-! Definition 1.3 and the source identification behind (4), (6), and (7). -/

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators Matrix

namespace GLNSpde.Draft

abbrev ComplexMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev MatrixDriver (n : ℕ) := Fin n × Fin n × Bool

noncomputable def complexDriver {n : ℕ} {Ω : Type} (B : MatrixDriver n → Ω → Path ℝ)
    (i j : Fin n) (t : Time) (ω : Ω) : ℂ :=
  (B (i, j, false) ω t : ℂ) + Complex.I * (B (i, j, true) ω t : ℂ)

noncomputable def matrixItoSum {n : ℕ} {Ω : Type} (Y : Ω → Path (ComplexMatrix n))
    (B : MatrixDriver n → Ω → Path ℝ) (i j : Fin n) (t : Time) (m : ℕ) (ω : Ω) : ℂ :=
  ∑ k ∈ Finset.range (2 ^ m), ∑ h,
    Y ω (grid t m k) i h *
      (complexDriver B h j (grid t m (k + 1)) ω - complexDriver B h j (grid t m k) ω)

/-- The matrix equation (3), with both real and imaginary entry variances equal to time. -/
def solvesGLMatrix {n : ℕ} (θ : ℝ) (μ : PathLaw (ComplexMatrix n)) : Prop :=
  ∃ (Ω : Type) (m : MeasurableSpace Ω), letI : MeasurableSpace Ω := m
    ∃ (P : ProbabilityMeasure Ω) (F : Filtration Time m)
      (Y : Ω → Path (ComplexMatrix n)) (B : MatrixDriver n → Ω → Path ℝ),
      Measurable Y ∧ (P : Measure Ω).map Y = (μ : Measure (Path (ComplexMatrix n))) ∧
      (∀ t, Measurable[F t] (fun ω => Y ω t)) ∧ isBrownianFamily (P : Measure Ω) F B ∧
      (∀ᵐ ω ∂(P : Measure Ω), ∀ t, IsUnit (Y ω t)) ∧
      ∀ i j t, TendstoInMeasure (P : Measure Ω) (fun k => matrixItoSum Y B i j t k) atTop
        (fun ω => Y ω t i j - Y ω 0 i j - timeIntegral (fun r => (θ : ℂ) * Y ω r i j) t)

/-- Sorted eigenvalues of the right Gram matrix, with multiplicities. -/
def squaredSingularValues {n : ℕ} (Y : ComplexMatrix n) (x : WPlus n) : Prop :=
  Matrix.charpoly (Yᴴ * Y) = ∏ i, (Polynomial.X - Polynomial.C (x.1 i : ℂ))

/-- The matrix process yields the finite particle law of (7); `glEdgeScale` includes
an additional division by rank for passage to Theorem 1.4. -/
def finiteGLMatrixIdentification (θ : ℝ) (finite : FiniteFamily WPlus) : Prop :=
  ∀ (n : ℕ) (Y₀ : ComplexMatrix (n + 1)), IsUnit Y₀ →
    ∃ (μ : PathLaw (ComplexMatrix (n + 1))) (a : WPlus (n + 1)),
      (∀ ν, (startsAt ν Y₀ ∧ solvesGLMatrix θ ν) ↔ ν = μ) ∧
      squaredSingularValues Y₀ a ∧
      graphLaw (fun Y q => ∀ t : Time, ∃ x : WPlus (n + 1),
        squaredSingularValues (Y (t / 4)) x ∧
        ∀ i, (q t).1 i = Real.exp (-((n + 1 : ℕ) : ℝ) * (t : ℝ) / 2) * x.1 i)
        μ (finite n a)

end GLNSpde.Draft
