module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic

/-! Literal positive-time-slice block formulas (12) and (18), pp9 and13,
arXiv:1607.07182v3. Scalar functions are explicit arguments; no diffusion,
smoothness, boundary condition, positivity or transition-law property is assumed
by these definitions. Later applications must establish those obligations.
The first size index in the paper counts Y; the tuple is (x,y).
Rows are starting X followed by starting Y; columns are terminal X′ then Y′. -/

@[expose] public section

noncomputable section

namespace InterlacingDiffusions.BlockFormula

def A {nx : ℕ} (p : ℝ → ℝ → ℝ) (x xp : Fin nx → ℝ) : Matrix (Fin nx) (Fin nx) ℝ :=
  fun i j => p (x i) (xp j)

/-- In (12), the indicator is j≥i. -/
def BUnequal {n : ℕ} (F : ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (x : Fin (n + 1) → ℝ) (yp : Fin n → ℝ) : Matrix (Fin (n + 1)) (Fin n) ℝ :=
  fun i j => mhat (yp j) * (F (x i) (yp j) - if i.val ≤ j.val then 1 else 0)

/-- In (18), the indicator is j>i, not the unequal-size indicator. -/
def BEqual {n : ℕ} (F : ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (x yp : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => mhat (yp j) * (F (x i) (yp j) - if i.val < j.val then 1 else 0)

def C {ny nx : ℕ} (p : ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (y : Fin ny → ℝ) (xp : Fin nx → ℝ) : Matrix (Fin ny) (Fin nx) ℝ :=
  fun i j => -(mhat (y i))⁻¹ * deriv (fun u => p u (xp j)) (y i)

def D {ny : ℕ} (phat : ℝ → ℝ → ℝ) (y yp : Fin ny → ℝ) : Matrix (Fin ny) (Fin ny) ℝ :=
  fun i j => phat (y i) (yp j)

/-- The derivative form of the D entry before using dual speed symmetry. -/
def DCDF (F : ℝ → ℝ → ℝ) (mhat : ℝ → ℝ) (y yp : ℝ) : ℝ :=
  -(mhat yp / mhat y) * deriv (fun u => F u yp) y

/-- Both duality differentiation and speed symmetry are explicit premises. -/
theorem DCDF_eq (F phat : ℝ → ℝ → ℝ) (mhat : ℝ → ℝ) (y yp : ℝ)
    (hm : mhat y ≠ 0)
    (hderiv : deriv (fun u => F u yp) y = -phat yp y)
    (hsym : phat yp y * mhat yp = phat y yp * mhat y) :
    DCDF F mhat y yp = phat y yp := by
  rw [DCDF, hderiv]
  field_simp
  nlinarith [hsym]

/-- The determinant in (12), with n Y and n+1 X coordinates. -/
def unequalDensity {n : ℕ} (p F phat : ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (x xp : Fin (n + 1) → ℝ) (y yp : Fin n → ℝ) : ℝ :=
  (Matrix.fromBlocks (A p x xp) (BUnequal F mhat x yp) (C p mhat y xp) (D phat y yp)).det

/-- The determinant in (18), with equal-sized X and Y levels. -/
def equalDensity {n : ℕ} (p F phat : ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (x xp y yp : Fin n → ℝ) : ℝ :=
  (Matrix.fromBlocks (A p x xp) (BEqual F mhat x yp) (C p mhat y xp) (D phat y yp)).det

end InterlacingDiffusions.BlockFormula
