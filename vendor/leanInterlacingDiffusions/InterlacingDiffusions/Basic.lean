module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.MeasureTheory.Integral.Pi

/-! Source-facing finite-dimensional objects for arXiv:1607.07182v3,
Introduction pp2–3 and Proposition 3.2 p22. The first size index counts Y.
No diffusion or reflected-SDE theorem is asserted here. -/

@[expose] public section

noncomputable section

open scoped ENNReal BigOperators

namespace InterlacingDiffusions

def weakChamber (n : ℕ) : Set (Fin n → ℝ) := {x | Monotone x}

def strictChamber (n : ℕ) : Set (Fin n → ℝ) := {x | StrictMono x}

def lower {n : ℕ} (x : Fin (n + 1) → ℝ) : Fin n → ℝ := fun i => x i.castSucc

def upper {n : ℕ} (x : Fin (n + 1) → ℝ) : Fin n → ℝ := fun i => x i.succ

/-- Weak unequal-size convention: x₁ ≤ y₁ ≤ x₂ ≤ ⋯ ≤ yₙ ≤ xₙ₊₁. -/
def unequalInterlaces {n : ℕ} (x : Fin (n + 1) → ℝ) (y : Fin n → ℝ) : Prop :=
  ∀ i, lower x i ≤ y i ∧ y i ≤ upper x i

/-- Weak equal-size convention: y₁ ≤ x₁ ≤ y₂ ≤ ⋯ ≤ yₙ ≤ xₙ. -/
def equalInterlaces {n : ℕ} (x y : Fin n → ℝ) : Prop :=
  (∀ i, y i ≤ x i) ∧ ∀ i j, i.val + 1 = j.val → x i ≤ y j

/-- Weak greater-Y convention: y₁ ≤ x₁ ≤ y₂ ≤ ⋯ ≤ xₙ ≤ yₙ₊₁. -/
def greaterYInterlaces {n : ℕ} (x : Fin n → ℝ) (y : Fin (n + 1) → ℝ) : Prop :=
  ∀ i, y i.castSucc ≤ x i ∧ x i ≤ y i.succ

/-- Coordinate box realizing the unequal-size Y fibre at fixed X. -/
def fibre {n : ℕ} (x : Fin (n + 1) → ℝ) : Set (Fin n → ℝ) :=
  Set.Icc (lower x) (upper x)

/-- Positive orientation ∏_{i<j}(x_j-x_i), expressed as the standard determinant. -/
def vandermonde {n : ℕ} (x : Fin n → ℝ) : ℝ := (Matrix.vandermonde x).det

/-- Density on the interlacing fibre in Proposition 3.2, printed p22. -/
def brownianDensity {n : ℕ} (x : Fin (n + 1) → ℝ) (y : Fin n → ℝ) : ℝ :=
  (n.factorial : ℝ) * vandermonde y / vandermonde x

/-- The same density extended by zero off the weak interlacing fibre. -/
def brownianWeight {n : ℕ} (x : Fin (n + 1) → ℝ) : (Fin n → ℝ) → ℝ :=
  (fibre x).indicator (brownianDensity x)

/-- Integrated monomial columns, for the deterministic normalization identity. -/
def integratedPowers {n : ℕ} (x : Fin (n + 1) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ((upper x i) ^ (j.val + 1) - (lower x i) ^ (j.val + 1)) /
    (j.val + 1 : ℝ)

/-- Generic positive-finite condition; source links apply it to the actual integral below. -/
def FinitePositiveNormalizer {α : Type*} (h : α → ℝ≥0∞) (D : Set α) : Prop :=
  ∀ x ∈ D, 0 < h x ∧ h x < ⊤

/-- Actual weighted-fibre normalizer from (24) and Proposition 2.17, pp16–17.
The weight represents the dual speed density; ĥ is the Y-level input. -/
def weightedNormalizer {n : ℕ} (w : ℝ → ℝ≥0∞) (hhat : (Fin n → ℝ) → ℝ≥0∞)
    (x : Fin (n + 1) → ℝ) : ℝ≥0∞ :=
  ∫⁻ y in fibre x, (∏ i : Fin n, w (y i)) * hhat y

/-- Explicit admissibility of the actual normalizing integral on strict interior X.
Measurability and the semigroup eigenfunction relation are separate requirements. -/
def AdmissibleUnequalLink {n : ℕ} (w : ℝ → ℝ≥0∞)
    (hhat : (Fin n → ℝ) → ℝ≥0∞) : Prop :=
  FinitePositiveNormalizer (weightedNormalizer w hhat) (strictChamber (n + 1))

end InterlacingDiffusions
