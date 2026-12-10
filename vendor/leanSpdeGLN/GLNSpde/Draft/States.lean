module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-! State spaces and canonical products from Definitions 1.1, 1.2 and 1.5. -/

@[expose] public section

open scoped BigOperators NNReal ENNReal Topology

namespace GLNSpde.Draft

abbrev Time := ℝ≥0
abbrev Path (S : Type) [TopologicalSpace S] := C(Time, S)

abbrev W (n : ℕ) := {x : Fin n → ℝ // Antitone x}
abbrev WPlus (n : ℕ) := {x : Fin n → ℝ // Antitone x ∧ ∀ i, 0 ≤ x i}

def orderedNonnegative (x : ℕ → ℝ) : Prop := Antitone x ∧ ∀ i, 0 ≤ x i

def strictPositive (x : ℕ → ℝ) : Prop := StrictAnti x ∧ ∀ i, 0 < x i

abbrev PositiveData := (ℕ → ℝ) × ℝ
abbrev SignedData := (ℕ → ℝ) × (ℕ → ℝ) × ℝ × ℝ

def positiveState (v : PositiveData) : Prop :=
  orderedNonnegative v.1 ∧ Summable v.1 ∧ (∑' i, v.1 i) ≤ v.2

noncomputable def sumSquares (v : SignedData) : ℝ := ∑' i, (v.1 i ^ 2 + v.2.1 i ^ 2)

def signedState (v : SignedData) : Prop :=
  orderedNonnegative v.1 ∧ orderedNonnegative v.2.1 ∧
    Summable (fun i => v.1 i ^ 2 + v.2.1 i ^ 2) ∧ sumSquares v ≤ v.2.2.2

abbrev UpsilonPlus := {v : PositiveData // positiveState v}
abbrev Upsilon := {v : SignedData // signedState v}

abbrev Entire := {f : C(ℂ, ℂ) // Differentiable ℂ (f : ℂ → ℂ)}

noncomputable def positiveProduct (v : UpsilonPlus) (z : ℂ) : ℂ :=
  Complex.exp (-((v.1.2 - ∑' i, v.1.1 i : ℝ) : ℂ) * z) *
    ∏' i, (1 - z * (v.1.1 i : ℂ))

noncomputable def canonicalFactor (a : ℝ) (z : ℂ) : ℂ :=
  (1 - z * (a : ℂ)) * Complex.exp (z * (a : ℂ))

/-- The coefficient is 1 in the displayed factorisation and 1/2 in the proposed
second-moment normalisation. The coefficient is an explicit parameter for comparing these conventions. -/
noncomputable def signedProduct (gaussianCoefficient : ℝ) (v : Upsilon) (z : ℂ) : ℂ :=
  Complex.exp (-(v.1.2.2.1 : ℂ) * z -
    (gaussianCoefficient * (v.1.2.2.2 - sumSquares v.1) : ℝ) * z ^ 2) *
    (∏' i, canonicalFactor (v.1.1 i) z) *
    ∏' i, canonicalFactor (-v.1.2.1 i) z

abbrev LPPlus := {f : Entire // ∃ v : UpsilonPlus, ∀ z, f.1 z = positiveProduct v z}
abbrev LP (gaussianCoefficient : ℝ) :=
  {f : Entire // ∃ v : Upsilon, ∀ z, f.1 z = signedProduct gaussianCoefficient v z}

noncomputable def reversePolynomial {n : ℕ} (x : Fin n → ℝ) (z : ℂ) : ℂ :=
  ∏ i, (1 - z * (x i : ℂ))

noncomputable def scaledRow {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ := x i / n

noncomputable def zeroPad {n : ℕ} (x : Fin n → ℝ) (i : ℕ) : ℝ :=
  if h : i < n then x ⟨i, h⟩ else 0

noncomputable def positiveEmbedding {n : ℕ} (x : Fin n → ℝ) : PositiveData :=
  (zeroPad (scaledRow x), ∑ i, scaledRow x i)

noncomputable def signedEmbedding {n : ℕ} (x : Fin n → ℝ) : SignedData :=
  (zeroPad (fun i => max (scaledRow x i) 0),
    zeroPad (fun i => max (-(scaledRow x i.rev)) 0),
    ∑ i, scaledRow x i, ∑ i, (scaledRow x i) ^ 2)

/-- Paper (6), followed by the further `1/n` scaling of Theorem 1.4. -/
noncomputable def glEdgeScale (n : ℕ) (raw : Time → ℝ) (t : Time) : ℝ :=
  Real.exp (-(n : ℝ) * (t : ℝ) / 2) * raw (t / 4) / n

noncomputable def deriv₂ (f : ℂ → ℂ) (z : ℂ) : ℂ := deriv (deriv f) z

abbrev Drift := (ℂ → ℂ) → ℂ → ℂ

noncomputable def glDrift (θ : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (θ : ℂ) / 2 * z * deriv f z - z ^ 2 / 2 * deriv₂ f z

noncomputable def rvDrift (ν : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  -(z / 2) * f z - (ν : ℂ) / 2 * z * deriv f z - z ^ 2 / 2 * deriv₂ f z

noncomputable def hpDrift (s : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  -(2 * (s.im : ℂ) * z + z ^ 2) * f z - 2 * (s.re : ℂ) * z * deriv f z -
    z ^ 2 * deriv₂ f z

/-- Bilinear, with the removable diagonal supplied by (11). -/
noncomputable def covariationDensity (f : ℂ → ℂ) (z w : ℂ) : ℂ :=
  if z = w then z ^ 2 * (deriv f z ^ 2 - f z * deriv₂ f z)
  else z * w / (z - w) * (f z * deriv f w - f w * deriv f z)

end GLNSpde.Draft
