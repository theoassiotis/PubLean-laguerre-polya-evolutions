module

public import GLNSpde.Draft.States
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

/-! The one-time laws in Definition 1.5 and Theorem 1.6. -/

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators NNReal ENNReal Topology Classical

namespace GLNSpde.Draft

/-- The real restriction of Mathlib's Bessel J at the positive arguments of the kernels. -/
noncomputable def besselJ (ν x : ℝ) : ℝ := (Complex.besselJ (ν : ℂ) (x : ℂ)).re

noncomputable def dividedWronskian (u v : ℝ → ℝ) (x y : ℝ) : ℝ :=
  if x = y then deriv u x * v x - u x * deriv v x
  else (u x * v y - u y * v x) / (x - y)

noncomputable def besselArg (x : ℝ) : ℝ := 2 * Real.sqrt 2 / Real.sqrt x

/-- Definition 1.5's precursor on p. 6, as printed in v1. -/
noncomputable def inverseBesselKernelPrinted (ν x y : ℝ) : ℝ :=
  8 * Real.sqrt 2 / (x * y) *
    dividedWronskian (fun t => besselJ (ν + 1) (besselArg t))
      (fun t => besselJ ν (besselArg t)) x y

/-- The inverse Bessel kernel of arXiv:2408.00717v2, Definition 1.5. -/
noncomputable def inverseBesselKernelFromISDE (ν x y : ℝ) : ℝ :=
  -Real.sqrt 2 * dividedWronskian
    (fun t => besselJ (ν + 1) (besselArg t) / Real.sqrt t)
    (fun t => besselJ ν (besselArg t)) x y

noncomputable def huaPickrellConstant (s : ℝ) : ℝ :=
  Real.rpow 2 (4 * s - 1) / Real.pi * Real.Gamma (s + 1) ^ 2 *
    Real.Gamma (s + 1 / 2) * Real.Gamma (s + 3 / 2) /
    (Real.Gamma (2 * s + 1) * Real.Gamma (2 * s + 2))

noncomputable def huaPickrellEven (s x : ℝ) : ℝ := besselJ (s - 1 / 2) (1 / |x|)
noncomputable def huaPickrellOddFactor (s x : ℝ) : ℝ := besselJ (s + 1 / 2) (1 / |x|)

/-- The p. 6 kernel with both Bessel factors evaluated at `1/|x|`, as printed. -/
noncomputable def huaPickrellKernelPrinted (s x y : ℝ) : ℝ :=
  huaPickrellConstant s / (Real.sqrt |x| * Real.sqrt |y|) *
    dividedWronskian (huaPickrellEven s) (huaPickrellOddFactor s) x y



noncomputable def huaPickrellKernelFromOrbital (s x y : ℝ) : ℝ :=
  2 * huaPickrellConstant s / (Real.sqrt |x| * Real.sqrt |y|) *
    dividedWronskian (huaPickrellEven s) (fun t => if 0 < t then huaPickrellOddFactor s t else -huaPickrellOddFactor s t) x y

noncomputable def correlationDeterminant {n : ℕ} (K : ℝ → ℝ → ℝ) (x : Fin n → ℝ) : ℝ :=
  Matrix.det (fun i j => K (x i) (x j) : Matrix (Fin n) (Fin n) ℝ)

/-- Factorial moment measures of a simple point configuration encoded by zero-padded ranks. -/
def isDPP {Ω I : Type} [MeasurableSpace Ω] (μ : Measure Ω) (D : Set ℝ)
    (particles : Ω → I → ℝ) (K : ℝ → ℝ → ℝ) : Prop :=
  (∀ᵐ ω ∂μ, ∀ i j, particles ω i ∈ D → particles ω i = particles ω j → i = j) ∧
  ∀ n : ℕ, 0 < n →
    let V := Measure.pi (fun _ : Fin n => (volume : Measure ℝ))
    let domain : Set (Fin n → ℝ) := {q | ∀ i, q i ∈ D}
    (∀ᵐ q ∂(V.restrict domain), 0 ≤ correlationDeterminant K q) ∧
    ∀ f : (Fin n → ℝ) → ℝ≥0∞, Measurable f →
      (∫⁻ ω, ∑' e : Fin n ↪ I,
        if (∀ i, particles ω (e i) ∈ D) then f (fun i => particles ω (e i)) else 0 ∂μ) =
      ∫⁻ q, f q * ENNReal.ofReal (correlationDeterminant K q) ∂(V.restrict domain)

noncomputable def signedParticle (v : Upsilon) (i : ℕ ⊕ ℕ) : ℝ :=
  match i with
  | .inl j => -v.1.2.1 j
  | .inr j => v.1.1 j

noncomputable def principalCutoff (v : Upsilon) (k : ℕ) : ℝ :=
  ∑' i, if (((k + 1 : ℕ) : ℝ)⁻¹) ^ 2 < |signedParticle v i| then signedParticle v i else 0

def inverseBesselStateLaw (K : ℝ → ℝ → ℝ) (μ : ProbabilityMeasure UpsilonPlus) : Prop :=
  isDPP (μ : Measure UpsilonPlus) (Set.Ioi 0) (fun v => v.1.1) K ∧
  ∀ᵐ v ∂(μ : Measure UpsilonPlus), v.1.2 = ∑' i, v.1.1 i

def huaPickrellStateLaw (K : ℝ → ℝ → ℝ) (μ : ProbabilityMeasure Upsilon) : Prop :=
  isDPP (μ : Measure Upsilon) {x | x ≠ 0} signedParticle K ∧
  ∀ᵐ v ∂(μ : Measure Upsilon), v.1.2.2.2 = sumSquares v.1 ∧
    Tendsto (principalCutoff v) atTop (𝓝 v.1.2.2.1)

end GLNSpde.Draft
