module

public import GLNSpde.Draft.Statements

/-! Coefficient identities for Proposition 2.17. -/

@[expose] public section

open scoped BigOperators

namespace GLNSpde.Draft

noncomputable def omitOne {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (z : ℂ) : ℂ :=
  ∏ j ∈ Finset.univ.erase i, (1 - z * (x j : ℂ))

noncomputable def omitTwo {n : ℕ} (x : Fin n → ℝ) (i j : Fin n) (z : ℂ) : ℂ :=
  ∏ k ∈ (Finset.univ.erase i).erase j, (1 - z * (x k : ℂ))

noncomputable def particleDerivative {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (z : ℂ) : ℂ :=
  -z * omitOne x i z

noncomputable def glMartingaleCoefficient {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (z : ℂ) : ℂ :=
  particleDerivative x i z * (x i : ℂ)

/-- The finite GL drift identity on the simple chamber. The right side is polynomial
and gives the extension after symmetrization. -/
def finiteGLDriftIdentity : Prop :=
  ∀ (n : ℕ) (θ : ℝ) (x : Fin n → ℝ), Function.Injective x → ∀ z : ℂ,
    (∑ i, particleDerivative x i z * (glFiniteDrift θ x i : ℂ)) =
      glDrift θ (reversePolynomial x) z

/-- The finite bracket identity, including repeated particles, zero evaluations, and `z = w`. -/
def finiteGLCovariationIdentity : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ) (z w : ℂ),
    (∑ i, glMartingaleCoefficient x i z * glMartingaleCoefficient x i w) =
      covariationDensity (reversePolynomial x) z w

/-- The extra Rider–Valkó migration drift at finite rank from (13). -/
noncomputable def finiteRVDrift (n : ℕ) (ν : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  rvDrift ν f z + z ^ 2 / (2 * (n : ℂ)) * deriv f z

/-- Proposed corrected operator in Proposition 3.1, obtained from (65). -/
noncomputable def finiteHPDriftProposed (n : ℕ) (s : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  hpDrift s f z + z ^ 2 / (n : ℂ) * f z +
    (2 * (s.im : ℂ) * z ^ 2 / (n : ℂ) + 2 * z ^ 3 * ((n : ℂ) - 1) / (n : ℂ) ^ 2) * deriv f z -
    z ^ 4 / (n : ℂ) ^ 2 * deriv₂ f z

/-- The additive Cauchy bracket error applies outside the divided difference. -/
noncomputable def finiteHPBracketError {n : ℕ} (x : Fin n → ℝ) (z w : ℂ) : ℂ :=
  2 * z * w / (n : ℂ) ^ 2 * ∑ i, omitOne x i z * omitOne x i w

/-- Proposition 2.17 on the actual finite path law of (7). -/
def proposition217 (θ : ℝ) : Prop :=
  ∀ (finite : FiniteFamily WPlus),
    specifiesFiniteLaws (fun x => x.1) (fun x => glFiniteDrift θ x.1) (fun x => x.1) finite →
    ∀ n a, ∃ μ : PathLaw LPPlus,
      graphLaw (fun p q => ∀ t z, (q t).1.1 z = reversePolynomial (scaledRow (p t).1) z)
        (finite n a) μ ∧ solvesSPDE Subtype.val μ (glDrift θ) 1

end GLNSpde.Draft
