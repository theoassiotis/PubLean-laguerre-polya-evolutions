module

public import GLNSpde.Draft.Statements

/-! Assumption 1.7 and the conditional target Proposition 1.8. -/

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

namespace GLNSpde.Draft

/-- Each half is indexed by increasing distance of the zero from the origin. -/
abbrev ZeroIndex := ℕ ⊕ ℕ
abbrev ReciprocalPath := Path (ZeroIndex → ℝ)

def labelsSignedZeros (f : Entire) (y : ZeroIndex → ℝ) : Prop :=
  StrictAnti (fun i => y (.inl i)) ∧ (∀ i, y (.inl i) < 0) ∧
  StrictMono (fun i => y (.inr i)) ∧ (∀ i, 0 < y (.inr i)) ∧
  (∀ z : ℂ, f.1 z = 0 ↔ ∃ i, z = (y i : ℂ)) ∧
  ∀ i, deriv f.1 (y i : ℂ) ≠ 0

def obeysAssumption17 {c : ℝ} (p : Path (LP c)) (roots : Time → ZeroIndex → ℝ) : Prop :=
  (∀ t, labelsSignedZeros (p t).1 (roots t)) ∧
  ∀ i T, ∃ C : ℝ, ∀ t ≤ T, |roots t i| ≤ C

/-- Ordered simple zeros on both half-lines with no finite-time explosion. -/
def assumption17 {c : ℝ} (μ : PathLaw (LP c)) : Prop :=
  ∃ roots : Path (LP c) → Time → ZeroIndex → ℝ,
    ∀ᵐ p ∂(μ : Measure (Path (LP c))), obeysAssumption17 p (roots p)

noncomputable def gammaHP (f : Entire) : ℝ := -(deriv f.1 0).re

noncomputable def hpReciprocalDrift (s : ℂ) (y : ZeroIndex → ℝ) (γ : ℝ) (i : ZeroIndex) : ℝ :=
  -2 * (s.re + 1) * y i + 2 * (∑' j, if j = i then 0 else (y j) ^ 2 / (y i - y j)) + 2 * γ

/-- The law of the reciprocal zeros and of the first coefficient, jointly with the HP path. -/
abbrev HpJointState (c : ℝ) := LP c × (ZeroIndex → ℝ)

noncomputable def hpJointDrift {c : ℝ} (s : ℂ) (v : HpJointState c) : ZeroIndex → ℝ :=
  hpReciprocalDrift s v.2 (gammaHP v.1.1)

/-- The two equations of Proposition 1.8 for the HP process of Theorem 1.6. -/
def proposition18 (s : ℂ) (c : ℝ) (μ : PathLaw (LP c)) : Prop :=
  assumption17 μ →
  ∀ M, isSPDEMartingale Subtype.val μ (hpDrift s) 2 M →
    (∀ᵐ p ∂(μ : Measure (Path (LP c))), ∀ t,
      gammaHP (p t).1 = gammaHP (p 0).1 - (deriv (M p t).1 0).re +
        timeIntegral (fun r => 2 * (s.im - s.re * gammaHP (p r).1)) t) ∧
    ∃ ν : PathLaw (HpJointState c),
      graphLaw (fun p q => ∃ roots, obeysAssumption17 p roots ∧
        ∀ t, (q t).1 = p t ∧ ∀ i, (q t).2 i = (roots t i)⁻¹) μ ν ∧
      solvesSDE ν Prod.snd (fun v i => Real.sqrt 2 * v.2 i) (hpJointDrift s)

/-- Apply Proposition 1.8 to the path limit selected in the Cauchy branch of Theorem 1.6. -/
def proposition18OnCauchyLimit (s : ℂ) : Prop :=
  ∀ (finite : FiniteFamily W) (H : PathFamily (LP (1 / 2))),
    specifiesFiniteLaws (fun x => x.1) (fun x => hpFiniteDrift s x.1)
      (fun x => hpFiniteDiffusion x.1) finite →
    entirePathLimit Subtype.val (fun x => x.1) finite H →
    ∀ f, proposition18 s (1 / 2) (H f)

end GLNSpde.Draft
