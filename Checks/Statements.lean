import LaguerrePolyaEvolutions
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

open MeasureTheory
open GLNSpde.Draft LaguerrePolyaEvolutions
open scoped NNReal

#check (theorem1_2_positive : Prop)
#check (theorem1_2_signed : Prop)
#check (theorem1_2 : Prop)
#check (corollary1_4 : Prop)
#check (ahnEnsembleExists : Prop)

#synth BorelSpace EPlus
#synth BorelSpace E
#synth BorelSpace LinePath
#synth TopologicalSpace (ProbabilityMeasure (Path EPlus))
#synth TopologicalSpace (ProbabilityMeasure (Path E))
#synth TopologicalSpace (ProbabilityMeasure LinePath)

example : theorem1_2_positive =
    (∀ (θ : ℝ) (branch : PositiveBranch) (g : EPlus),
      ∃! μ : ProbabilityMeasure (Path EPlus),
        AdmitsLaw Subtype.val (positiveDrift θ branch) Q g μ) := rfl

example : theorem1_2_signed =
    (∀ (a b : ℝ) (g : E),
      ∃! μ : ProbabilityMeasure (Path E),
        AdmitsLaw Subtype.val (signedDrift a b) QHP g μ) := rfl

example (θ : ℝ) : positiveDrift θ .gl = glDrift θ := by
  funext g z
  simp [positiveDrift, PositiveBranch.kappa]

example (ν : ℝ) : positiveDrift (-ν) .riderValko = rvDrift ν := by
  funext g z
  simp only [positiveDrift, PositiveBranch.kappa, glDrift, rvDrift, Complex.ofReal_neg]
  ring

example (g : Entire) (z : ℂ) :
    Q g z z = z ^ 2 * (deriv (g : ℂ → ℂ) z ^ 2 - g.1 z * deriv₂ (g : ℂ → ℂ) z) := by
  simp [Q, covariationDensity]

example (n : ℕ) (t : Time) (σ : ℝ) :
    ahnScale n t (σ ^ 2) = 2 * Real.log σ - (n : ℝ) * (t : ℝ) / 2 - Real.log (n : ℝ) := by
  simp [ahnScale, Real.log_pow]

example (ε T : Time) {k n : ℕ} (hkn : k ≤ n) :
    Continuous (restrictFinite ε T hkn) := by
  let coordinates : C(Fin n → ℝ, Fin k → ℝ) :=
    ⟨fun x i => x (Fin.castLE hkn i), continuous_pi (fun _ => continuous_apply _)⟩
  let window : C(Set.Icc ε T, Time) := ⟨Subtype.val, continuous_subtype_val⟩
  change Continuous (fun p : FiniteLinePath n => coordinates.comp (p.comp window))
  exact (ContinuousMap.continuous_postcomp coordinates).comp (ContinuousMap.continuous_precomp window)

example {ε T : Time} (hε : 0 < ε) (k : ℕ) :
    Continuous (restrictInfinite (k := k) (T := T) hε) := by
  let coordinates : C(ℕ → ℝ, Fin k → ℝ) :=
    ⟨fun x i => x (i : ℕ), continuous_pi (fun _ => continuous_apply _)⟩
  let window : C(Set.Icc ε T, PositiveTime) :=
    ⟨fun t => ⟨t.1, hε.trans_le t.2.1⟩, continuous_subtype_val.subtype_mk _⟩
  change Continuous (fun p : LinePath => coordinates.comp (p.comp window))
  exact (ContinuousMap.continuous_postcomp coordinates).comp (ContinuousMap.continuous_precomp window)

example : ∃ g : EPlus, IsExpNeg g := by
  let v : UpsilonPlus := ⟨((fun _ => 0), 1), by
    refine ⟨⟨fun _ _ _ => le_rfl, fun _ => le_rfl⟩, summable_zero, ?_⟩
    simp⟩
  let f : Entire := ⟨⟨fun z => Complex.exp (-z),
      Complex.continuous_exp.comp continuous_id.neg⟩,
    Complex.differentiable_exp.comp differentiable_id.neg⟩
  refine ⟨⟨f, v, ?_⟩, ?_⟩
  · intro z
    simp [f, v, positiveProduct]
  · intro z
    rfl

#print axioms theorem1_2
#print axioms corollary1_4
#print axioms ahnEnsembleExists
