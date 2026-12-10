module

public import GLNSpde.Finite.LogDoobFiniteCharacteristic
public import GLNSpde.Finite.Proposition217

/-! The actual strict finite GL particle law of (7) and its finite
reverse-characteristic-polynomial SPDE. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal

namespace GLNSpde

open Draft

/-- The canonical Brownian family of the unconditional strict log law. -/
theorem strictCanonicalLogDriver_isBrownianFamily (θ : ℝ) {n : ℕ} (x : StrictY n) :
    isBrownianFamily (strictLogPathMeasure θ x) (strictLogPathFiltration n)
      (vectorBrownianPath (strictCanonicalLogDriver θ) (strictCanonicalLogDriver_continuous θ)) :=
  strictCanonicalLogDriver_brownian θ x (canonicalLogSpectralFiniteIdentity_proved θ x)

/-- Equation (7) on the actual strict physical law carried in the closed
nonnegative chamber. The finite log Doob construction supplies the noise. -/
theorem strictCanonicalPhysicalLaw_solvesSDE_proved (θ : ℝ) {n : ℕ} (x : StrictY n) :
    solvesSDE (strictCanonicalPhysicalLaw θ x)
      (fun y i => y.val i) (fun y i => y.val i) (fun y i => glFiniteDrift θ y.val i) :=
  strictCanonicalPhysicalLaw_solvesSDE θ x (canonicalLogSpectralFiniteIdentity_proved θ x)

/-- The strict finite GL law from a physical decreasing positive row. -/
def strictGLFiniteLaw (θ : ℝ) {n : ℕ} (x : StrictWPlus n) : PathLaw (WPlus n) :=
  strictCanonicalPhysicalLaw θ ((positiveLogChamberHomeomorph n).symm x)

theorem strictGLFiniteLaw_start (θ : ℝ) {n : ℕ} (x : StrictWPlus n) :
    startsAt (strictGLFiniteLaw θ x) x.val := by
  have h := strictCanonicalPhysicalLaw_start θ ((positiveLogChamberHomeomorph n).symm x)
  change startsAt (strictGLFiniteLaw θ x)
    ((positiveLogChamberHomeomorph n) ((positiveLogChamberHomeomorph n).symm x)).val at h
  rwa [Homeomorph.apply_symm_apply] at h

theorem strictGLFiniteLaw_solvesSDE (θ : ℝ) {n : ℕ} (x : StrictWPlus n) :
    solvesSDE (strictGLFiniteLaw θ x)
      (fun y i => y.val i) (fun y i => y.val i) (fun y i => glFiniteDrift θ y.val i) :=
  strictCanonicalPhysicalLaw_solvesSDE_proved θ ((positiveLogChamberHomeomorph n).symm x)

theorem strictGLFiniteLaw_terminal (θ : ℝ) {n : ℕ} (x : StrictWPlus n) (T : Time) :
    (strictGLFiniteLaw θ x : Measure (Path (WPlus n))).map (fun p => p T) =
      (glStrictDoobKernel θ n T x).map Subtype.val := by
  have h := strictCanonicalPhysicalLaw_terminal θ ((positiveLogChamberHomeomorph n).symm x) T
  rw [Homeomorph.apply_symm_apply] at h
  exact h

/-- Proposition 2.17 for the actual strict finite GL paths. The (1/N)
factor is internal to the checked finite polynomial law. -/
theorem strictGLFinitePolynomialLaw_solvesSPDE (θ : ℝ) {n : ℕ} (x : StrictWPlus n) :
    solvesSPDE Subtype.val (finiteGLPolynomialLaw (strictGLFiniteLaw θ x)) (glDrift θ) 1 :=
  finiteGLPolynomialLaw_solvesSPDE θ _ (strictGLFiniteLaw_solvesSDE θ x)

end GLNSpde
