module

public import GLNSpde.Finite.Polynomial
public import LaguerreEvolution.Internal.VectorItoDerivatives
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! Particle-coordinate derivatives for the real vector Itô formula in
Proposition 2.17. Only diagonal second derivatives enter its correction. -/

@[expose] public section

open scoped BigOperators
open LaguerreGeneral.Internal

namespace GLNSpde

open Draft

variable {n : ℕ}

theorem contDiff_reversePolynomial_row (z : ℂ) :
    ContDiff ℝ 2 (fun x : Fin n → ℝ => reversePolynomial x z) := by
  unfold reversePolynomial
  have h (s : Finset (Fin n)) :
      ContDiff ℝ 2 (fun x : Fin n → ℝ => ∏ i ∈ s, (1 - z * (x i : ℂ))) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using contDiff_const
    | insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      have hi' : ContDiff ℝ 2 (fun x : Fin n → ℝ => Complex.ofRealCLM (x i)) :=
        Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ : Fin n => ℝ) i)
      exact (contDiff_const.sub (contDiff_const.mul hi')).mul ih
  exact h Finset.univ

private theorem omitOne_line (x : Fin n → ℝ) (i : Fin n) (z : ℂ) (u : ℝ) :
    omitOne (x + u • Pi.single i 1) i z = omitOne x i z := by
  unfold omitOne
  apply Finset.prod_congr rfl
  intro j hj
  have hji := (Finset.mem_erase.mp hj).1
  simp [Pi.single_eq_of_ne hji]

private theorem deriv_line (x : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun u : ℝ => x + u • Pi.single i 1) (Pi.single i 1) (0 : ℝ) := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add x

private theorem hasDerivAt_reversePolynomial_row
    (x : Fin n → ℝ) (i : Fin n) (z : ℂ) :
    HasDerivAt (fun u : ℝ => reversePolynomial (x + u • Pi.single i 1) z)
      (particleDerivative x i z) (0 : ℝ) := by
  have hreal : HasDerivAt (fun u : ℝ => ((x i + u : ℝ) : ℂ)) (1 : ℂ) 0 := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_id' (0 : ℝ)).const_add (x i))
    simpa [Function.comp_def, Complex.ofRealCLM_apply] using h
  have hseg := ((hasDerivAt_const (0 : ℝ) (1 : ℂ)).fun_sub (hreal.const_mul z)).mul_const
    (omitOne x i z)
  have heq (u : ℝ) : reversePolynomial (x + u • Pi.single i 1) z =
      (1 - z * ((x i + u : ℝ) : ℂ)) * omitOne x i z := by
    rw [reversePolynomial_factor (x + u • Pi.single i 1) i z, omitOne_line]
    simp
  simpa only [heq, particleDerivative, mul_one, zero_sub] using hseg

/-- The single-factor derivative used before (48), as a real directional
derivative followed by either complex projection. -/
theorem vectorPartial_reversePolynomial (L : ℂ →L[ℝ] ℝ)
    (x : Fin n → ℝ) (i : Fin n) (z : ℂ) :
    vectorPartial (fun y => L (reversePolynomial y z)) i x = L (particleDerivative x i z) := by
  have hd : DifferentiableAt ℝ (fun y => L (reversePolynomial y z)) x :=
    L.differentiableAt.comp x ((contDiff_reversePolynomial_row z).differentiable (by decide) x)
  have hx := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (deriv_line x i) (by simp)
  have hL := L.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_reversePolynomial_row x i z)
  exact hx.deriv.symm.trans hL.deriv

/-- The reverse polynomial is affine in each particle separately, so every
diagonal particle-coordinate second derivative vanishes. -/
theorem vectorSecondPartial_reversePolynomial_self (L : ℂ →L[ℝ] ℝ)
    (x : Fin n → ℝ) (i : Fin n) (z : ℂ) :
    vectorSecondPartial (fun y => L (reversePolynomial y z)) i i x = 0 := by
  let f : (Fin n → ℝ) → ℝ := fun y => L (reversePolynomial y z)
  have hf : ContDiff ℝ 2 f := L.contDiff.comp (contDiff_reversePolynomial_row z)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by decide)).differentiable_one x
  let v : Fin n → ℝ := Pi.single i 1
  have hpartial : fderiv ℝ (vectorPartial f i) x v = vectorSecondPartial f i i x := by
    unfold vectorPartial vectorSecondPartial
    change fderiv ℝ (fun y => fderiv ℝ f y v) x v = fderiv ℝ (fderiv ℝ f) x v v
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp [ContinuousLinearMap.flip_apply]
  have hrow : (fun u : ℝ => vectorPartial f i (x + u • v)) =
      (fun _ : ℝ => L (particleDerivative x i z)) := by
    funext u
    change vectorPartial (fun y => L (reversePolynomial y z)) i (x + u • v) = _
    rw [vectorPartial_reversePolynomial, particleDerivative, particleDerivative]
    rw [omitOne_line]
  have hD : DifferentiableAt ℝ (vectorPartial f i) x := by
    exact hd.clm_apply (differentiableAt_const _)
  have hc := hD.hasFDerivAt.comp_hasDerivAt_of_eq 0 (deriv_line x i) (by simp)
  calc
    vectorSecondPartial f i i x = deriv (fun u : ℝ => vectorPartial f i (x + u • v)) 0 :=
      hpartial.symm.trans hc.deriv.symm
    _ = 0 := by simp [hrow]

end GLNSpde
