import GLNSpde.Entire.HuaPickrellLogItoAlgebra
import GLNSpde.Entire.LogDerivativeItoCoefficients
import GLNSpde.Entire.HuaPickrellContourNoiseBracket

/-! Identification of the stopped value/jet Itô coefficients with the
logarithmic equation in (68). -/

noncomputable section

open Filter Set Complex
open scoped Topology BigOperators

namespace GLNSpde
open Draft

private theorem hpJetLinear_covariation_apply (z w : ℂ) (f : LP (1/2))
    (r d q e : Bool) :
    jetCovariationContract (fun i j => hpSpectralJetRealCovariance z w i j f)
      (fun i => hpJetLinear r d (Pi.single i 1)) (fun j => hpJetLinear q e (Pi.single j 1)) =
      hpSpectralDoubleJet d e (hpJetKernel f) (hpJetSite z w r) (hpJetSite z w q) :=
  hpJetLinear_covariation z w f r d q e

theorem hpJetDriftContract_eq (s z w : ℂ) (f : LP (1/2)) (r : Bool) (x : HPJetIndex → ℝ)
    (hX : ∀ d, hpJetLinear r d x = hpSpectralJet d f.val.val (hpJetSite z w r))
    (hz : f.val.val (hpJetSite z w r) ≠ 0) :
    let A := hpJetLinear r true
    let B := hpJetLinear r false
    let C := fun i j => hpSpectralJetRealCovariance z w i j f
    let D := fun i => hpSpectralJetDrift s z w i f
    (∑ i, complexQuotientGradient A B x i * (D i : ℂ)) +
      (1 / 2 : ℂ) * ∑ i, ∑ j, complexQuotientHessian A B x i j * (C i j : ℂ) =
      deriv (hpLogarithmicDrift s f.val) (hpJetSite z w r) := by
  let u := hpJetSite z w r
  have hA : Differentiable ℂ (hpDrift s f.val.val) := by
    unfold hpDrift
    have hf : Differentiable ℂ (f.val.val : ℂ → ℂ) := f.val.property
    have idD : Differentiable ℂ (fun z : ℂ => z) := differentiable_id
    exact ((((idD.const_mul _).add (idD.pow 2)).neg.mul hf).sub
      ((idD.const_mul _).mul hf.deriv)).sub ((idD.pow 2).mul hf.deriv.deriv)
  have hEq : hpLogarithmicDrift s f.val =ᶠ[𝓝 u]
      fun a => hpDrift s f.val.val a / f.val.val a -
        (2 : ℂ) * covariationDensity f.val.val a a / (2 * (f.val.val a)^2) := by
    filter_upwards [f.val.val.continuous.continuousAt.eventually (isOpen_ne.mem_nhds hz)] with a ha
    rw [hpLogarithmicDrift_eq_normalized s f.val a ha]
    congr 1
    ring
  have hLeft : deriv (fun a => covariationDensity f.val.val a u) u =
      deriv (covariationDensity f.val.val u) u := by
    congr 1
    exact funext (fun a => covariationDensity_comm f.val a u)
  dsimp only
  rw [jetDriftContract_quotient, hEq.deriv_eq, deriv_normalizedSPDEDrift f.val _ 2 _ hz (hA u)]
  simp only [hpJetLinear_spectralJetDrift, hX, hpJetLinear_covariation_apply,
    hpSpectralDoubleJet, hpSpectralJet, Bool.false_eq_true, ite_true, ite_false,
    show hpJetKernel f = fun a b => (2 : ℂ) * covariationDensity f.val.val a b from rfl,
    deriv_const_mul_field, deriv_const_mul_field']
  rw [show deriv (fun a => covariationDensity f.val.val a (hpJetSite z w r)) (hpJetSite z w r) =
      deriv (covariationDensity f.val.val (hpJetSite z w r)) (hpJetSite z w r) from hLeft]
  ring

theorem hpJetCovariationContract_eq (z w : ℂ) (f : LP (1/2)) (r q : Bool) (x : HPJetIndex → ℝ)
    (hX : ∀ b d, hpJetLinear b d x = hpSpectralJet d f.val.val (hpJetSite z w b))
    (hz : f.val.val (hpJetSite z w r) ≠ 0) (hw : f.val.val (hpJetSite z w q) ≠ 0) :
    jetCovariationContract (fun i j => hpSpectralJetRealCovariance z w i j f)
      (complexQuotientGradient (hpJetLinear r true) (hpJetLinear r false) x)
      (complexQuotientGradient (hpJetLinear q true) (hpJetLinear q false) x) =
      hpLogarithmicNoiseBracketDensity f (hpJetSite z w r) (hpJetSite z w q) := by
  have hfun : (fun a b => (2 : ℂ) * logarithmicCovariationKernel f.val a b) =
      fun a b => (2 : ℂ) * covariationDensity f.val.val a b / (f.val.val a * f.val.val b) := by
    funext a b
    unfold logarithmicCovariationKernel
    ring
  unfold hpLogarithmicNoiseBracketDensity
  rw [show (fun a => deriv (fun b => 2 * logarithmicCovariationKernel f.val a b) (hpJetSite z w q)) =
    (fun a => deriv (fun b => (2 : ℂ) * covariationDensity f.val.val a b /
      (f.val.val a * f.val.val b)) (hpJetSite z w q)) from
    funext fun a => congrArg (fun F => deriv (F a) (hpJetSite z w q)) hfun]
  rw [mixed_deriv_normalizedSPDEBracket f.val 2 _ _ hz hw, jetCovariationContract_quotient]
  simp only [hX, hpJetLinear_covariation_apply, hpSpectralDoubleJet, hpSpectralJet,
    Bool.false_eq_true, ite_true, ite_false,
    show hpJetKernel f = fun a b => (2 : ℂ) * covariationDensity f.val.val a b from rfl,
    deriv_const_mul_field, deriv_const_mul_field']
  ring

end GLNSpde
