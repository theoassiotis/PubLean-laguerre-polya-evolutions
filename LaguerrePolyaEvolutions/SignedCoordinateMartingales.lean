module

public import LaguerrePolyaEvolutions.CauchyCovariation
public import LaguerrePolyaEvolutions.SignedMomentAlgebra

/-! The first two real coordinate martingales and the trace-square compensator
in Lemma 2.4, arXiv:2611.08073v1. All statements use the supplied weak solution's
original filtration; no stochastic change-of-variables rule is introduced. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open GLNSpde GLNSpde.Draft
open scoped NNReal

namespace LaguerrePolyaEvolutions

/-- The real value of the second spectral derivative at zero. -/
def signedSecondJet (g : E) : ℝ := signedGamma g ^ 2 - signedDelta g

def signedGammaDrift (a b : ℝ) (g : E) : ℝ := 2 * (b - a * signedGamma g)

def signedSecondJetDrift (a b : ℝ) (g : E) : ℝ :=
  4 * b * signedGamma g - 2 - 2 * (2 * a + 1) * signedSecondJet g

def signedGammaResidual {Ω : Type} (a b : ℝ) (X : Ω → Path E) (t : Time) (ω : Ω) : ℝ :=
  signedGamma (X ω t) - signedGamma (X ω 0) -
    timeIntegral (fun r => signedGammaDrift a b (X ω r)) t

def signedSecondJetResidual {Ω : Type} (a b : ℝ) (X : Ω → Path E) (t : Time) (ω : Ω) : ℝ :=
  signedSecondJet (X ω t) - signedSecondJet (X ω 0) -
    timeIntegral (fun r => signedSecondJetDrift a b (X ω r)) t

@[fun_prop] lemma continuous_signedSecondJet : Continuous signedSecondJet :=
  (continuous_signedGamma.pow 2).sub continuous_signedDelta

@[fun_prop] lemma continuous_signedGammaDrift (a b : ℝ) : Continuous (signedGammaDrift a b) :=
  (continuous_const.sub (continuous_signedGamma.const_mul a)).const_mul 2

@[fun_prop] lemma continuous_signedSecondJetDrift (a b : ℝ) : Continuous (signedSecondJetDrift a b) :=
  ((continuous_signedGamma.const_mul (4*b)).sub continuous_const).sub
    (continuous_signedSecondJet.const_mul (2*(2*a+1)))

@[simp] lemma signedGammaResidual_zero {Ω : Type} (a b : ℝ) (X : Ω → Path E) (ω : Ω) :
    signedGammaResidual a b X 0 ω = 0 := by simp [signedGammaResidual, timeIntegral]

@[simp] lemma signedSecondJetResidual_zero {Ω : Type} (a b : ℝ) (X : Ω → Path E) (ω : Ω) :
    signedSecondJetResidual a b X 0 ω = 0 := by simp [signedSecondJetResidual, timeIntegral]


private lemma timeIntegral_ofReal (f : Time → ℝ) (t : Time) :
    timeIntegral (fun r => (f r : ℂ)) t = ((timeIntegral f t : ℝ) : ℂ) :=
  intervalIntegral.integral_ofReal

private lemma timeIntegral_neg (f : Time → ℂ) (t : Time) :
    timeIntegral (fun r => -f r) t = -timeIntegral f t := intervalIntegral.integral_neg

private lemma iteratedDeriv_two (f : ℂ → ℂ) : iteratedDeriv 2 f = deriv₂ f := by
  rw [show 2 = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rfl

/-- The first spectral residual equals minus the real trace residual, including
the time-integrated drift. This is a deterministic identity of paths. -/
lemma deriv_signedResidual_zero {Ω : Type} (a b : ℝ) (X : Ω → Path E) (t : Time) (ω : Ω) :
    deriv (fun z => residual Subtype.val (signedDrift a b) X z t ω) 0 =
      -(signedGammaResidual a b X t ω : ℂ) := by
  have hD (g : E) : deriv (signedDrift a b g.1.1) 0 = -(signedGammaDrift a b g : ℂ) := by
    simpa only [signedGammaDrift, neg_neg] using congrArg Neg.neg (signedGamma_drift_coefficient a b g)
  have h := iteratedDeriv_signedResidual (X := X) a b 0 1 t ω
  simp only [iteratedDeriv_one, signed_deriv_zero] at h
  rw [h]
  simp_rw [hD]
  rw [timeIntegral_neg, timeIntegral_ofReal]
  unfold signedGammaResidual
  push_cast
  ring

/-- The second spectral residual is the real second-jet residual. -/
lemma deriv₂_signedResidual_zero {Ω : Type} (a b : ℝ) (X : Ω → Path E) (t : Time) (ω : Ω) :
    deriv₂ (fun z => residual Subtype.val (signedDrift a b) X z t ω) 0 =
      (signedSecondJetResidual a b X t ω : ℂ) := by
  have hD (g : E) : deriv₂ (signedDrift a b g.1.1) 0 = (signedSecondJetDrift a b g : ℂ) := by
    rw [deriv₂, (signedDrift_jet a b g).second.deriv]
    unfold signedSecondJetDrift signedSecondJet
    push_cast
    ring
  have hJ (g : E) : deriv₂ g.1.1 0 = (signedSecondJet g : ℂ) := by
    rw [signed_deriv₂_zero]
    simp only [signedSecondJet, Complex.ofReal_sub, Complex.ofReal_pow]
  have h := iteratedDeriv_signedResidual (X := X) a b 0 2 t ω
  simp only [iteratedDeriv_two, hJ] at h
  rw [h]
  simp_rw [hD]
  rw [timeIntegral_ofReal]
  unfold signedSecondJetResidual
  push_cast
  rfl

lemma continuous_signedGammaResidual {Ω : Type} (a b : ℝ) (X : Ω → Path E) (ω : Ω) :
    Continuous (fun t => signedGammaResidual a b X t ω) := by
  have h := Complex.continuous_re.comp
    (continuous_iteratedDeriv_signedResidual (X := X) a b 0 1 ω)
  have hneg : Continuous (fun t => -signedGammaResidual a b X t ω) := by
    simpa only [Function.comp_def, iteratedDeriv_one, deriv_signedResidual_zero, Complex.neg_re, Complex.ofReal_re] using h
  simpa only [Pi.neg_def, neg_neg] using hneg.neg

lemma continuous_signedSecondJetResidual {Ω : Type} (a b : ℝ) (X : Ω → Path E) (ω : Ω) :
    Continuous (fun t => signedSecondJetResidual a b X t ω) := by
  have h := Complex.continuous_re.comp
    (continuous_iteratedDeriv_signedResidual (X := X) a b 0 2 ω)
  simpa only [Function.comp_def, iteratedDeriv_two, deriv₂_signedResidual_zero, Complex.ofReal_re] using h

private lemma realLocalMartingale_neg {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration Time m} {M : Process Ω ℝ} (hM : isLocalMartingale P F M) :
    isLocalMartingale P F (fun t ω => -M t ω) := by
  obtain ⟨τ, hτ, hEx, hMart⟩ := hM
  refine ⟨τ, hτ, hEx, fun n => ?_⟩
  convert (hMart n).neg using 1
  funext t ω
  rfl

/-- The trace drift equation (25), on the original weak filtration. -/
lemma signedGammaResidual_isLocalMartingale {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {X : Ω → Path E} {a b : ℝ}
    (hX : WeakSolution Subtype.val (signedDrift a b) QHP P F X) :
    isLocalMartingale (P : Measure Ω) F (signedGammaResidual a b X) := by
  have h := (signedWeakSolution_isComplexLocalMartingale_iteratedDeriv hX 0 1).1
  have he (t : Time) (ω : Ω) :
      (iteratedDeriv 1 (X ω t).1.1 0 - iteratedDeriv 1 (X ω 0).1.1 0 -
        timeIntegral (fun r => iteratedDeriv 1 (signedDrift a b (X ω r).1.1) 0) t).re =
      -signedGammaResidual a b X t ω := by
    rw [← iteratedDeriv_signedResidual a b 0 1 t ω]
    simp only [iteratedDeriv_one, deriv_signedResidual_zero, Complex.neg_re, Complex.ofReal_re]
  simp_rw [he] at h
  simpa only [neg_neg] using realLocalMartingale_neg h

/-- The real equation for `g''(0) = Γ²−Δ`, before any Itô transformation of Γ². -/
lemma signedSecondJetResidual_isLocalMartingale {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {X : Ω → Path E} {a b : ℝ}
    (hX : WeakSolution Subtype.val (signedDrift a b) QHP P F X) :
    isLocalMartingale (P : Measure Ω) F (signedSecondJetResidual a b X) := by
  have h := (signedWeakSolution_isComplexLocalMartingale_iteratedDeriv hX 0 2).1
  have he (t : Time) (ω : Ω) :
      (iteratedDeriv 2 (X ω t).1.1 0 - iteratedDeriv 2 (X ω 0).1.1 0 -
        timeIntegral (fun r => iteratedDeriv 2 (signedDrift a b (X ω r).1.1) 0) t).re =
      signedSecondJetResidual a b X t ω := by
    rw [← iteratedDeriv_signedResidual a b 0 2 t ω]
    simp only [iteratedDeriv_two, deriv₂_signedResidual_zero, Complex.ofReal_re]
  simpa only [he] using h

/-- The bilinear `k=l=1` compensation gives the real trace martingale's
square compensator `∫2δ`, without applying Itô's formula to the trace process. -/
lemma signedGammaResidual_sq_compensated_isLocalMartingale {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {X : Ω → Path E} {a b : ℝ}
    (hX : WeakSolution Subtype.val (signedDrift a b) QHP P F X) :
    isLocalMartingale (P : Measure Ω) F (fun t ω =>
      (signedGammaResidual a b X t ω)^2 - timeIntegral (fun r => 2 * signedDelta (X ω r)) t) := by
  have h := (signedWeakSolution_isComplexLocalMartingale_mixedCovariation hX 0 0 1 1).1
  have hK (g : E) :
      iteratedDeriv 1 (fun z => iteratedDeriv 1 (QHP g.1 z) 0) 0 =
        ((2 * signedDelta g : ℝ) : ℂ) := by
    simp only [iteratedDeriv_one]
    rw [QHP_mixed_deriv_zero]
    push_cast
    rfl
  simp_rw [iteratedDeriv_one, deriv_signedResidual_zero] at h
  have hK' (g : E) : deriv (fun z => deriv (QHP g.1 z) 0) 0 =
      ((2 * signedDelta g : ℝ) : ℂ) := by simpa only [iteratedDeriv_one] using hK g
  simp_rw [hK', timeIntegral_ofReal] at h
  simpa only [neg_mul_neg, ← Complex.ofReal_mul, Complex.sub_re, Complex.ofReal_re, pow_two] using h

end LaguerrePolyaEvolutions
