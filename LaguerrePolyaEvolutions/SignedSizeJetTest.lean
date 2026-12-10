module

public import LaguerrePolyaEvolutions.SignedJetItoData
public import LaguerrePolyaEvolutions.BoundedItoSquare

/-! The polynomial of the two signed real jets that gives the canonical size,
together with its exact drift and square density in (26)–(27). -/

@[expose] public section
noncomputable section

open scoped BigOperators

namespace LaguerrePolyaEvolutions

open GLNSpde.Draft

/-- The polynomial expressing size in the real first and second jets. -/
def signedSizeJetTest (x : Bool → ℝ) : ℝ := 2 * x false ^ 2 - x true

theorem contDiff_signedSizeJetTest : ContDiff ℝ 2 signedSizeJetTest := by
  unfold signedSizeJetTest
  fun_prop

private def jetProj (i : Bool) : (Bool → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i

private theorem fderiv_signedSizeJetTest (x : Bool → ℝ) :
    fderiv ℝ signedSizeJetTest x = (4 * x false) • jetProj false - jetProj true := by
  have hf := (jetProj false).hasFDerivAt (x := x)
  have ht := (jetProj true).hasFDerivAt (x := x)
  have he := (((hf.pow 2).const_mul 2).sub ht).fderiv
  change fderiv ℝ signedSizeJetTest x = _ at he
  rw [he]
  ext y
  simp only [sub_apply, smul_apply, smul_eq_mul, jetProj, ContinuousLinearMap.proj_apply]
  ring

private theorem fderiv_fderiv_signedSizeJetTest (x : Bool → ℝ) :
    fderiv ℝ (fderiv ℝ signedSizeJetTest) x =
      ((4 : ℝ) • jetProj false).smulRight (jetProj false) := by
  have hf := ((jetProj false).hasFDerivAt (x := x)).const_mul (4 : ℝ)
  have ht := hasFDerivAt_const (𝕜 := ℝ) (jetProj true) x
  have he := ((hf.smul_const (jetProj false)).sub ht).fderiv
  change fderiv ℝ (fun y : Bool → ℝ => (4 * y false) • jetProj false - jetProj true) x = _ at he
  rw [show fderiv ℝ signedSizeJetTest =
      (fun y : Bool → ℝ => (4 * y false) • jetProj false - jetProj true)
    from funext fderiv_signedSizeJetTest, he, sub_zero]

private theorem signedSizeJetTest_first (x : Bool → ℝ) (i : Bool) :
    itoFirstOrder signedSizeJetTest x i = if i then -1 else 4 * x false := by
  rw [itoFirstOrder, fderiv_signedSizeJetTest]
  cases i <;> simp [jetProj]

private theorem signedSizeJetTest_second (x : Bool → ℝ) (i j : Bool) :
    itoSecondOrder signedSizeJetTest x i j = if i || j then 0 else 4 := by
  rw [itoSecondOrder, fderiv_fderiv_signedSizeJetTest]
  cases i <;> cases j <;> simp [jetProj]

theorem signedSizeJetTest_value (g : E) :
    signedSizeJetTest (fun i => signedJetValue g i) = signedSize g := by
  simp [signedSizeJetTest, signedJetValue, signedSecondJet, signedSize]
  ring

theorem signedSizeJetTest_generator (a b : ℝ) (g : E) :
    itoGenerator signedSizeJetTest (fun i => signedJetValue g i)
      (fun i => signedJetDrift a b g i) (fun i j => signedJetCovariance g i j) =
    signedSizeDrift a b g := by
  simp [itoGenerator, signedSizeJetTest_first, signedSizeJetTest_second,
    signedJetValue, signedJetDrift, signedSecondJetDrift, signedGammaDrift, signedSecondJet,
    signedSizeDrift, signedSize]
  ring

theorem signedSizeJetTest_squareDensity (g : E) :
    (∑ i, ∑ j, itoFirstOrder signedSizeJetTest (fun k => signedJetValue g k) i *
      itoFirstOrder signedSizeJetTest (fun k => signedJetValue g k) j * signedJetCovariance g i j) =
      (signedSizeCovarianceCoefficient g).re := by
  simp [signedSizeJetTest_first, signedJetValue, signedJetCovariance,
    signedJetSign, signedSizeCovarianceCoefficient, signedMixedZeroJetDensity, Complex.add_re,
    Complex.mul_re, Complex.mul_im, pow_two]
  ring

end LaguerrePolyaEvolutions
