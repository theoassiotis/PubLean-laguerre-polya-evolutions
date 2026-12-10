import GLNSpde.Entire.CovariationJets
import GLNSpde.Entire.HuaPickrellLogAnalyticPath

/-! The drift and covariation from Itô on the quotient of the first
spectral derivative by the value. The identities also apply on the
removable diagonal of the complex bracket. -/

noncomputable section
open Filter Set
open scoped Topology

namespace GLNSpde
open Draft

/-- The derivative in the variable endpoint of the divided slope at
its basepoint is half of the second derivative. -/
theorem two_mul_deriv_dslope_same {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    2 * deriv (dslope f z) z = deriv₂ f z := by
  let g := dslope f z
  have hg : Differentiable ℂ g :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope (s := univ)
      (Filter.univ_mem : univ ∈ 𝓝 z)).mpr hf.differentiableOn)
  have hF : f = fun w => (w - z) * g w + f z := by
    funext w
    change f w = (w-z) • (dslope f z w) + f z
    rw [sub_smul_dslope, sub_add_cancel]
  have hD : deriv f = fun w => g w + (w - z) * deriv g w := by
    funext w
    have hd := (((hasDerivAt_id w).sub_const z).fun_mul (hg w).hasDerivAt).add_const (f z)
    rw [hF]
    simpa only [one_mul, id_eq] using hd.deriv
  change 2 * deriv g z = deriv (deriv f) z
  rw [hD]
  have hg' : Differentiable ℂ (deriv g) := hg.deriv
  have hd := (hg z).hasDerivAt.fun_add (((hasDerivAt_id z).sub_const z).fun_mul (hg' z).hasDerivAt)
  simpa only [id_eq, sub_self, one_mul, zero_mul, add_zero, two_mul] using hd.deriv.symm

/-- The diagonal derivative differentiates both arguments. The two
one-sided spectral derivatives coincide by symmetry. -/
theorem hasDerivAt_covariationDensity_diagonal (f : Entire) (z : ℂ) :
    HasDerivAt (fun w => covariationDensity f.val w w)
      (2 * deriv (covariationDensity f.val z) z) z := by
  let G (w : ℂ) := (deriv f.val w)^2 - f.val w * deriv₂ f.val w
  let H (w : ℂ) := deriv f.val z * dslope f.val z w - f.val z * dslope (deriv f.val) z w
  let d : ℂ := deriv f.val z * deriv₂ f.val z - f.val z * deriv (deriv₂ f.val) z
  have hD (w : ℂ) : HasDerivAt G (deriv f.val w * deriv₂ f.val w -
      f.val w * deriv (deriv₂ f.val) w) w := by
    have hd : HasDerivAt (deriv f.val) (deriv₂ f.val w) w :=
      ((differentiable_deriv_entire f) w).hasDerivAt
    have hd₂ : HasDerivAt (deriv₂ f.val) (deriv (deriv₂ f.val) w) w :=
      ((differentiable_deriv_entire (entireDeriv f)) w).hasDerivAt
    have he := (hd.pow 2).fun_sub ((f.property w).hasDerivAt.fun_mul hd₂)
    have hcoef : (2 : ℂ) * deriv f.val w * deriv₂ f.val w -
        (deriv f.val w * deriv₂ f.val w + f.val w * deriv (deriv₂ f.val) w) =
        deriv f.val w * deriv₂ f.val w - f.val w * deriv (deriv₂ f.val) w := by ring
    simpa only [G, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, hcoef] using he
  have hDerH : HasDerivAt H (d / 2) z := by
    have hf : Differentiable ℂ (f.val : ℂ → ℂ) := f.property
    have hdf := differentiable_deriv_entire f
    have hd := (((differentiable_dslope_entire hf z) z).hasDerivAt.const_mul (deriv f.val z)).fun_sub
      (((differentiable_dslope_entire hdf z) z).hasDerivAt.const_mul (f.val z))
    convert hd using 1
    have h₁ := two_mul_deriv_dslope_same hf z
    have h₂ := two_mul_deriv_dslope_same hdf z
    change d / 2 = deriv f.val z * deriv (dslope f.val z) z -
      f.val z * deriv (dslope (deriv f.val) z) z
    change 2 * deriv (dslope (deriv f.val) z) z = deriv (deriv₂ f.val) z at h₂
    dsimp only [d]
    rw [← h₁, ← h₂]
    ring
  have hHz : H z = G z := by simp [H, G, dslope_same, deriv₂, pow_two]
  have hRight : HasDerivAt (covariationDensity f.val z) (z * G z + z^2 * (d/2)) z := by
    have hd : HasDerivAt (fun w => z * w * H w) (z * 1 * H z + z * z * (d/2)) z :=
      ((hasDerivAt_id z).const_mul z).fun_mul hDerH
    have he : covariationDensity f.val z = fun w => z * w * H w :=
      funext fun w => covariationDensity_eq_dslope f z w
    rw [he]
    convert hd using 1
    rw [hHz]
    ring
  have hDiag : (fun w => covariationDensity f.val w w) = fun w => w^2 * G w := by
    funext w
    simp only [covariationDensity, ite_true, G]
  rw [hDiag, hRight.deriv]
  have hd : HasDerivAt (fun w => w^2 * G w) (2*z*G z + z^2*d) z := by
    simpa only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, d]
      using ((hasDerivAt_id z).pow 2).fun_mul (hD z)
  convert hd using 1
  ring

/-- Drift of the complex derivative quotient, after the Itô correction,
is the spectral derivative of the drift of the normalized logarithm. -/
theorem deriv_normalizedSPDEDrift (f : Entire) (A : ℂ → ℂ) (k z : ℂ)
    (hf : f.val z ≠ 0) (hA : DifferentiableAt ℂ A z) :
    deriv (fun x => A x / f.val x - k * covariationDensity f.val x x / (2 * (f.val x)^2)) z =
      deriv A z / f.val z - deriv f.val z * A z / (f.val z)^2 +
        k * (deriv f.val z * covariationDensity f.val z z / (f.val z)^3 -
             deriv (covariationDensity f.val z) z / (f.val z)^2) := by
  have H := (f.property z).hasDerivAt
  have hden : HasDerivAt (fun x => 2 * (f.val x)^2) (4 * f.val z * deriv f.val z) z := by
    convert ((H.pow 2).const_mul 2) using 1
    norm_num
    ring
  have hden' : 2 * (f.val z)^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hf)
  have hnum := (hasDerivAt_covariationDensity_diagonal f z).const_mul k
  have ht := (hA.hasDerivAt.fun_div H hf).fun_sub (hnum.fun_div hden hden')
  rw [ht.deriv]
  field_simp [hf]
  ring

/-- The bilinear bracket of the two quotient noises is the mixed spectral
derivative of the normalized bracket, including at coincident points. -/
theorem mixed_deriv_normalizedSPDEBracket (f : Entire) (k z w : ℂ)
    (hz : f.val z ≠ 0) (hw : f.val w ≠ 0) :
    deriv (fun a => deriv (fun b => k * covariationDensity f.val a b /
      (f.val a * f.val b)) w) z =
      k * (deriv (fun a => deriv (covariationDensity f.val a) w) z / (f.val z * f.val w)
        - deriv (fun a => covariationDensity f.val a w) z * deriv f.val w /
          (f.val z * (f.val w)^2)
        - deriv (covariationDensity f.val z) w * deriv f.val z / ((f.val z)^2 * f.val w)
        + covariationDensity f.val z w * deriv f.val z * deriv f.val w /
          ((f.val z)^2 * (f.val w)^2)) := by
  have hn : ∀ᶠ a in 𝓝 z, f.val a ≠ 0 :=
    f.val.continuous.continuousAt.eventually (isOpen_ne.mem_nhds hz)
  let Q (a : ℂ) := deriv (covariationDensity f.val a) w / f.val w -
    covariationDensity f.val a w * deriv f.val w / (f.val w)^2
  have hEq : (fun a => deriv (fun b => k * covariationDensity f.val a b /
          (f.val a * f.val b)) w) =ᶠ[𝓝 z] fun a => k * Q a / f.val a := by
    filter_upwards [hn] with a ha
    have hN := ((differentiable_covariationDensity_right f a w).hasDerivAt.const_mul k)
    have hD := ((f.property w).hasDerivAt.const_mul (f.val a))
    rw [(hN.fun_div hD (mul_ne_zero ha hw)).deriv]
    dsimp only [Q]
    field_simp [ha, hw]
  rw [hEq.deriv_eq]
  have hDR := ((differentiable_covariationDensity_mixed f w z).hasDerivAt.div_const (f.val w))
  have hDL := ((differentiable_covariationDensity_left f w z).hasDerivAt.mul_const (deriv f.val w)).div_const ((f.val w)^2)
  have hs := (((hDR.fun_sub hDL).const_mul k).fun_div (f.property z).hasDerivAt hz)
  rw [hs.deriv]
  field_simp [hz, hw]
  ring

end GLNSpde
