import GLNSpde.Entire.HuaPickrellSPDEJetFields
import GLNSpde.Stochastic.ComplexQuotientJets

/-! Complex reconstruction of the real-coordinate drift and bracket
contractions for the stopped Cauchy spectral jets. -/

noncomputable section

open Complex LaguerreGeneral.Internal
open scoped BigOperators ComplexConjugate

namespace GLNSpde
open Draft

/-- Read one complex value or first derivative from the pair of real
spectral jet coordinates. -/
def hpJetLinear (site order : Bool) : (HPJetIndex → ℝ) →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.proj (site, order, false)).prod
      (ContinuousLinearMap.proj (site, order, true)))

theorem hpJetLinear_apply (site order : Bool) (x : HPJetIndex → ℝ) :
    hpJetLinear site order x = (x (site,order,false) : ℂ) + (x (site,order,true) : ℂ) * I := by
  change Complex.equivRealProdCLM.symm (x (site,order,false), x (site,order,true)) = _
  exact Complex.equivRealProdCLM_symm_apply _

theorem hpJetLinear_stoppedJetProcess (z w : ℂ) (τ : HPJetPath → Time) (t : Time)
    (p : HPJetPath) (site order : Bool) :
    hpJetLinear site order (hpStoppedJetProcess z w τ t p) =
      hpSpectralJet order (p (min t (τ p))).val.val (hpJetSite z w site) := by
  rw [hpJetLinear_apply]
  simp [hpStoppedJetProcess, hpJetStateVector, complexProjection, Complex.re_add_im]

theorem hpJetLinear_spectralJetDrift (s z w : ℂ) (f : LP (1/2)) (site order : Bool) :
    hpJetLinear site order (fun i => hpSpectralJetDrift s z w i f) =
      hpSpectralJet order (hpDrift s f.val.val) (hpJetSite z w site) := by
  rw [hpJetLinear_apply]
  simp [hpSpectralJetDrift, complexProjection, Complex.re_add_im]

private def complexUnit (i : Bool) : ℂ := if i then I else 1

private theorem hpJetLinear_single (site order r d k : Bool) :
    hpJetLinear site order (Pi.single (r,d,k) 1) =
      if site = r ∧ order = d then complexUnit k else 0 := by
  cases site <;> cases order <;> cases r <;> cases d <;> cases k <;>
    simp [hpJetLinear_apply, complexUnit, Pi.single_apply]

theorem hpJetRealBracket_complex_sum (A B : ℂ) :
    (∑ i : Bool, ∑ j : Bool,
      complexUnit i * complexUnit j * (hpJetRealBracket i j (A, B) : ℂ)) = A := by
  apply Complex.ext <;>
    simp [Fintype.sum_bool, complexUnit, hpJetRealBracket, complexProjection,
      Complex.mul_re, Complex.mul_im] <;> ring

/-- Contracting the reconstructed complex jet directions against the
ordinary real bracket matrix returns the original bilinear spectral jet. -/
theorem hpJetLinear_covariation (z w : ℂ) (f : LP (1/2))
    (r d q e : Bool) :
    (∑ i : HPJetIndex, ∑ j : HPJetIndex,
      hpJetLinear r d (Pi.single i 1) * hpJetLinear q e (Pi.single j 1) *
        (hpSpectralJetRealCovariance z w i j f : ℂ)) =
      hpSpectralDoubleJet d e (hpJetKernel f) (hpJetSite z w r) (hpJetSite z w q) := by
  have h := hpJetRealBracket_complex_sum
    (hpSpectralDoubleJet d e (hpJetKernel f) (hpJetSite z w r) (hpJetSite z w q))
    (hpSpectralDoubleJet d e (hpJetKernel f) (hpJetSite z w r) (conj (hpJetSite z w q)))
  cases r <;> cases d <;> cases q <;> cases e <;>
    simpa [Fintype.sum_prod_type, Fintype.sum_bool, hpJetLinear_single,
      hpSpectralJetRealCovariance] using h

/-- A complex quotient's gradient along one real coordinate, written
before projection onto the real or imaginary component. -/
def complexQuotientGradient {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : (ι → ℝ) →L[ℝ] ℂ) (x : ι → ℝ) (i : ι) : ℂ :=
  A (Pi.single i 1) / B x - A x * B (Pi.single i 1) / (B x)^2

/-- The corresponding symmetric Hessian entry. -/
def complexQuotientHessian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : (ι → ℝ) →L[ℝ] ℂ) (x : ι → ℝ) (i j : ι) : ℂ :=
  let a (k : ι) := A (Pi.single k 1)
  let b (k : ι) := B (Pi.single k 1)
  2 * A x * b i * b j / (B x)^3 - (a i * b j + a j * b i) / (B x)^2

theorem vectorPartial_complexQuotientGradient {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : (ι → ℝ) →L[ℝ] ℂ) (L : ℂ →L[ℝ] ℝ) {x : ι → ℝ}
    (hx : B x ≠ 0) (i : ι) :
    vectorPartial (fun y => L (A y / B y)) i x = L (complexQuotientGradient A B x i) :=
  (vectorPartials_complexQuotientObservation A B L hx i i).1

theorem vectorSecondPartial_complexQuotientHessian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : (ι → ℝ) →L[ℝ] ℂ) (L : ℂ →L[ℝ] ℝ) {x : ι → ℝ}
    (hx : B x ≠ 0) (i j : ι) :
    vectorSecondPartial (fun y => L (A y / B y)) i j x = L (complexQuotientHessian A B x i j) :=
  (vectorPartials_complexQuotientObservation A B L hx i j).2


section Contractions

variable {ι : Type*} [Fintype ι]

/-- Complex bilinear contraction against the coordinates of a real
covariance matrix. -/
def jetCovariationContract (C : ι → ι → ℝ) (a b : ι → ℂ) : ℂ :=
  ∑ i, ∑ j, a i * b j * (C i j : ℂ)

private theorem jetCovariationContract_linear (C : ι → ι → ℝ)
    (a b c d : ι → ℂ) (A B D E : ℂ) :
    jetCovariationContract C (fun i => A * a i + B * b i) (fun i => D * c i + E * d i) =
      A * D * jetCovariationContract C a c + A * E * jetCovariationContract C a d +
        B * D * jetCovariationContract C b c + B * E * jetCovariationContract C b d := by
  unfold jetCovariationContract
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

variable [DecidableEq ι]

/-- Before taking real and imaginary parts, the quotient gradients contract
against the real jet covariance by the two-variable quotient rule. -/
theorem jetCovariationContract_quotient (C : ι → ι → ℝ)
    (A B A' B' : (ι → ℝ) →L[ℝ] ℂ) (x : ι → ℝ) :
    let a := fun i => A (Pi.single i 1)
    let b := fun i => B (Pi.single i 1)
    let a' := fun i => A' (Pi.single i 1)
    let b' := fun i => B' (Pi.single i 1)
    jetCovariationContract C (complexQuotientGradient A B x) (complexQuotientGradient A' B' x) =
      jetCovariationContract C a a' / (B x * B' x)
        - jetCovariationContract C a b' * A' x / (B x * (B' x)^2)
        - jetCovariationContract C b a' * A x / ((B x)^2 * B' x)
        + jetCovariationContract C b b' * A x * A' x / ((B x)^2 * (B' x)^2) := by
  dsimp only
  have h (D E : (ι → ℝ) →L[ℝ] ℂ) :
      complexQuotientGradient D E x =
        fun i => (E x)⁻¹ * D (Pi.single i 1) + (-D x / (E x)^2) * E (Pi.single i 1) := by
    funext i
    unfold complexQuotientGradient
    ring
  rw [h A B, h A' B', jetCovariationContract_linear]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_pow]
  ring

/-- The drift contraction with the quotient gradient and half Hessian. -/
theorem jetDriftContract_quotient (C : ι → ι → ℝ)
    (A B : (ι → ℝ) →L[ℝ] ℂ) (x D : ι → ℝ) :
    let a := fun i => A (Pi.single i 1)
    let b := fun i => B (Pi.single i 1)
    (∑ i, complexQuotientGradient A B x i * (D i : ℂ)) +
        (1 / 2 : ℂ) * ∑ i, ∑ j, complexQuotientHessian A B x i j * (C i j : ℂ) =
      A D / B x - A x * B D / (B x)^2 +
        A x * jetCovariationContract C b b / (B x)^3 -
        (jetCovariationContract C a b + jetCovariationContract C b a) / (2 * (B x)^2) := by
  dsimp only
  have hBasis : (∑ i : ι, D i • Pi.single i (1 : ℝ)) = D := by
    ext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [Pi.single_apply]
    · intro i _ hij
      simp [Pi.single_apply, hij.symm]
    · simp
  have hLinear (L : (ι → ℝ) →L[ℝ] ℂ) :
      (∑ i : ι, L (Pi.single i 1) * (D i : ℂ)) = L D := by
    calc
      _ = L (∑ i : ι, D i • Pi.single i (1 : ℝ)) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul, Complex.real_smul, mul_comm]
      _ = _ := congrArg L hBasis
  have hFirst : (∑ i, complexQuotientGradient A B x i * (D i : ℂ)) =
      A D / B x - A x * B D / (B x)^2 := by
    rw [← hLinear A, ← hLinear B]
    simp only [complexQuotientGradient, div_eq_mul_inv, Finset.mul_sum,
      Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hFirst, add_sub_assoc]
  apply congrArg (fun q : ℂ => A D / B x - A x * B D / (B x)^2 + q)
  unfold jetCovariationContract
  simp only [complexQuotientHessian, div_eq_mul_inv, mul_inv_rev, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end Contractions

end GLNSpde
