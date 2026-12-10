import GLNSpde.Finite.GLCoreMatrixOrbit

/-! The symmetric ambient extension of a GL orbit, with the weighted
derivative decay required for approximation in the generator graph norm. -/

noncomputable section

open Filter Matrix Set MeasureTheory
open scoped BigOperators ComplexOrder ContDiff Matrix.Norms.L2Operator NNReal Topology ZeroAtInfty

namespace GLNSpde
open Draft ISDE.Finite
open CauchyMoments (hermitianConjugate hermitianDiagonal)
open LaguerreGeneral.Internal (vectorPartial)

variable {n : ℕ}

private def glCorePermuteCLM (σ : Equiv.Perm (Fin n)) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (σ i))

private theorem isProperMap_glCorePermutedDiagonal (σ : Equiv.Perm (Fin n)) :
    IsProperMap (glCorePermutedDiagonal σ) := by
  let e : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) := {
    toFun z := z ∘ σ
    invFun z := z ∘ σ.symm
    left_inv z := by ext i; exact congrArg z (σ.apply_symm_apply i)
    right_inv z := by ext i; exact congrArg z (σ.symm_apply_apply i)
    continuous_toFun := continuous_pi fun i => continuous_apply (σ i)
    continuous_invFun := continuous_pi fun i => continuous_apply (σ.symm i) }
  have h : IsProperMap (Subtype.val ∘ glCorePermutedDiagonal σ) :=
    (isProperMap_hermitianDiagonal.comp e.isProperMap).comp
      (IsClosed.isProperMap_subtypeVal (isClosed_wPlusCarrier (n := n)))
  have hv : Continuous (glCorePermutedDiagonal σ) :=
    (continuous_hermitianDiagonal.comp (e.continuous.comp continuous_subtype_val)).subtype_mk _
  exact isProperMap_of_comp_of_inj hv continuous_subtype_val h Subtype.val_injective

private def glCoreOrbitTerm (μ : PathLaw (Draft.ComplexMatrix n)) (t : Time)
    (f : Hermitian n → ℝ) (σ : Equiv.Perm (Fin n)) : (Fin n → ℝ) → ℝ :=
  matrixAffineAmbientOrbit (glCoreMatrixParameterLaw μ t) f ∘
    ((hermitianDiagonalCLM n).comp (glCorePermuteCLM σ))

private theorem contDiff_glCoreOrbitTerm {θ : ℝ} {μ : PathLaw (Draft.ComplexMatrix n)}
    (h0 : startsAt μ 1) (hμ : solvesGLMatrix θ μ) (t : Time)
    (f : Hermitian n → ℝ) (hf : ContDiff ℝ 2 f) (hfK : HasCompactSupport f)
    (σ : Equiv.Perm (Fin n)) :
    ContDiff ℝ 2 (glCoreOrbitTerm μ t f σ) :=
  (contDiff_two_matrixAffineAmbientOrbit _
    (integrable_glCoreMatrixParameterLaw_norm_dyadicPow h0 hμ 0 t)
    (integrable_glCoreMatrixParameterLaw_norm_dyadicPow h0 hμ 1 t)
    f hf hfK).comp (((hermitianDiagonalCLM n).comp (glCorePermuteCLM σ)).contDiff)

private theorem tendsto_weighted_glCoreOrbitTerm {θ : ℝ} {μ : PathLaw (Draft.ComplexMatrix n)}
    (h0 : startsAt μ 1) (hμ : solvesGLMatrix θ μ) (t : Time)
    (f : Hermitian n → ℝ) (hf : ContDiff ℝ 2 f) (hfK : HasCompactSupport f)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    Tendsto (fun x : WPlus n => x.val i * vectorPartial (glCoreOrbitTerm μ t f σ) i x.val)
      (cocompact (WPlus n)) (𝓝 0) := by
  let D := (hermitianDiagonalCLM n).comp (glCorePermuteCLM σ)
  let u := matrixAffineAmbientOrbit (glCoreMatrixParameterLaw μ t) f
  let g₀ := matrixAffineDerivativeEnvelopeC0 f hf hfK
  obtain ⟨g, hg⟩ := glCoreMatrixKernel_preservesC0 hμ t g₀
  have h₂ := integrable_glCoreMatrixParameterLaw_norm_dyadicPow h0 hμ 0 t
  have h₄ := integrable_glCoreMatrixParameterLaw_norm_dyadicPow h0 hμ 1 t
  have hu : ContDiff ℝ 2 u := contDiff_two_matrixAffineAmbientOrbit _ h₂ h₄ f hf hfK
  have hbound (x : WPlus n) :
      ‖x.val i * vectorPartial (glCoreOrbitTerm μ t f σ) i x.val‖ ≤
        g (glCorePermutedDiagonal σ x) := by
    let H := glCorePermutedDiagonal σ x
    let v : Fin n → ℝ := x.val i • Pi.single i 1
    have hv (j : Fin n) : v (σ j) = if σ j = i then x.val i else 0 := by
      simp [v, Pi.single_apply, eq_comm, mul_ite]
    have hV : (D v : Draft.ComplexMatrix n).PosSemidef := by
      apply (posSemidef_hermitianDiagonal_iff (v ∘ σ)).mpr
      intro j
      change 0 ≤ v (σ j)
      rw [hv]
      split_ifs
      · exact x.property.2 i
      · exact le_rfl
    have hHV : ((H.val - D v : Hermitian n) : Draft.ComplexMatrix n).PosSemidef := by
      change ((D x.val - D v : Hermitian n) : Draft.ComplexMatrix n).PosSemidef
      rw [← D.map_sub]
      apply (posSemidef_hermitianDiagonal_iff ((x.val - v) ∘ σ)).mpr
      intro j
      change 0 ≤ x.val (σ j) - v (σ j)
      rw [hv]
      split_ifs with h
      · rw [h, sub_self]
      · simpa only [sub_zero] using x.property.2 (σ j)
    have hd := (((hu.differentiable (by norm_num) (D x.val)).hasFDerivAt).comp x.val D.hasFDerivAt).fderiv
    have he : x.val i * vectorPartial (glCoreOrbitTerm μ t f σ) i x.val =
        fderiv ℝ u H.val (D v) := by
      change x.val i * fderiv ℝ (u ∘ D) x.val (Pi.single i 1) = fderiv ℝ u (D x.val) (D v)
      rw [hd, ContinuousLinearMap.comp_apply]
      simp only [v, map_smul, smul_eq_mul]
    rw [he, hg]
    exact norm_fderiv_matrixAffineAmbientOrbit_apply_le _ h₂ f hf hfK H (D v) hV hHV
  exact squeeze_zero_norm hbound ((zero_at_infty g).comp
    (isProperMap_iff_tendsto_cocompact.mp (isProperMap_glCorePermutedDiagonal σ)).2)

private def glCoreSymmetricRowOrbit (μ : PathLaw (Draft.ComplexMatrix n)) (t : Time)
    (f : Hermitian n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ((Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹) * ∑ σ, glCoreOrbitTerm μ t f σ x

private theorem glCoreSymmetricRowOrbit_symmetric (μ : PathLaw (Draft.ComplexMatrix n))
    (t : Time) (f : Hermitian n → ℝ) (τ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    glCoreSymmetricRowOrbit μ t f (x ∘ τ) = glCoreSymmetricRowOrbit μ t f x := by
  unfold glCoreSymmetricRowOrbit
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ => glCoreOrbitTerm μ t f σ x)

/-- Each invariant matrix test has an exact symmetric C² ambient GL orbit.
Its first derivatives multiplied by the corresponding particle coordinate
vanish at infinity on the full closed chamber. -/
theorem exists_glCoreSymmetricOrbit (θ : ℝ) {k : ℕ}
    {μ : PathLaw (Draft.ComplexMatrix (k+1))} (h0 : startsAt μ 1) (hμ : solvesGLMatrix θ μ)
    (t : Time) (f : Hermitian (k+1) → ℝ) (hf : ContDiff ℝ 2 f) (hfK : HasCompactSupport f)
    (hfI : ∀ (U : Matrix.unitaryGroup (Fin (k+1)) ℂ) H, f (hermitianConjugate U H) = f H) :
    ∃ u : (Fin (k+1) → ℝ) → ℝ, ContDiff ℝ 2 u ∧
      (∀ (σ : Equiv.Perm (Fin (k+1))) x, u (x ∘ σ) = u x) ∧
      (∀ x : WPlus (k+1),
        (glFiniteISDESemigroup_isFeller θ k).operator t (invariantDiagonalTestC0 f hf.continuous hfK) x =
          u x.val) ∧
      ∀ i, Tendsto (fun x : WPlus (k+1) => x.val i * vectorPartial u i x.val)
        (cocompact _) (𝓝 0) := by
  let d : ℝ := (Fintype.card (Equiv.Perm (Fin (k+1))) : ℝ)
  have hd : d ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hD (σ) := contDiff_glCoreOrbitTerm h0 hμ t f hf hfK σ
  have hsum : ContDiff ℝ 2 fun x => ∑ σ, glCoreOrbitTerm μ t f σ x :=
    ContDiff.sum (fun σ _ => hD σ)
  refine ⟨glCoreSymmetricRowOrbit μ t f, contDiff_const.mul hsum,
    glCoreSymmetricRowOrbit_symmetric μ t f, ?_, ?_⟩
  · intro x
    let o := (glFiniteISDESemigroup_isFeller θ k).operator t
      (invariantDiagonalTestC0 f hf.continuous hfK) x
    have he (σ : Equiv.Perm (Fin (k+1))) : glCoreOrbitTerm μ t f σ x.val = o :=
      glCoreMatrixAmbientOrbit_eq_operator θ h0 hμ t f hf.continuous hfK hfI σ x
    change o = d⁻¹ * ∑ σ, glCoreOrbitTerm μ t f σ x.val
    simp_rw [he]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← show d = _ from rfl,
      ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
  · intro i
    have he (x : WPlus (k+1)) : x.val i * vectorPartial (glCoreSymmetricRowOrbit μ t f) i x.val =
        d⁻¹ * ∑ σ, x.val i * vectorPartial (glCoreOrbitTerm μ t f σ) i x.val := by
      unfold vectorPartial glCoreSymmetricRowOrbit
      change x.val i * (fderiv ℝ (d⁻¹ • fun z => ∑ σ, glCoreOrbitTerm μ t f σ z)
        x.val) (Pi.single i 1) = _
      have hderiv : fderiv ℝ (fun z => ∑ σ, glCoreOrbitTerm μ t f σ z) x.val =
          ∑ σ, fderiv ℝ (glCoreOrbitTerm μ t f σ) x.val :=
        fderiv_fun_sum (fun σ _ => (hD σ).differentiable (by norm_num) x.val)
      rw [fderiv_const_smul_field]
      change x.val i * ((d⁻¹ • fderiv ℝ (fun z => ∑ σ, glCoreOrbitTerm μ t f σ z)
        x.val) (Pi.single i 1)) = _
      rw [hderiv, ContinuousLinearMap.smul_apply, _root_.sum_apply,
        smul_eq_mul, ← Finset.mul_sum]
      ring
    simp_rw [he]
    simpa only [Finset.sum_const_zero, mul_zero] using
      (tendsto_finsetSum Finset.univ (fun σ _ =>
        tendsto_weighted_glCoreOrbitTerm h0 hμ t f hf hfK σ i)).const_mul d⁻¹

end GLNSpde
