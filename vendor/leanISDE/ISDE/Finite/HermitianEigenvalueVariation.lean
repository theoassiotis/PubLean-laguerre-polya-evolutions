import ISDE.Finite.HermitianSimpleSpectrum
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Directional derivatives of a simple ordered eigenvalue at a diagonal
Hermitian matrix, for the spectral Itô calculation in Lemma 3.3. -/

open Filter Finset Matrix
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise

namespace ISDE.Finite

/-- The eigenvalue of a Hermitian matrix along the indicated affine line. -/
noncomputable def eigenvalueAlong {N : ℕ} (H A : Hermitian N) (i : Fin N) (s : ℝ) : ℝ :=
  orderedHermitianEigenvalues (H + s • A) i

set_option backward.isDefEq.respectTransparency false in
theorem contDiffAt_eigenvalueAlong {N : ℕ} (H A : Hermitian N)
    (hH : StrictAnti (orderedHermitianEigenvalues H)) (i : Fin N) :
    ContDiffAt ℝ ∞ (eigenvalueAlong H A i) 0 := by
  have h : ContDiffAt ℝ ∞ (fun s : ℝ => H + s • A) 0 :=
    contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have h₀ : H + (0 : ℝ) • A = H := by simp
  have hs : ContDiffAt ℝ ∞ (fun K : Hermitian N => orderedHermitianEigenvalues K i)
      (H + (0 : ℝ) • A) := h₀.symm ▸ contDiffAt_orderedHermitianEigenvalue H hH i
  change ContDiffAt ℝ ∞
    ((fun K : Hermitian N => orderedHermitianEigenvalues K i) ∘ fun s : ℝ => H + s • A) 0
  exact hs.comp (0 : ℝ) h

set_option maxHeartbeats 1000000 in
/-- A smooth local normalized eigenvector for a perturbation of a simple
real diagonal matrix. Its i-th coordinate is one. -/
theorem exists_normalized_eigenvector_diagonal_perturbation {N : ℕ} (x : Fin N → ℝ)
    (hx : StrictAnti x) (A : Hermitian N) (i : Fin N) :
    let e := eigenvalueAlong (CauchyMoments.hermitianDiagonal x) A i
    ∃ v : ℝ → Fin N → ℂ,
      (∀ j, ContDiffAt ℝ ∞ (fun s => v s j) 0) ∧
      (∀ j, v 0 j = if j = i then 1 else 0) ∧
      (∀ᶠ s in 𝓝 (0:ℝ), v s i = 1) ∧
      (∀ s j, ((e s : ℂ) - (x j : ℂ)) * v s j =
        (s : ℂ) * ∑ k, A.val j k * v s k) := by
  let H := CauchyMoments.hermitianDiagonal x
  let e := eigenvalueAlong H A i
  change ∃ v : ℝ → Fin N → ℂ,
    (∀ j, ContDiffAt ℝ ∞ (fun s => v s j) 0) ∧
    (∀ j, v 0 j = if j = i then 1 else 0) ∧
    (∀ᶠ s in 𝓝 (0:ℝ), v s i = 1) ∧
    (∀ s j, ((e s : ℂ) - (x j : ℂ)) * v s j =
      (s : ℂ) * ∑ k, A.val j k * v s k)
  have hH : orderedHermitianEigenvalues H = x := orderedHermitianEigenvalues_diagonal x hx.antitone
  have he : ContDiffAt ℝ ∞ e 0 := contDiffAt_eigenvalueAlong H A (hH.symm ▸ hx) i
  have he0 : e 0 = x i := by simp [e, eigenvalueAlong, hH]
  let M (s : ℝ) : ComplexMatrix N := (e s : ℂ) • (1 : ComplexMatrix N) - (H + s • A).val
  have hM (s : ℝ) : M s = Matrix.diagonal (fun j => (e s : ℂ) - (x j : ℂ)) -
      (s : ℂ) • A.val := by
    ext j k
    change ((e s : ℂ) • (1 : ComplexMatrix N) -
      (Matrix.diagonal (fun j => (x j : ℂ)) + s • A.val)) j k = _
    by_cases h : j = k <;>
      simp [h, Complex.real_smul]; ring
  have hMs (j k : Fin N) : ContDiffAt ℝ ∞ (fun s => M s j k) 0 := by
    simp_rw [hM, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases h : j = k
    · simp only [Matrix.diagonal_apply, h, ↓reduceIte]
      exact ((Complex.ofRealCLM.contDiff.comp_contDiffAt (0:ℝ) he).sub contDiffAt_const).sub
        (Complex.ofRealCLM.contDiff.contDiffAt.mul contDiffAt_const)
    · simp only [Matrix.diagonal_apply, h, ↓reduceIte]
      exact contDiffAt_const.sub (Complex.ofRealCLM.contDiff.contDiffAt.mul contDiffAt_const)
  let a (s : ℝ) (j : Fin N) : ℂ := (M s).adjugate j i
  have ha (j : Fin N) : ContDiffAt ℝ ∞ (fun s => a s j) 0 := by
    simp only [a, Matrix.adjugate_apply, Matrix.det_apply]
    apply ContDiffAt.sum
    intro σ _
    apply ContDiffAt.const_smul
    apply contDiffAt_prod
    intro k _
    by_cases h : σ k = i
    · simp [Matrix.updateRow_apply, h]
      exact contDiffAt_const
    · simp only [Matrix.updateRow_apply, h, ↓reduceIte]
      exact hMs _ _
  have hM0 : M 0 = Matrix.diagonal (fun j => (x i : ℂ) - (x j : ℂ)) := by simp [hM, he0]
  have ha0 : a 0 i = ∏ j ∈ univ.erase i, ((x i : ℂ) - (x j : ℂ)) := by
    simp [a, hM0, Matrix.adjugate_diagonal]
  have hne : a 0 i ≠ 0 := by
    rw [ha0]
    exact Finset.prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr (Complex.ofReal_injective.ne (hx.injective.ne (ne_of_mem_erase hj).symm))
  let v (s : ℝ) (j : Fin N) := a s j / a s i
  have hainv : ContDiffAt ℝ ∞ (fun s => (a s i)⁻¹) 0 :=
    ((contDiffAt_inv ℂ hne).restrict_scalars ℝ).comp (0:ℝ) (ha i)
  refine ⟨v, fun j => by simpa only [v, div_eq_mul_inv] using (ha j).mul hainv, ?_, ?_, ?_⟩
  · intro j
    by_cases h : j = i
    · subst j
      simp [v, hne]
    · simp [v, a, hM0, Matrix.adjugate_diagonal, h]
  · filter_upwards [(ha i).continuousAt.eventually_ne hne] with s hs
    exact div_self hs
  · intro s j
    have hdet : (M s).det = 0 := det_sub_orderedHermitianEigenvalue (H + s • A) i
    have hmul : (M s * (M s).adjugate) j i = 0 := by
      simp [Matrix.mul_adjugate, hdet]
    have hsum : ∑ k, M s j k * v s k = 0 := by
      simp_rw [v, ← mul_div_assoc, ← Finset.sum_div, a, ← Matrix.mul_apply, hmul, zero_div]
    simp only [hM, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, Matrix.smul_apply,
      smul_eq_mul, mul_assoc, ← Finset.mul_sum] at hsum
    apply sub_eq_zero.mp
    simpa [Matrix.diagonal_apply] using hsum

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The diagonal entry is the first derivative, and the off-diagonal
eigenvector motion gives the second derivative of the same eigenvalue. -/
theorem deriv_eigenvalueAlong_diagonal {N : ℕ} (x : Fin N → ℝ) (hx : StrictAnti x)
    (A : Hermitian N) (i : Fin N) :
    let e := eigenvalueAlong (CauchyMoments.hermitianDiagonal x) A i
    HasDerivAt e (A.val i i).re 0 ∧
      HasDerivAt (deriv e) (2 * ∑ j ∈ univ.erase i, ‖A.val i j‖ ^ 2 / (x i - x j)) 0 := by
  let H := CauchyMoments.hermitianDiagonal x
  let e := eigenvalueAlong H A i
  change HasDerivAt e (A.val i i).re 0 ∧
    HasDerivAt (deriv e) (2 * ∑ j ∈ univ.erase i, ‖A.val i j‖ ^ 2 / (x i - x j)) 0
  have hH : orderedHermitianEigenvalues H = x := orderedHermitianEigenvalues_diagonal x hx.antitone
  have he : ContDiffAt ℝ ∞ e 0 := contDiffAt_eigenvalueAlong H A (hH.symm ▸ hx) i
  have he0 : e 0 = x i := by simp [e, eigenvalueAlong, hH]
  obtain ⟨v, hv, hv0, hvi, hvEq⟩ := exists_normalized_eigenvector_diagonal_perturbation x hx A i
  change ∀ s j, ((e s : ℂ) - (x j : ℂ)) * v s j =
    (s : ℂ) * ∑ k, A.val j k * v s k at hvEq
  let U (j : Fin N) (s : ℝ) := ∑ k, A.val j k * v s k
  have hU (j : Fin N) : ContDiffAt ℝ ∞ (U j) 0 := by
    apply ContDiffAt.sum
    intro k _
    exact contDiffAt_const.mul (hv k)
  have hU0 (j : Fin N) : U j 0 = A.val j i := by simp [U, hv0]
  let q (j : Fin N) := if j = i then (0:ℂ) else A.val j i / ((x i : ℂ) - (x j : ℂ))
  have hV (j : Fin N) : HasDerivAt (fun s => v s j) (q j) 0 := by
    by_cases hj : j = i
    · subst j
      simp only [q, ↓reduceIte]
      exact (hasDerivAt_const (0:ℝ) (1:ℂ)).congr_of_eventuallyEq hvi
    let d (s : ℝ) : ℂ := (e s : ℂ) - (x j : ℂ)
    let g (s : ℝ) := U j s / d s
    have hd0 : d 0 = (x i : ℂ) - (x j : ℂ) := by simp [d, he0]
    have hdn : d 0 ≠ 0 := by
      rw [hd0]
      exact sub_ne_zero.mpr (Complex.ofReal_injective.ne (hx.injective.ne (Ne.symm hj)))
    have hd : ContDiffAt ℝ ∞ d 0 :=
      (Complex.ofRealCLM.contDiff.comp_contDiffAt (0:ℝ) he).sub contDiffAt_const
    have hinv : ContDiffAt ℝ ∞ (fun s => (d s)⁻¹) 0 :=
      ((contDiffAt_inv ℂ hdn).restrict_scalars ℝ).comp (0:ℝ) hd
    have hg : ContDiffAt ℝ ∞ g 0 := by simpa only [g, div_eq_mul_inv] using (hU j).mul hinv
    have heq : (fun s => v s j) =ᶠ[𝓝 (0:ℝ)] fun s => (s : ℂ) * g s := by
      filter_upwards [hd.continuousAt.eventually_ne hdn] with s hs
      rw [show g s = U j s / d s by rfl, ← mul_div_assoc, eq_div_iff hs, mul_comm (v s j)]
      exact hvEq s j
    have hcast : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 0 := by
      exact Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))
    have h := (hcast.mul (hg.differentiableAt (by simp)).hasDerivAt).congr_of_eventuallyEq heq
    simpa [q, hj, g, hd0, hU0] using h
  let W (s : ℝ) : ℝ := (U i s).re
  have hW : ContDiffAt ℝ ∞ W 0 := Complex.reCLM.contDiff.comp_contDiffAt (0:ℝ) (hU i)
  have hW0 : W 0 = (A.val i i).re := by simp [W, hU0]
  have hWcoef : HasDerivAt W (∑ j ∈ univ.erase i, ‖A.val i j‖ ^ 2 / (x i - x j)) 0 := by
    have hU' : HasDerivAt (U i) (∑ j, A.val i j * q j) 0 :=
      HasDerivAt.fun_sum fun j _ => (hV j).const_mul (A.val i j)
    have hW' := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) hU'
    change HasDerivAt W (∑ j, A.val i j * q j).re 0 at hW'
    have hsum : (∑ j, A.val i j * q j).re =
        ∑ j ∈ univ.erase i, ‖A.val i j‖ ^ 2 / (x i - x j) := by
      rw [Complex.re_sum, ← Finset.sum_erase_add _ _ (mem_univ i)]
      simp only [q, ↓reduceIte, mul_zero, Complex.zero_re, add_zero]
      apply Finset.sum_congr rfl
      intro j hj
      have hji := ne_of_mem_erase hj
      have hc : A.val j i = star (A.val i j) :=
        (CauchyMoments.HermitianMatrix.isHermitian A).apply j i |>.symm
      rw [ite_eq_right hji, ← mul_div_assoc, hc]
      change (A.val i j * (starRingEnd ℂ) (A.val i j) / ((x i : ℂ) - (x j : ℂ))).re = _
      rw [Complex.mul_conj', ← Complex.ofReal_sub, ← Complex.ofReal_pow, ← Complex.ofReal_div,
        Complex.ofReal_re]
    rwa [hsum] at hW'
  have hRel : e =ᶠ[𝓝 (0:ℝ)] fun s => x i + s * W s := by
    filter_upwards [hvi] with s hs
    have h := hvEq s i
    rw [hs, mul_one] at h
    have hr := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hr
    change e s - x i = s * W s at hr
    linarith
  constructor
  · have h := (((hasDerivAt_id (0:ℝ)).mul hWcoef).const_add (x i)).congr_of_eventuallyEq hRel
    simpa [hW0] using h
  let f (s : ℝ) := x i + s * W s
  have hDer : deriv e =ᶠ[𝓝 (0:ℝ)] fun s => W s + s * deriv W s := by
    have hdiff : ∀ᶠ s in 𝓝 (0:ℝ), DifferentiableAt ℝ W s :=
      ((hW.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono
        fun _ hs => hs.differentiableAt (by simp)
    have hd : deriv e =ᶠ[𝓝 (0:ℝ)] deriv f := hRel.eventuallyEq_nhds.mono fun _ hs => hs.deriv_eq
    filter_upwards [hd, hdiff] with s hdf hds
    rw [hdf]
    have hd₁ := (((hasDerivAt_id s).mul hds.hasDerivAt).const_add (x i)).deriv
    simpa [f] using hd₁
  have hWD : DifferentiableAt ℝ (deriv W) 0 :=
    (hW.derivWithin (m := 1) (by simp)).differentiableAt (by simp)
  have h₂ := (hWcoef.add ((hasDerivAt_id (0:ℝ)).mul hWD.hasDerivAt)).congr_of_eventuallyEq hDer
  have hw1 := hWcoef.deriv
  convert h₂ using 1
  rw [hw1]
  simp
  ring

end ISDE.Finite
