import ISDE.Finite.HermitianEigenvalueVariation
import ISDE.Finite.MatrixEigenvalueCoefficients
import ISDE.Finite.MatrixUnitaryCovariance

/-! The drift and quadratic covariance of the ordered spectral coordinates
at every simple Hermitian matrix, in the normalization of (74) and (4). -/

open Filter Finset Matrix
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise

namespace ISDE.Finite

set_option backward.isDefEq.respectTransparency false

open CauchyMoments (hermitianConjugate hermitianDiagonal hermitianConjugationContinuousEquiv)

private theorem hasDerivAt_hermitianLine {N : ℕ} (H A : Hermitian N) (s : ℝ) :
    HasDerivAt (fun u : ℝ => H + u • A) A s :=
  by simpa only [id_eq, one_smul] using ((hasDerivAt_id s).smul_const A).const_add H

private theorem deriv_eigenvalueAlong_eq_fderiv {N : ℕ} (H A : Hermitian N) (i : Fin N) (s : ℝ)
    (hs : DifferentiableAt ℝ (fun K : Hermitian N => orderedHermitianEigenvalues K i) (H + s • A)) :
    deriv (eigenvalueAlong H A i) s =
      fderiv ℝ (fun K : Hermitian N => orderedHermitianEigenvalues K i) (H + s • A) A :=
  by
    change deriv ((fun K : Hermitian N => orderedHermitianEigenvalues K i) ∘
      fun u : ℝ => H + u • A) s = _
    exact (hs.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_hermitianLine H A s)).deriv

theorem deriv_deriv_eigenvalueAlong_eq_fderiv {N : ℕ} (H A : Hermitian N)
    (hH : StrictAnti (orderedHermitianEigenvalues H)) (i : Fin N) :
    deriv (deriv (eigenvalueAlong H A i)) 0 =
      fderiv ℝ (fderiv ℝ (fun K : Hermitian N => orderedHermitianEigenvalues K i)) H A A := by
  let f : Hermitian N → ℝ := fun K => orderedHermitianEigenvalues K i
  have hf := contDiffAt_orderedHermitianEigenvalue H hH i
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) H :=
    (hf.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hbase : H + (0 : ℝ) • A = H := by simp
  have hFa := (hf'.hasFDerivAt.clm_apply (hasFDerivAt_const A H))
  have hline := hFa.comp_hasDerivAt_of_eq (0 : ℝ) (hasDerivAt_hermitianLine H A 0) hbase.symm
  have h₁ : HasDerivAt (fun s : ℝ => fderiv ℝ f (H + s • A) A)
      (fderiv ℝ (fderiv ℝ f) H A A) 0 := by
    simpa only [Function.comp_def, _root_.add_apply, ContinuousLinearMap.comp_zero,
      _root_.zero_apply, ContinuousLinearMap.flip_apply, zero_add] using hline
  have ht : Tendsto (fun s : ℝ => H + s • A) (𝓝 0) (𝓝 H) := by
    have hcont : Continuous (fun s : ℝ => H + s • A) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa only [hbase] using hcont.continuousAt.tendsto (x := 0)
  have hlocal : ∀ᶠ K in 𝓝 H, DifferentiableAt ℝ f K :=
    ((hf.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono
      fun _ hK => hK.differentiableAt (by simp)
  apply HasDerivAt.deriv
  refine h₁.congr_of_eventuallyEq ?_
  filter_upwards [ht.eventually hlocal] with s hs
  exact deriv_eigenvalueAlong_eq_fderiv H A i s hs

theorem deriv_eigenvalueAlong_zero {N : ℕ} (H A : Hermitian N)
    (hH : StrictAnti (orderedHermitianEigenvalues H)) (i : Fin N) :
    deriv (eigenvalueAlong H A i) 0 =
      fderiv ℝ (fun K : Hermitian N => orderedHermitianEigenvalues K i) H A := by
  have hbase : H + (0 : ℝ) • A = H := by simp
  have hf₀ : DifferentiableAt ℝ (fun K : Hermitian N => orderedHermitianEigenvalues K i) H :=
    (contDiffAt_orderedHermitianEigenvalue H hH i).differentiableAt (by simp)
  have h := deriv_eigenvalueAlong_eq_fderiv H A i 0 (hbase.symm ▸ hf₀)
  rw [hbase] at h
  exact h

private theorem eigenvalueAlong_conjugate {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (H A : Hermitian N) (i : Fin N) :
    eigenvalueAlong (hermitianConjugate U H) (hermitianConjugate U A) i =
      eigenvalueAlong H A i := by
  funext s
  have he : hermitianConjugate U H + s • hermitianConjugate U A =
      hermitianConjugate U (H + s • A) := by
    change (hermitianConjugationContinuousEquiv U) H +
      s • (hermitianConjugationContinuousEquiv U) A =
        (hermitianConjugationContinuousEquiv U) (H + s • A)
    rw [map_add, map_smul]
  simp only [eigenvalueAlong, he, orderedHermitianEigenvalues_conjugate]

/-- First and second Fréchet derivatives, applied along a Hermitian direction.
The conjugating basis may be any unitary that produces the ordered diagonal. -/
theorem eigenvalue_fderiv_diagonalization {N : ℕ} (H A : Hermitian N)
    (hH : StrictAnti (orderedHermitianEigenvalues H)) (i : Fin N)
    (U : Matrix.unitaryGroup (Fin N) ℂ)
    (hU : hermitianConjugate U H = hermitianDiagonal (orderedHermitianEigenvalues H)) :
    let f := fun K : Hermitian N => orderedHermitianEigenvalues K i
    let x := orderedHermitianEigenvalues H
    let B := hermitianConjugate U A
    fderiv ℝ f H A = (B.val i i).re ∧
      fderiv ℝ (fderiv ℝ f) H A A =
        2 * ∑ j ∈ univ.erase i, ‖B.val i j‖ ^ 2 / (x i - x j) := by
  let f : Hermitian N → ℝ := fun K => orderedHermitianEigenvalues K i
  let x := orderedHermitianEigenvalues H
  let B := hermitianConjugate U A
  change fderiv ℝ f H A = (B.val i i).re ∧ fderiv ℝ (fderiv ℝ f) H A A =
    2 * ∑ j ∈ univ.erase i, ‖B.val i j‖ ^ 2 / (x i - x j)
  rw [← deriv_eigenvalueAlong_zero H A hH i, ← deriv_deriv_eigenvalueAlong_eq_fderiv H A hH i,
    ← eigenvalueAlong_conjugate U H A i, hU]
  exact ⟨(deriv_eigenvalueAlong_diagonal _ hH _ i).1.deriv,
    (deriv_eigenvalueAlong_diagonal _ hH _ i).2.deriv⟩

theorem sum_bilinear_of_orthogonal {E U : Type*} [Fintype U] [DecidableEq U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (Q : E →L[ℝ] E →L[ℝ] ℝ)
    (r : U → U → ℝ) (A : U → E)
    (hr : ∀ a b, (∑ u, r a u * r b u) = if a = b then 1 else 0) :
    (∑ u, Q (∑ a, r a u • A a) (∑ b, r b u • A b)) =
      ∑ a, Q (A a) (A a) := by
  classical
  calc
    _ = ∑ u, ∑ a, ∑ b, (r b u * r a u) * Q (A b) (A a) := by
      apply Finset.sum_congr rfl
      intro u _
      simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
        smul_eq_mul]
      apply Finset.sum_congr rfl
      intro a _
      simp only [Finset.mul_sum, mul_assoc, mul_left_comm]
    _ = ∑ a, ∑ b, ∑ u, (r b u * r a u) * Q (A b) (A a) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      simp only [← Finset.sum_mul, hr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        mem_univ, ite_true]

private theorem spectralNoise_sum_conjugate {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (H : Hermitian N) (Q : Hermitian N →L[ℝ] Hermitian N →L[ℝ] ℝ) :
    (∑ u, Q (hermitianConjugate U (matrixNoiseLinear (matrixDirection u) H))
      (hermitianConjugate U (matrixNoiseLinear (matrixDirection u) H))) =
      ∑ u, Q (matrixNoiseLinear (matrixDirection u) (hermitianConjugate U H))
        (matrixNoiseLinear (matrixDirection u) (hermitianConjugate U H)) := by
  simp_rw [← sum_smul_unitaryDriverCoefficient U H]
  exact sum_bilinear_of_orthogonal Q _ _ (sum_unitaryDriverCoefficient_mul U)

theorem spectral_fderiv_conjugate {N : ℕ} (H A : Hermitian N)
    (hH : StrictAnti (orderedHermitianEigenvalues H)) (i : Fin N)
    (U : Matrix.unitaryGroup (Fin N) ℂ) :
    let f := fun K : Hermitian N => orderedHermitianEigenvalues K i
    let L := hermitianConjugate U H
    let B := hermitianConjugate U A
    (fderiv ℝ f H A = fderiv ℝ f L B) ∧
      (fderiv ℝ (fderiv ℝ f) H A A = fderiv ℝ (fderiv ℝ f) L B B) := by
  let f := fun K : Hermitian N => orderedHermitianEigenvalues K i
  let L := hermitianConjugate U H
  let B := hermitianConjugate U A
  have hL : StrictAnti (orderedHermitianEigenvalues L) := by
    simpa only [L, orderedHermitianEigenvalues_conjugate] using hH
  change (fderiv ℝ f H A = fderiv ℝ f L B) ∧
    (fderiv ℝ (fderiv ℝ f) H A A = fderiv ℝ (fderiv ℝ f) L B B)
  rw [← deriv_eigenvalueAlong_zero H A hH i, ← deriv_eigenvalueAlong_zero L B hL i,
    ← deriv_deriv_eigenvalueAlong_eq_fderiv H A hH i,
    ← deriv_deriv_eigenvalueAlong_eq_fderiv L B hL i, eigenvalueAlong_conjugate U H A i]
  exact ⟨rfl, rfl⟩

noncomputable def spectralNoise {N : ℕ} (H : Hermitian N) (i : Fin N) (u : MatrixDriver N) : ℝ :=
  fderiv ℝ (fun K : Hermitian N => orderedHermitianEigenvalues K i) H
    (matrixNoiseLinear (matrixDirection u) H)

/-- The eigenvalue noise has diagonal quadratic covariance, with
individual diffusion coefficient equal to the eigenvalue itself. -/
theorem sum_spectralNoise_mul {N : ℕ} (H : Hermitian N)
    (hH : StrictAnti (orderedHermitianEigenvalues H)) (i j : Fin N) :
    (∑ u : MatrixDriver N, spectralNoise H i u * spectralNoise H j u) =
      if i = j then (orderedHermitianEigenvalues H i) ^ 2 else 0 := by
  let f (k : Fin N) := fun K : Hermitian N => orderedHermitianEigenvalues K k
  let x := orderedHermitianEigenvalues H
  obtain ⟨U, hU⟩ := exists_unitary_conjugate_orderedDiagonal H
  let L := hermitianConjugate U H
  let B := fun u : MatrixDriver N => matrixNoiseLinear (matrixDirection u) H
  let Q := (fderiv ℝ (f i) L).smulRight (fderiv ℝ (f j) L)
  have hconj (u : MatrixDriver N) :
      spectralNoise H i u * spectralNoise H j u =
        Q (hermitianConjugate U (B u)) (hermitianConjugate U (B u)) := by
    change fderiv ℝ (f i) H (B u) * fderiv ℝ (f j) H (B u) = _
    rw [(spectral_fderiv_conjugate H (B u) hH i U).1,
      (spectral_fderiv_conjugate H (B u) hH j U).1]
    rfl
  have hD := orderedHermitianEigenvalues_diagonal x hH.antitone
  have hStrict : StrictAnti (orderedHermitianEigenvalues (hermitianDiagonal x)) := by rwa [hD]
  have hdiag (k : Fin N) (A : Hermitian N) :
      fderiv ℝ (f k) (hermitianDiagonal x) A = (A.val k k).re := by
    rw [← deriv_eigenvalueAlong_zero _ A hStrict k]
    exact (deriv_eigenvalueAlong_diagonal x hH A k).1.deriv
  simp_rw [hconj]
  rw [spectralNoise_sum_conjugate U H Q]
  dsimp only [Q, L]
  rw [hU]
  simp only [ContinuousLinearMap.smulRight_apply, _root_.smul_apply, smul_eq_mul]
  change (∑ u : MatrixDriver N, fderiv ℝ (f i) (hermitianDiagonal x)
    (matrixNoiseLinear (matrixDirection u) (hermitianDiagonal x)) *
      fderiv ℝ (f j) (hermitianDiagonal x)
        (matrixNoiseLinear (matrixDirection u) (hermitianDiagonal x))) = _
  simp_rw [hdiag]
  by_cases h : i = j
  · subst j
    simpa only [ite_true, pow_two] using sum_matrixNoiseDiagonal_re_sq x i
  · rw [ite_eq_right h]
    exact sum_matrixNoiseDiagonal_re_mul x i j h

/-- The exact matrix Itô drift of the i-th ordered eigenvalue is the
unscaled singular drift in (4), on the whole simple-spectrum locus. -/
theorem spectralMatrixDrift_eq_unscaledInteractingDrift {N : ℕ}
    (η : ℝ) (H : Hermitian N) (hH : StrictAnti (orderedHermitianEigenvalues H)) (i : Fin N) :
    let f := fun K : Hermitian N => orderedHermitianEigenvalues K i
    fderiv ℝ f H (matrixDrift η H) +
      (1 / 2 : ℝ) * (∑ u : MatrixDriver N, fderiv ℝ (fderiv ℝ f) H
        (matrixNoiseLinear (matrixDirection u) H) (matrixNoiseLinear (matrixDirection u) H)) =
      unscaledInteractingDrift η (orderedHermitianEigenvalues H) i := by
  let f := fun K : Hermitian N => orderedHermitianEigenvalues K i
  let x := orderedHermitianEigenvalues H
  obtain ⟨U, hU⟩ := exists_unitary_conjugate_orderedDiagonal H
  let L := hermitianConjugate U H
  let B := fun u : MatrixDriver N => matrixNoiseLinear (matrixDirection u) H
  let Q := fderiv ℝ (fderiv ℝ f) L
  have hquad :
      (∑ u, fderiv ℝ (fderiv ℝ f) H (B u) (B u)) =
        ∑ u, Q (matrixNoiseLinear (matrixDirection u) L) (matrixNoiseLinear (matrixDirection u) L) := by
    calc
      _ = ∑ u, Q (hermitianConjugate U (B u)) (hermitianConjugate U (B u)) :=
        Finset.sum_congr rfl fun u _ => (spectral_fderiv_conjugate H (B u) hH i U).2
      _ = _ := spectralNoise_sum_conjugate U H Q
  have hD := orderedHermitianEigenvalues_diagonal x hH.antitone
  have hStrict : StrictAnti (orderedHermitianEigenvalues (hermitianDiagonal x)) := by rwa [hD]
  have hdiag (A : Hermitian N) : fderiv ℝ f (hermitianDiagonal x) A = (A.val i i).re := by
    rw [← deriv_eigenvalueAlong_zero _ A hStrict i]
    exact (deriv_eigenvalueAlong_diagonal x hH A i).1.deriv
  have hdiag₂ (A : Hermitian N) :
      fderiv ℝ (fderiv ℝ f) (hermitianDiagonal x) A A =
        2 * ∑ j ∈ univ.erase i, ‖A.val i j‖ ^ 2 / (x i - x j) := by
    rw [← deriv_deriv_eigenvalueAlong_eq_fderiv _ A hStrict i]
    exact (deriv_eigenvalueAlong_diagonal x hH A i).2.deriv
  change fderiv ℝ f H (matrixDrift η H) +
    (1 / 2 : ℝ) * (∑ u, fderiv ℝ (fderiv ℝ f) H (B u) (B u)) = _
  rw [(spectral_fderiv_conjugate H (matrixDrift η H) hH i U).1, hermitianConjugate_matrixDrift,
    hquad]
  dsimp only [Q, L]
  rw [hU]
  let A (u : MatrixDriver N) := matrixNoiseLinear (matrixDirection u) (hermitianDiagonal x)
  change fderiv ℝ f (hermitianDiagonal x) (matrixDrift η (hermitianDiagonal x)) +
    (1 / 2 : ℝ) * (∑ u, fderiv ℝ (fderiv ℝ f) (hermitianDiagonal x) (A u) (A u)) =
    unscaledInteractingDrift η x i
  rw [hdiag]
  have hc : (∑ u, fderiv ℝ (fderiv ℝ f) (hermitianDiagonal x) (A u) (A u)) =
      2 * ∑ j ∈ univ.erase i, (∑ u, ‖(A u).val i j‖ ^ 2) / (x i - x j) := by
    calc
      _ = ∑ u, 2 * ∑ j ∈ univ.erase i, ‖(A u).val i j‖ ^ 2 / (x i - x j) :=
        Finset.sum_congr rfl fun u _ => hdiag₂ (A u)
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [← Finset.sum_div]
  rw [hc, ← mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul]
  exact matrixEigenvalueDrift_eq_unscaledInteractingDrift η x hH.injective i

end ISDE.Finite
