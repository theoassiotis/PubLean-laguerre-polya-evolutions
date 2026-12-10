import ISDE.Finite.MatrixCoefficients
import CauchyMoments.HermitianMeasureInvariance
import OV.HermitianOrbits
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Matrix.Normed

/-! Smooth ordered eigenvalues on the simple-spectrum locus for the
matrix-to-eigenvalue calculation of Lemma 3.3 of arXiv:2408.00717v2. -/

open Filter Finset Matrix Set
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise

namespace ISDE.Finite

private def hermitianToOrbital {N : ℕ} (H : Hermitian N) : OV.MatrixModel.Hermitian N :=
  ⟨H.val, CauchyMoments.HermitianMatrix.isHermitian H⟩

/-- The ordered eigenvalue coordinates of the Hermitian matrix in (74). -/
noncomputable def orderedHermitianEigenvalues {N : ℕ} (H : Hermitian N) : Fin N → ℝ :=
  (OV.MatrixModel.eigenvalues (hermitianToOrbital H)).x

theorem antitone_orderedHermitianEigenvalues {N : ℕ} (H : Hermitian N) :
    Antitone (orderedHermitianEigenvalues H) :=
  (OV.MatrixModel.eigenvalues (hermitianToOrbital H)).ordered

theorem continuous_orderedHermitianEigenvalues {N : ℕ} :
    Continuous (@orderedHermitianEigenvalues N) :=
  OV.Tuple.continuous_x.comp
    ((OV.MatrixModel.continuous_eigenvalues N).comp (continuous_subtype_val.subtype_mk _))

/-- The decreasing spectrum of a real diagonal matrix is its supplied row. -/
theorem orderedHermitianEigenvalues_diagonal {N : ℕ} (x : Fin N → ℝ) (hx : Antitone x) :
    orderedHermitianEigenvalues (CauchyMoments.hermitianDiagonal x) = x := by
  have h : hermitianToOrbital (CauchyMoments.hermitianDiagonal x) =
      OV.MatrixModel.diagonal ⟨x, hx⟩ := Subtype.ext rfl
  simp [orderedHermitianEigenvalues, h]

/-- Unitary conjugation preserves the ordered row, including multiplicity. -/
theorem orderedHermitianEigenvalues_conjugate {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (H : Hermitian N) :
    orderedHermitianEigenvalues (CauchyMoments.hermitianConjugate U H) =
      orderedHermitianEigenvalues H := by
  exact congrArg OV.Tuple.x (OV.MatrixModel.eigenvalues_conjugate U (hermitianToOrbital H))

/-- The diagonalizing choice used for computing spectral differential coefficients. -/
theorem exists_unitary_conjugate_orderedDiagonal {N : ℕ} (H : Hermitian N) :
    ∃ U : Matrix.unitaryGroup (Fin N) ℂ,
      CauchyMoments.hermitianConjugate U H =
        CauchyMoments.hermitianDiagonal (orderedHermitianEigenvalues H) := by
  let x := orderedHermitianEigenvalues H
  let D := CauchyMoments.hermitianDiagonal x
  have hD : orderedHermitianEigenvalues D = x :=
    orderedHermitianEigenvalues_diagonal x (antitone_orderedHermitianEigenvalues H)
  have hrows : OV.MatrixModel.eigenvalues (hermitianToOrbital H) =
      OV.MatrixModel.eigenvalues (hermitianToOrbital D) := by
    exact OV.Tuple.ext (hD.symm)
  obtain ⟨U, hU⟩ :=
    (OV.MatrixModel.eigenvalues_eq_iff_conjugate (hermitianToOrbital H) (hermitianToOrbital D)).mp hrows
  exact ⟨U, Subtype.ext (congrArg Subtype.val hU)⟩

/-- The characteristic determinant vanishes at every ordered eigenvalue. -/
theorem det_sub_orderedHermitianEigenvalue {N : ℕ} (H : Hermitian N) (i : Fin N) :
    (((orderedHermitianEigenvalues H i : ℝ) : ℂ) • (1 : ComplexMatrix N) - H.val).det = 0 := by
  have hs (z : ℂ) : z • (1 : ComplexMatrix N) = Matrix.scalar (Fin N) z := by
    ext a b
    by_cases h : a = b <;> simp [Matrix.scalar_apply, h]
  rw [hs, ← Matrix.eval_charpoly, show H.val.charpoly = (hermitianToOrbital H).val.charpoly by rfl,
    OV.MatrixModel.charpoly_eq (hermitianToOrbital H), Polynomial.eval_prod]
  exact Finset.prod_eq_zero (mem_univ i) (by simp [orderedHermitianEigenvalues])

private noncomputable def hermitianCharacteristic {N : ℕ} (p : Hermitian N × ℝ) : ℝ :=
  (((p.2 : ℂ) • (1 : ComplexMatrix N) - p.1.val).det).re

private theorem contDiff_hermitianCharacteristic {N : ℕ} {n : ℕ∞ω} :
    ContDiff ℝ n (@hermitianCharacteristic N) := by
  apply Complex.reCLM.contDiff.comp
  have hM : ContDiff ℝ n (fun p : Hermitian N × ℝ => (p.2 : ℂ) • (1 : ComplexMatrix N) - p.1.val) :=
    ((Complex.ofRealCLM.contDiff.comp contDiff_snd).smul contDiff_const).sub
      (((selfAdjoint.submodule ℝ (ComplexMatrix N)).subtypeL.contDiff).comp contDiff_fst)
  simp only [Matrix.det_apply]
  apply ContDiff.sum
  intro σ _
  apply ContDiff.const_smul
  apply contDiff_prod
  intro i _
  exact ((ContinuousLinearMap.proj i).contDiff.comp
    ((ContinuousLinearMap.proj (σ i)).contDiff.comp hM))

private theorem hermitianCharacteristic_eq_prod {N : ℕ} (H : Hermitian N) (z : ℝ) :
    hermitianCharacteristic (H,z) = ∏ i, (z - orderedHermitianEigenvalues H i) := by
  have hs : (z : ℂ) • (1 : ComplexMatrix N) = Matrix.scalar (Fin N) (z : ℂ) := by
    ext a b
    by_cases h : a = b <;> simp [Matrix.scalar_apply, h]
  change (((z : ℂ) • (1 : ComplexMatrix N) - H.val).det).re = _
  rw [hs, ← Matrix.eval_charpoly, show H.val.charpoly = (hermitianToOrbital H).val.charpoly by rfl,
    OV.MatrixModel.charpoly_eq (hermitianToOrbital H)]
  simp only [Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, ← Complex.ofReal_sub, ← Complex.ofReal_prod,
    Complex.ofReal_re, orderedHermitianEigenvalues]

private theorem hermitianCharacteristic_at_eigenvalue {N : ℕ} (H : Hermitian N) (i : Fin N) :
    hermitianCharacteristic (H, orderedHermitianEigenvalues H i) = 0 := by
  rw [hermitianCharacteristic_eq_prod]
  exact Finset.prod_eq_zero (mem_univ i) (sub_self _)

private theorem hasDerivAt_hermitianCharacteristic_at_eigenvalue {N : ℕ}
    (H : Hermitian N) (i : Fin N) :
    HasDerivAt (fun z => hermitianCharacteristic (H,z))
      (∏ j ∈ univ.erase i, (orderedHermitianEigenvalues H i - orderedHermitianEigenvalues H j))
      (orderedHermitianEigenvalues H i) := by
  let x := orderedHermitianEigenvalues H
  have hprod : DifferentiableAt ℝ (fun z : ℝ => ∏ j ∈ univ.erase i, (z - x j)) (x i) :=
    (HasDerivAt.fun_finsetProd (fun j (_ : j ∈ univ.erase i) =>
      (hasDerivAt_id (x i)).sub_const (x j))).differentiableAt
  have h := ((hasDerivAt_id (x i)).sub_const (x i)).mul hprod.hasDerivAt
  simp only [id_eq, sub_self, zero_mul, one_mul, add_zero] at h
  convert h using 1
  ext z
  rw [hermitianCharacteristic_eq_prod, ← Finset.mul_prod_erase _ _ (mem_univ i)]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem isInvertible_fderiv_hermitianCharacteristic_inr {N : ℕ} (H : Hermitian N)
    (i : Fin N) (hH : StrictAnti (orderedHermitianEigenvalues H)) :
    (fderiv ℝ hermitianCharacteristic (H, orderedHermitianEigenvalues H i) ∘L
      ContinuousLinearMap.inr ℝ (Hermitian N) ℝ).IsInvertible := by
  let x := orderedHermitianEigenvalues H
  let c := ∏ j ∈ univ.erase i, (x i - x j)
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr (hH.injective.ne (Finset.ne_of_mem_erase hj).symm)
  have hbase : HasFDerivAt (fun z : ℝ => (H,z))
      (ContinuousLinearMap.inr ℝ (Hermitian N) ℝ) (x i) := by
    have h := (ContinuousLinearMap.inr ℝ (Hermitian N) ℝ).hasFDerivAt (x := x i)
    simpa using h.const_add (H, (0 : ℝ))
  have hF := (contDiff_hermitianCharacteristic (n := 1)).differentiable
    (by simp) (H, x i)
  have he := ((hF.hasFDerivAt.comp (x i) hbase).unique
    (hasDerivAt_hermitianCharacteristic_at_eigenvalue H i).hasFDerivAt)
  change (fderiv ℝ hermitianCharacteristic (H, x i) ∘L
    ContinuousLinearMap.inr ℝ (Hermitian N) ℝ).IsInvertible
  rw [he]
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)
  have hE : ContinuousLinearMap.toSpanSingleton ℝ c = (e : ℝ →L[ℝ] ℝ) := by
    apply ContinuousLinearMap.ext_ring
    simp [e, ContinuousLinearEquiv.smulLeft]
  rw [hE]
  exact ContinuousLinearMap.isInvertible_equiv

/-- Every ordered coordinate is smooth near a matrix with simple spectrum. -/
theorem contDiffAt_orderedHermitianEigenvalue {N : ℕ} (H : Hermitian N)
    (hH : StrictAnti (orderedHermitianEigenvalues H)) (i : Fin N) :
    ContDiffAt ℝ ∞ (fun A : Hermitian N => orderedHermitianEigenvalues A i) H := by
  let eig : Hermitian N → ℝ := fun A => orderedHermitianEigenvalues A i
  have hEig : Continuous eig := (continuous_apply i).comp continuous_orderedHermitianEigenvalues
  let hF : ContDiffAt ℝ ∞ hermitianCharacteristic (H, eig H) :=
    contDiff_hermitianCharacteristic.contDiffAt
  let hI := isInvertible_fderiv_hermitianCharacteristic_inr H i hH
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hgraph : Tendsto (fun A => (A, eig A)) (𝓝 H) (𝓝 (H, eig H)) :=
    continuousAt_id.prodMk hEig.continuousAt
  have heq : eig =ᶠ[𝓝 H] hF.implicitFunction hn hI := by
    filter_upwards [hgraph.eventually (hF.eventually_apply_eq_iff_implicitFunction hn hI)] with A hA
    exact (hA.mp (by rw [hermitianCharacteristic_at_eigenvalue, hermitianCharacteristic_at_eigenvalue])).symm
  exact (hF.contDiffAt_implicitFunction hn hI).congr_of_eventuallyEq heq

end ISDE.Finite
