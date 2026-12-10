import ISDE.Finite.MatrixPolynomialOccupation
import ISDE.Finite.MatrixAffinePositive
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! Nonzero polynomial tests of the Hermitian diffusion (74) have zero
occupation on the positive-definite region. -/

open Filter Finset Matrix MeasureTheory Set
open CauchyMoments
open scoped BigOperators ComplexOrder ContDiff NNReal Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal MvPolynomial

private theorem contDiff_eval_realMvPolynomial {I : Type*} [Fintype I]
    (q : MvPolynomial I ℝ) : ContDiff ℝ ∞ (fun z : I → ℝ => MvPolynomial.eval z q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : I → ℝ => a))
  | add q r hq hr => simpa only [map_add] using hq.add hr
  | mul_X q i hq => simpa only [map_mul, eval_X] using hq.mul (contDiff_apply ℝ (fun _ : I => ℝ) i)

private theorem hasDerivAt_eval_along_coordinate {I : Type*} [Fintype I] [DecidableEq I]
    (q : MvPolynomial I ℝ) (z : I → ℝ) (i : I) :
    HasDerivAt (fun t : ℝ => MvPolynomial.eval (z + t • Pi.single i 1) q)
      (MvPolynomial.eval z (pderiv i q)) 0 := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [hasDerivAt_const]
  | add q r hq hr =>
    simp only [map_add]
    exact hq.add hr
  | mul_X q j hq =>
    let e : ℝ := (Pi.single i (1 : ℝ) : I → ℝ) j
    have he : HasDerivAt (fun t : ℝ => ((z + t • (Pi.single i 1 : I → ℝ)) : I → ℝ) j) e 0 := by
      change HasDerivAt (fun t : ℝ => z j + t * e) e 0
      simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const e).const_add (z j))
    have hd : MvPolynomial.eval z ((Pi.single i 1 : I → MvPolynomial I ℝ) j) = e := by
      by_cases hj : j = i <;> simp [e, Pi.single_apply, hj]
    have hzero : z + (0 : ℝ) • Pi.single i 1 = z := by simp
    simp only [pderiv_mul, map_add, map_mul, eval_X, pderiv_X, hd]
    convert hq.mul he using 1
    simp only [hzero]

private theorem eval_pderiv_eq_fderiv {I : Type*} [Fintype I] [DecidableEq I]
    (q : MvPolynomial I ℝ) (z : I → ℝ) (i : I) :
    MvPolynomial.eval z (pderiv i q) =
      fderiv ℝ (fun y : I → ℝ => MvPolynomial.eval y q) z (Pi.single i 1) := by
  let a : I → ℝ := Pi.single i 1
  let L (t : ℝ) := z + t • a
  have hL : HasDerivAt L a 0 := by
    simpa [L] using (((hasDerivAt_id' (0 : ℝ)).smul_const a).const_add z)
  have hz : L 0 = z := by simp [L]
  have hq := (contDiff_eval_realMvPolynomial q).differentiable (by simp) z
  have hbase : HasFDerivAt (fun y : I → ℝ => MvPolynomial.eval y q)
      (fderiv ℝ (fun y : I → ℝ => MvPolynomial.eval y q) z) (L 0) := by
    rw [hz]
    exact hq.hasFDerivAt
  have he := (hbase.comp_hasDerivAt (0 : ℝ) hL).deriv
  change deriv (fun t : ℝ => MvPolynomial.eval (z + t • Pi.single i 1) q) 0 = _ at he
  rw [(hasDerivAt_eval_along_coordinate q z i).deriv] at he
  exact he

private theorem totalDegree_pderiv_lt_of_pos {I : Type*} (q : MvPolynomial I ℝ)
    (i : I) (hq : 0 < q.totalDegree) : (pderiv i q).totalDegree < q.totalDegree := by
  classical
  change ((pderiv i q).support.sup fun s => s.sum fun _ e => e) < q.totalDegree
  apply (Finset.sup_lt_iff hq).mpr
  intro m hm
  have hcoeff : q.coeff (m + Finsupp.single i 1) ≠ 0 := by
    intro hz
    rw [mem_support_iff, coeff_pderiv, hz, zero_mul] at hm
    exact hm rfl
  have hd := le_totalDegree (mem_support_iff.mpr hcoeff)
  have he : (m + Finsupp.single i 1).sum (fun (_ : I) (a : ℕ) => a) =
      m.sum (fun (_ : I) (a : ℕ) => a) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index]
    rfl
  rw [he] at hd
  exact lt_of_lt_of_le (Nat.lt_succ_self _) hd

private theorem exists_pderiv_ne_zero_of_totalDegree_pos {I : Type*} (q : MvPolynomial I ℝ)
    (hq : 0 < q.totalDegree) : ∃ i, pderiv i q ≠ 0 := by
  classical
  have hq' : q ≠ C (q.coeff 0) := fun he => hq.ne' (totalDegree_eq_zero_iff_eq_C.mpr he)
  obtain ⟨d, hd⟩ : ∃ d, q.coeff d ≠ (C (q.coeff 0)).coeff d := by
    by_contra! hh
    exact hq' (MvPolynomial.ext _ _ hh)
  have hd0 : d ≠ 0 := by
    intro h
    subst d
    simp at hd
  have hdq : q.coeff d ≠ 0 := by simpa [coeff_C, hd0, Ne.symm hd0] using hd
  obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra! hh
    exact hd0 (Finsupp.ext (by simpa using hh))
  have hle : Finsupp.single i 1 ≤ d := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
  refine ⟨i, fun hp => ?_⟩
  let m := d - Finsupp.single i 1
  have he : m + Finsupp.single i 1 = d := tsub_add_cancel_of_le hle
  have hc := congrArg (fun f : MvPolynomial I ℝ => f.coeff m) hp
  change ((pderiv i q).coeff m) = (0 : MvPolynomial I ℝ).coeff m at hc
  rw [coeff_pderiv, he] at hc
  have hpos : (0 : ℝ) < (m i : ℝ) + 1 := by positivity
  exact (mul_ne_zero hdq hpos.ne') (hc.trans rfl)

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P}
variable {η : ℝ} {H₀ : Hermitian N}

/-- A nonzero real polynomial in the Hermitian coordinates of (74) is
nonzero at almost every time and sample on the positive-definite region. -/
theorem MatrixSDESolution.ae_eval_mvPolynomial_ne_zero_of_posDef
    (X : MatrixSDESolution D η H₀) {q : MvPolynomial (MatrixCoordinate N) ℝ}
    (hq : q ≠ 0) (T : ℝ≥0) :
    ∀ᵐ p : ℝ × Ω ∂((volume : Measure ℝ).restrict (Ioc 0 (T : ℝ))).prod P,
      (X.matrix p.1.toNNReal p.2 : ComplexMatrix N).PosDef →
        MvPolynomial.eval (X.X p.1.toNNReal p.2) q ≠ 0 := by
  induction hdegree : q.totalDegree using Nat.strong_induction_on generalizing q with
  | h n ih =>
    by_cases hn : n = 0
    · have hC := totalDegree_eq_zero_iff_eq_C.mp (hdegree.trans hn)
      have hc : q.coeff 0 ≠ 0 := fun h => hq (hC.trans (by simp [h]))
      exact Eventually.of_forall fun p _ => by
        nth_rw 1 [hC]
        simpa only [eval_C] using hc
    · have hp : 0 < q.totalDegree := hdegree ▸ Nat.pos_of_ne_zero hn
      obtain ⟨i, hi⟩ := exists_pderiv_ne_zero_of_totalDegree_pos q hp
      have hlt : (pderiv i q).totalDegree < n := (totalDegree_pderiv_lt_of_pos q i hp).trans_eq hdegree
      have hderiv := X.ae_matrixCoordinateTest_fderiv_zero
        ((contDiff_eval_realMvPolynomial q).of_le (by norm_num)) T
      filter_upwards [ih _ hlt hi rfl, hderiv] with p hip hdp hpd hz
      apply hip hpd
      rw [eval_pderiv_eq_fderiv, hdp hz hpd]
      rfl

/-- The Hankel matrix of traces of powers of a square matrix. -/
private def tracePowerMatrix {N : ℕ} {R : Type*} [CommRing R]
    (H : Matrix (Fin N) (Fin N) R) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j => Matrix.trace (H ^ (i.val + j.val))

private theorem trace_pow_eq_sum_eigenvalue_pow {N : ℕ} (H : Hermitian N) (k : ℕ) :
    Matrix.trace ((H : ComplexMatrix N) ^ k) =
      ∑ i, ((orderedHermitianEigenvalues H i : ℝ) : ℂ) ^ k := by
  obtain ⟨U, hU⟩ := exists_unitary_conjugate_orderedDiagonal H
  let F := Unitary.conjStarAlgAut ℝ (ComplexMatrix N) U
  have hF : F (H : ComplexMatrix N) = Matrix.diagonal (fun i : Fin N =>
      (orderedHermitianEigenvalues H i : ℂ)) := by
    exact congrArg (fun A : Hermitian N => (A : ComplexMatrix N)) hU
  have htrace (A : ComplexMatrix N) : Matrix.trace (F A) = Matrix.trace A := by
    rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]
  rw [← htrace ((H : ComplexMatrix N) ^ k), map_pow, hF, Matrix.diagonal_pow]
  simp [Matrix.trace]

private theorem tracePowerMatrix_eq_vandermondeGram {N : ℕ} (H : Hermitian N) :
    tracePowerMatrix (H : ComplexMatrix N) =
      let V := Matrix.vandermonde (fun i => (orderedHermitianEigenvalues H i : ℂ))
      Vᵀ * V := by
  ext i j
  simp only [tracePowerMatrix, Matrix.of_apply, trace_pow_eq_sum_eigenvalue_pow,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.vandermonde]
  simp [pow_add]

private theorem re_det_tracePowerMatrix_eq {N : ℕ} (H : Hermitian N) :
    (tracePowerMatrix (H : ComplexMatrix N)).det.re =
      (Matrix.vandermonde (orderedHermitianEigenvalues H)).det ^ 2 := by
  let V := Matrix.vandermonde (orderedHermitianEigenvalues H)
  have h : Matrix.vandermonde (fun i => (orderedHermitianEigenvalues H i : ℂ)) =
      V.map Complex.ofRealHom := by
    ext i j
    simp [V, Matrix.vandermonde]
  rw [tracePowerMatrix_eq_vandermondeGram H]
  change ((Matrix.vandermonde (fun i => (orderedHermitianEigenvalues H i : ℂ)))ᵀ *
    Matrix.vandermonde (fun i => (orderedHermitianEigenvalues H i : ℂ))).det.re = _
  have hd : (V.map Complex.ofRealHom).det = (V.det : ℂ) :=
    (Complex.ofRealHom.map_det V).symm
  rw [h, Matrix.det_mul, Matrix.det_transpose, hd]
  simp [V, pow_two]

private noncomputable def realPartMvPolynomial {I : Type*}
    (p : MvPolynomial I ℂ) : MvPolynomial I ℝ :=
  ∑ d ∈ p.support, MvPolynomial.monomial d (p.coeff d).re

private theorem eval_realPartMvPolynomial {I : Type*} (p : MvPolynomial I ℂ) (z : I → ℝ) :
    MvPolynomial.eval z (realPartMvPolynomial p) =
      (MvPolynomial.eval (fun i => (z i : ℂ)) p).re := by
  rw [realPartMvPolynomial, map_sum, MvPolynomial.eval_eq, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [MvPolynomial.eval_monomial]
  have h : (∏ i ∈ d.support, (z i : ℂ) ^ d i) = ((∏ i ∈ d.support, z i ^ d i : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [h]
  simp only [Finsupp.prod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private noncomputable def polynomialCoordinateMatrix (N : ℕ) :
    Matrix (Fin N) (Fin N) (MvPolynomial (MatrixCoordinate N) ℂ) :=
  Matrix.of fun i j => ∑ a : MatrixCoordinate N,
    MvPolynomial.C ((((matrixCoordinates N).symm (Pi.single a 1) : Hermitian N) :
      ComplexMatrix N) i j) * MvPolynomial.X a

private theorem eval_polynomialCoordinateMatrix {N : ℕ} (z : MatrixCoordinates N) :
    (polynomialCoordinateMatrix N).map (MvPolynomial.eval (fun i => (z i : ℂ))) =
      ((matrixCoordinates N).symm z : Hermitian N) := by
  have he (a : MatrixCoordinate N) : Pi.single a (z a) =
      z a • (Pi.single a 1 : MatrixCoordinates N) := by
    rw [← Pi.single_smul', smul_eq_mul, mul_one]
  calc
    _ = ∑ a : MatrixCoordinate N, z a •
        (((matrixCoordinates N).symm (Pi.single a 1) : Hermitian N) : ComplexMatrix N) := by
      ext i j
      simp [polynomialCoordinateMatrix, Matrix.sum_apply, Complex.real_smul, mul_comm]
    _ = _ := by
      let L : MatrixCoordinates N →ₗ[ℝ] ComplexMatrix N :=
        (selfAdjoint.submodule ℝ (ComplexMatrix N)).subtype.comp
          (matrixCoordinates N).symm.toLinearMap
      change (∑ a : MatrixCoordinate N, z a • L (Pi.single a 1)) = L z
      have h := congrArg L (Finset.univ_sum_single z)
      simpa only [he, map_sum, map_smul] using h

private theorem tracePowerMatrix_map {N : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (H : Matrix (Fin N) (Fin N) R) :
    (tracePowerMatrix H).map f = tracePowerMatrix (H.map f) := by
  ext i j
  simp only [tracePowerMatrix, Matrix.map_apply, Matrix.of_apply, Matrix.trace, Matrix.diag, map_sum]
  rw [← Matrix.map_pow]
  rfl

/-- The squared Vandermonde of the spectrum as a nonzero polynomial in
the real coordinates of the actual Hermitian matrix. -/
noncomputable def matrixCoordinateDiscriminantPolynomial (N : ℕ) :
    MvPolynomial (MatrixCoordinate N) ℝ :=
  realPartMvPolynomial (tracePowerMatrix (polynomialCoordinateMatrix N)).det

theorem eval_matrixCoordinateDiscriminantPolynomial {N : ℕ} (z : MatrixCoordinates N) :
    MvPolynomial.eval z (matrixCoordinateDiscriminantPolynomial N) =
      (Matrix.vandermonde (orderedHermitianEigenvalues ((matrixCoordinates N).symm z))).det ^ 2 := by
  rw [matrixCoordinateDiscriminantPolynomial, eval_realPartMvPolynomial, RingHom.map_det]
  change ((tracePowerMatrix (polynomialCoordinateMatrix N)).map
    (MvPolynomial.eval (fun i => (z i : ℂ)))).det.re = _
  rw [tracePowerMatrix_map, eval_polynomialCoordinateMatrix, re_det_tracePowerMatrix_eq]

theorem matrixCoordinateDiscriminantPolynomial_ne_zero (N : ℕ) :
    matrixCoordinateDiscriminantPolynomial N ≠ 0 := by
  let x (i : Fin N) : ℝ := -(i.val : ℝ)
  have hx : StrictAnti x := by
    intro i j hij
    exact neg_lt_neg (by exact_mod_cast hij)
  let z := matrixCoordinates N (hermitianDiagonal x)
  have he : orderedHermitianEigenvalues ((matrixCoordinates N).symm z) = x := by
    rw [show (matrixCoordinates N).symm z = hermitianDiagonal x from
      (matrixCoordinates N).symm_apply_apply _, orderedHermitianEigenvalues_diagonal _ hx.antitone]
  intro hz
  have hnonzero := Matrix.det_vandermonde_ne_zero_iff.mpr hx.injective
  have h := eval_matrixCoordinateDiscriminantPolynomial z
  rw [hz, map_zero, he] at h
  exact (pow_ne_zero 2 hnonzero) h.symm

/-- Almost every deterministic time in a bounded positive horizon has an
almost surely simple matrix spectrum, from every semidefinite start. -/
theorem MatrixSDESolution.ae_time_ae_strict_orderedHermitianEigenvalues
    (X : MatrixSDESolution D η H₀) (hH : (H₀ : ComplexMatrix N).PosSemidef) (T : ℝ≥0) :
    ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioc 0 (T : ℝ)),
      ∀ᵐ w ∂P, StrictAnti (orderedHermitianEigenvalues (X.matrix r.toNNReal w)) := by
  have hp := Measure.ae_ae_of_ae_prod
    (X.ae_eval_mvPolynomial_ne_zero_of_posDef (matrixCoordinateDiscriminantPolynomial_ne_zero N) T)
  filter_upwards [hp, ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := (0 : ℝ)) (b := (T : ℝ)))]
    with r hr hrT
  have hrt : 0 < r.toNNReal := Real.toNNReal_pos.mpr hrT.1
  filter_upwards [hr, X.ae_posDef hH] with w hw hpd
  have hq := hw (hpd r.toNNReal hrt)
  rw [eval_matrixCoordinateDiscriminantPolynomial] at hq
  change (Matrix.vandermonde (orderedHermitianEigenvalues (X.matrix r.toNNReal w))).det ^ 2 ≠ 0 at hq
  exact (antitone_orderedHermitianEigenvalues _).strictAnti_of_injective
    (Matrix.det_vandermonde_ne_zero_iff.mp (fun h => hq (by simp [h])))

theorem MatrixSDESolution.exists_pos_time_ae_strict_orderedHermitianEigenvalues
    (X : MatrixSDESolution D η H₀) (hH : (H₀ : ComplexMatrix N).PosSemidef)
    {T : ℝ≥0} (hT : 0 < T) :
    ∃ s : ℝ≥0, 0 < s ∧ s ≤ T ∧
      ∀ᵐ w ∂P, StrictAnti (orderedHermitianEigenvalues (X.matrix s w)) := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 (T : ℝ))
  have hμ : μ ≠ 0 := by
    intro h
    have ht : μ Set.univ ≠ 0 := by
      simp only [μ, Measure.restrict_apply_univ]
      rw [Real.volume_Ioc, sub_zero]
      exact ENNReal.ofReal_ne_zero_iff.mpr (by exact_mod_cast hT)
    exact ht (by simp [h])
  let : (ae μ).NeBot := ae_neBot.mpr hμ
  have he : ∀ᵐ r ∂μ, r ∈ Ioc (0 : ℝ) (T : ℝ) ∧
      ∀ᵐ w ∂P, StrictAnti (orderedHermitianEigenvalues (X.matrix r.toNNReal w)) :=
    (ae_restrict_mem measurableSet_Ioc).and (X.ae_time_ae_strict_orderedHermitianEigenvalues hH T)
  obtain ⟨r, hr, hgood⟩ := he.exists
  exact ⟨r.toNNReal, Real.toNNReal_pos.mpr hr.1, Real.toNNReal_le_iff_le_coe.mpr hr.2, hgood⟩

set_option maxHeartbeats 1000000 in
/-- Deterministic good times approaching zero for a matrix process from a
possibly repeated, semidefinite initial spectrum. -/
theorem MatrixSDESolution.exists_strict_orderedHermitianEigenvalues_times_tendsto_zero
    (X : MatrixSDESolution D η H₀) (hH : (H₀ : ComplexMatrix N).PosSemidef) :
    ∃ s : ℕ → ℝ≥0, (∀ k, 0 < s k) ∧ Tendsto s atTop (𝓝 0) ∧
      ∀ k, ∀ᵐ w ∂P, StrictAnti (orderedHermitianEigenvalues (X.matrix (s k) w)) := by
  classical
  let T (n : ℕ) : ℝ≥0 := ((n : ℝ≥0) + 1)⁻¹
  have hT (n : ℕ) : 0 < T n := by
    dsimp only [T]
    positivity
  have hS (n : ℕ) : ∃ s : ℝ≥0, 0 < s ∧ s ≤ T n ∧
      ∀ᵐ w ∂P, StrictAnti (orderedHermitianEigenvalues (X.matrix s w)) :=
    X.exists_pos_time_ae_strict_orderedHermitianEigenvalues hH (hT n)
  choose s hs hbound hgood using hS
  refine ⟨s, hs, ?_, hgood⟩
  have htR : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have ht : Tendsto T atTop (𝓝 0) := by
    apply NNReal.tendsto_coe.mp
    simpa only [T, NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one,
      NNReal.coe_zero] using htR
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => zero_le) hbound

end ISDE.Finite
