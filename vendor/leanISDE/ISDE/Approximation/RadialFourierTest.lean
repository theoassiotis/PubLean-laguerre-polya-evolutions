import ISDE.Approximation.TupleFourier
import ISDE.Approximation.OrderedDensities
import Mathlib.Data.Nat.Choose.Basic

/-! The alternating Fourier test calculation in (7.13)–(7.16) of
Olshanski–Vershik, arXiv:math/9601215v1, in angular frequency. -/

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators SchwartzMap

namespace ISDE.Approximation

/-- The determinant of angular phases, as in the unitary orbital formula. -/
noncomputable def exponentialPairingMatrix {K : ℕ} (z x : Fin K → ℝ) :
    Matrix (Fin K) (Fin K) ℂ :=
  Matrix.of fun i j => Complex.exp (Complex.I * (z i : ℂ) * (x j : ℂ))

private theorem exponentialPairingMatrix_det_expansion {K : ℕ} (z x : Fin K → ℝ) :
    (exponentialPairingMatrix z x).det =
      ∑ σ : Equiv.Perm (Fin K), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        tupleAngularPhase z (x ∘ σ.symm) := by
  rw [Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  simp only [exponentialPairingMatrix, Matrix.of_apply, tupleAngularPhase,
    ← Complex.exp_sum, Function.comp_apply]
  congr 2
  have hp := Equiv.sum_comp σ (fun i => (z i : ℂ) * (x (σ.symm i) : ℂ))
  simp only [Equiv.symm_apply_apply] at hp
  rw [← hp, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Inverse Fourier testing of the exponential determinant on an
alternating test contributes exactly one factorial. -/
theorem integral_exponentialPairingMatrix_mul_angularTupleTest {K : ℕ}
    (g : 𝓢(Fin K → ℝ, ℝ))
    (halt : ∀ (σ : Equiv.Perm (Fin K)) x,
      g (x ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℝ) * g x)
    (x : Fin K → ℝ) :
    (∫ z, (exponentialPairingMatrix z x).det * angularTupleTest g z) =
      (K.factorial : ℂ) * (g x : ℂ) := by
  have hi (σ : Equiv.Perm (Fin K)) :
      Integrable (fun z => tupleAngularPhase z (x ∘ σ.symm) * angularTupleTest g z) :=
    (angularTupleTest_integrable g).bdd_mul
      (continuous_tupleAngularPhase.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
      (Eventually.of_forall fun z => (norm_tupleAngularPhase z _).le)
  simp_rw [exponentialPairingMatrix_det_expansion, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun σ _ => (hi σ).const_mul _)]
  simp_rw [integral_const_mul, integral_tupleAngularPhase_mul_angularTupleTest, halt,
    Equiv.Perm.sign_symm, Complex.ofReal_mul, Complex.ofReal_intCast]
  have hsign (σ : Equiv.Perm (Fin K)) :
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  simp_rw [← mul_assoc, hsign, one_mul]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- The product of factorials in the unitary orbital formula. -/
noncomputable def unitaryOrbitalFactor (K : ℕ) : ℂ :=
  ∏ i : Fin K, (i.val.factorial : ℂ)

theorem unitaryOrbitalFactor_ne_zero (K : ℕ) : unitaryOrbitalFactor K ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast Nat.factorial_ne_zero i.val

@[simp] theorem unitaryOrbitalFactor_one : unitaryOrbitalFactor 1 = 1 := by
  simp [unitaryOrbitalFactor]

theorem unitaryOrbitalFactor_succ (K : ℕ) :
    unitaryOrbitalFactor (K+1) = unitaryOrbitalFactor K * (K.factorial : ℂ) := by
  simp only [unitaryOrbitalFactor, Fin.prod_univ_castSucc, Fin.val_castSucc, Fin.val_last]

theorem ofReal_fullDeterminantPrefactor (K : ℕ) :
    (fullDeterminantPrefactor K : ℂ) = ((K.factorial : ℂ) * unitaryOrbitalFactor K)⁻¹ := by
  unfold fullDeterminantPrefactor unitaryOrbitalFactor
  simp [Finset.prod_inv_distrib, mul_comm]

/-- The angular Vandermonde with the power of (i) included as
in the denominator of the unitary orbital formula. -/
noncomputable def angularVandermonde {K : ℕ} (z : Fin K → ℝ) : ℂ :=
  Complex.I ^ (K.choose 2) * (descendingVandermonde z : ℂ)

theorem angularVandermonde_succ {K : ℕ} (z : Fin (K+1) → ℝ) :
    angularVandermonde z =
      angularVandermonde (fun i : Fin K => z i.castSucc - z (Fin.last K)) *
        ∏ i : Fin K, Complex.I * ((z i.castSucc - z (Fin.last K) : ℝ) : ℂ) := by
  have hsplit (i : Fin K) :
      Finset.Ioi i.castSucc =
        insert (Fin.last K) ((Finset.Ioi i).map Fin.castSuccEmb) := by
    ext j
    refine Fin.lastCases ?_ (fun l => ?_) j
    · simp
    · simp [Fin.le_last l.castSucc]
  have hnot (i : Fin K) : Fin.last K ∉ (Finset.Ioi i).map Fin.castSuccEmb := by
    simp only [Finset.mem_map, Fin.castSuccEmb_apply]
    rintro ⟨j, _, hj⟩
    exact Fin.castSucc_ne_last j hj
  have hv :
      descendingVandermonde z =
        descendingVandermonde (fun i : Fin K => z i.castSucc - z (Fin.last K)) *
          ∏ i : Fin K, (z i.castSucc - z (Fin.last K)) := by
    simp only [descendingVandermonde_eq_product, Fin.prod_univ_castSucc (n := K)]
    have hlast : Finset.Ioi (Fin.last K) = ∅ := by
      ext a
      simp [Fin.le_last a]
    rw [hlast, Finset.prod_empty, mul_one]
    have hrow (i : Fin K) :
        (∏ j > i.castSucc, (z i.castSucc - z j)) =
          (∏ j > i, (z i.castSucc - z j.castSucc)) * (z i.castSucc - z (Fin.last K)) := by
      rw [hsplit, Finset.prod_insert (hnot i), Finset.prod_map, mul_comm]
      rfl
    simp_rw [hrow, sub_sub_sub_cancel_right, ← Finset.prod_mul_distrib]
  rw [angularVandermonde, angularVandermonde, hv, Complex.ofReal_mul, Complex.ofReal_prod,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hchoose : (K+1).choose 2 = K.choose 2 + K := by
    simpa [Nat.choose_one_right, add_comm] using Nat.choose_succ_succ K 1
  rw [hchoose, pow_add]
  ring

private theorem det_splineFourierMatrix_const {K : ℕ} (μ : Measure ℝ) (z : Fin K → ℝ) :
    (splineFourierMatrix (fun _ : Fin K => μ) z).det =
      (-1 : ℂ) ^ (K.choose 2) * angularVandermonde z * ∏ j, charFun μ (z j) := by
  let A : Matrix (Fin K) (Fin K) ℂ :=
    (Matrix.vandermonde fun j => ((-z j : ℝ) : ℂ)).transpose
  have hA : A.det = (descendingVandermonde z : ℂ) := by
    rw [show A = ((Matrix.vandermonde fun j => -z j).map Complex.ofRealHom).transpose by
      ext i j
      simp [A, Matrix.vandermonde, Matrix.map_apply]]
    rw [Matrix.det_transpose]
    exact (RingHom.map_det Complex.ofRealHom _).symm
  have hentries : splineFourierMatrix (fun _ : Fin K => μ) z =
      Matrix.of (fun i j => charFun μ (z j) *
        (Matrix.of (fun i j => (-Complex.I) ^ i.val * A i j) : Matrix (Fin K) (Fin K) ℂ) i j) := by
    ext i j
    simp only [splineFourierMatrix, Matrix.of_apply, A, Matrix.transpose_apply, Matrix.vandermonde_apply]
    rw [← mul_pow]
    push_cast
    ring
  rw [hentries, Matrix.det_mul_row, Matrix.det_mul_column, hA, Finset.prod_pow_eq_pow_sum]
  rw [Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id, ← Nat.choose_two_right,
    angularVandermonde, neg_eq_neg_one_mul, mul_pow]
  ring

/-- The Fourier expression for identical diagonal marginals collapses
to one angular Vandermonde and the product characteristic function. -/
theorem weakSplineDeterminant_const_eq_radialFourier {K : ℕ} (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (g : 𝓢(Fin K → ℝ, ℝ)) :
    (weakSplineDeterminant (fun _ : Fin K => μ) g : ℂ) =
      (fullDeterminantPrefactor K : ℂ) *
        ∫ z, (angularVandermonde z * angularTupleTest g z) *
          ∏ i, charFun μ (z i) := by
  rw [weakSplineDeterminant_eq_integral_fourierMatrix, ← Nat.choose_two_right]
  simp_rw [det_splineFourierMatrix_const]
  have hconst : (-1 : ℂ) ^ (K.choose 2) * (-1) ^ (K.choose 2) = 1 := by
    rw [← mul_pow]
    simp
  have h : (fun z => (-1 : ℂ) ^ (K.choose 2) * angularVandermonde z * (∏ j, charFun μ (z j)) *
      angularTupleTest g z) = fun z => (-1 : ℂ) ^ (K.choose 2) *
        ((angularVandermonde z * angularTupleTest g z) * ∏ i, charFun μ (z i)) := by
    funext z
    ring
  rw [h, integral_const_mul, ← mul_assoc, mul_assoc (fullDeterminantPrefactor K : ℂ), hconst, mul_one]

/-- The polynomial factor from the orbital formula is integrable
against the angular transform of any Schwartz test. -/
theorem integrable_angularVandermonde_mul_angularTupleTest {K : ℕ} (g : 𝓢(Fin K → ℝ, ℝ)) :
    Integrable (fun z => angularVandermonde z * angularTupleTest g z) := by
  let μ : Measure ℝ := Measure.dirac 0
  have hc (z : ℝ) : charFun μ z = 1 := by simp [μ]
  have hm (z : Fin K → ℝ) :
      (splineFourierMatrix (fun _ : Fin K => μ) z).det * angularTupleTest g z =
        (-1 : ℂ) ^ (K.choose 2) * (angularVandermonde z * angularTupleTest g z) := by
    simp only [det_splineFourierMatrix_const, hc, Finset.prod_const_one, mul_one, mul_assoc]
  have hi : Integrable (fun z => (splineFourierMatrix (fun _ : Fin K => μ) z).det *
      angularTupleTest g z) := by
    simp_rw [det_splineFourierMatrix_mul_test, hc, Finset.prod_const_one, one_mul]
    exact integrable_finsetSum _ fun σ _ => (integrable_determinantFourierWeight σ g).const_mul _
  simp_rw [hm] at hi
  have hn : (-1 : ℂ) ^ (K.choose 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hn) _).mp hi

end ISDE.Approximation
