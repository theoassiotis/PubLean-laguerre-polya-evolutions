import ISDE.Approximation.RadialFourierTest
import ISDE.Approximation.OrbitalExponentialFiber
import ISDE.Intertwiners.AdjacentDensity
import ISDE.Finite.VandermondeTransform
import OrbitalBeta.Boundary.JointDiagonalCharacteristic
import OrbitalBeta.Foundations.OrbitalBesselRealRepresentation
import OrbitalBeta.Foundations.FiniteOrbitalLaplaceContinuity

/-! The unitary orbital integral (5.12) of Olshanski–Vershik,
arXiv:math/9601215v1, for the actual theta-one orbital prefix kernel.
The proof iterates the adjacent orbital density. -/

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace ISDE.Approximation

open OrbitalBeta OrbitalBeta.Draft OrbitalBeta.Foundations

/-- The angular transform of the trace increments of the actual
finite orbital prefix with top row `b`. -/
noncomputable def orbitalTraceFourier (n : ℕ) (b : Row (n+1)) (z : Fin (n+1) → ℝ) : ℂ :=
  finiteJointDiagonalLaplace thetaOne n (n+1) b le_rfl (fun i => Complex.I * (z i : ℂ))

theorem orbitalTraceFourier_eq_integral (n : ℕ) (b : Row (n+1)) (z : Fin (n+1) → ℝ) :
    orbitalTraceFourier n b z =
      ∫ p, tupleAngularPhase z (prefixDiagonalVector n p) ∂orbitalBetaPrefix (.finite thetaOne) n b := by
  unfold orbitalTraceFourier finiteJointDiagonalLaplace
  apply integral_congr_ae
  filter_upwards with p
  unfold finiteJointDiagonalIntegrand tupleAngularPhase prefixDiagonalVector
  simp only [Fin.castLE_rfl, id_eq]
  congr 1
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem continuous_orbitalTraceFourier (n : ℕ) :
    Continuous (fun q : Row (n+1) × (Fin (n+1) → ℝ) => orbitalTraceFourier n q.1 q.2) := by
  have h : Continuous (fun q : Row (n+1) × (Fin (n+1) → ℝ) =>
      (q.1, fun i => Complex.I * (q.2 i : ℂ))) :=
    continuous_fst.prodMk (continuous_pi fun i => continuous_const.mul
      (Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_snd)))
  exact (continuous_joint_finiteJointDiagonalLaplace thetaOne n (n+1) le_rfl).comp h

theorem norm_orbitalTraceFourier_le_one (n : ℕ) (b : Row (n+1)) (z : Fin (n+1) → ℝ) :
    ‖orbitalTraceFourier n b z‖ ≤ 1 := by
  rw [orbitalTraceFourier_eq_integral]
  simpa using norm_integral_le_of_norm_le_const (μ := orbitalBetaPrefix (.finite thetaOne) n b)
    (C := 1) (Eventually.of_forall fun p => (norm_tupleAngularPhase z _).le)

private theorem orbitalTraceFourier_succ (n : ℕ) (b : Row (n+2)) (z : Fin (n+2) → ℝ) :
    orbitalTraceFourier (n+1) b z =
      Complex.exp (Complex.I * (z (Fin.last (n+1)) : ℂ) * (rowSum b : ℂ)) *
        ∫ a, orbitalTraceFourier n a (fun i => z i.castSucc - z (Fin.last (n+1)))
          ∂dixonAnderson (.finite thetaOne) n b := by
  unfold orbitalTraceFourier
  rw [finiteJointDiagonalLaplace_succ]
  simp only [Complex.ofReal_sub, mul_sub]

private theorem antitone_of_mem_decreasingInterlacingRegion {K : ℕ}
    {b : Row (K+1)} {y : Fin K → ℝ} (hy : y ∈ decreasingInterlacingRegion b) :
    Antitone y := by
  intro i j hij
  rcases hij.eq_or_lt with rfl | hij
  · exact le_rfl
  · exact (hy j).2.trans ((b.property (by
      change i.val+1 ≤ j.val
      exact hij)).trans (hy i).1)

private theorem descendingVandermonde_nonneg_of_antitone {K : ℕ}
    {y : Fin K → ℝ} (hy : Antitone y) :
    0 ≤ descendingVandermonde y := by
  rw [descendingVandermonde_eq_product]
  exact Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j hj =>
    sub_nonneg.mpr (hy (Finset.mem_Ioi.mp hj).le)

set_option backward.isDefEq.respectTransparency false in
private theorem integral_orbitalTraceFourier_adjacent (n : ℕ) (b : Row (n+2))
    (hb : StrictAnti b.val) (w : Fin (n+1) → ℝ) :
    (descendingVandermonde b.val : ℂ) *
      (∫ a, orbitalTraceFourier n a w ∂dixonAnderson (.finite thetaOne) n b) =
      ((n+1).factorial : ℂ) *
        ∫ y in decreasingInterlacingRegion b,
          (descendingVandermonde y : ℂ) * orbitalTraceFourier n (sortedRow y) w := by
  let f (y : Fin (n+1) → ℝ) := orbitalTraceFourier n (sortedRow y) w
  have hf : Continuous f := (continuous_orbitalTraceFourier n).comp
    (continuous_sortedRow.prodMk continuous_const)
  have hi := integral_map (μ := dixonAnderson (.finite thetaOne) n b)
    (φ := (Subtype.val : Row (n+1) → Fin (n+1) → ℝ)) (f := f)
    measurable_subtype_coe.aemeasurable hf.aestronglyMeasurable
  simp only [f, sortedRow_of_row] at hi
  rw [← hi, dixonAnderson_thetaOne_adjacent_density n b hb]
  have hweight : Measurable (fun y : Fin (n+1) → ℝ => ENNReal.ofReal
      (((n+1).factorial : ℝ) * descendingVandermonde y / descendingVandermonde b.val)) :=
    ((continuous_const.mul contDiff_descendingVandermonde.continuous).div_const _).measurable.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hweight (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f]
  simp only [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_decreasingInterlacingRegion b)] with y hy
  have hv := descendingVandermonde_nonneg_of_antitone (antitone_of_mem_decreasingInterlacingRegion hy)
  have hbpos := ISDE.Finite.descendingVandermonde_pos hb
  rw [ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (by positivity) hv) hbpos.le),
    Complex.real_smul, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]
  have hne : (descendingVandermonde b.val : ℂ) ≠ 0 := by exact_mod_cast hbpos.ne'
  field_simp
  rfl

private theorem angularVandermonde_mul_orbitalTraceFourier_injective :
    ∀ (n : ℕ) (b : Row (n+1)) (_ : StrictAnti b.val) (z : Fin (n+1) → ℝ)
      (_ : Function.Injective z),
      angularVandermonde z * (descendingVandermonde b.val : ℂ) * orbitalTraceFourier n b z =
        unitaryOrbitalFactor (n+1) * (exponentialPairingMatrix z b.val).det := by
  intro n
  induction n with
  | zero =>
    intro b _ z _
    have hφ : orbitalTraceFourier 0 b z = Complex.exp (Complex.I * (z 0 : ℂ) * (b.val 0 : ℂ)) := by
      change (∫ p, finiteJointDiagonalIntegrand le_rfl (fun i : Fin 1 => Complex.I * (z i : ℂ)) p
        ∂Measure.dirac ((),b)) = _
      rw [integral_dirac]
      simp [finiteJointDiagonalIntegrand, prefixDiagonal]
    simp [angularVandermonde, descendingVandermonde_eq_product, hφ, exponentialPairingMatrix]
  | succ n ih =>
    intro b hb z hz
    let w (i : Fin (n+1)) := z i.castSucc - z (Fin.last (n+1))
    let D := ∏ i : Fin (n+1), Complex.I * (w i : ℂ)
    let e := Complex.exp (Complex.I * (z (Fin.last (n+1)) : ℂ) * (rowSum b : ℂ))
    have hw : Function.Injective w := by
      intro i j hij
      apply Fin.castSucc_injective _
      apply hz
      exact sub_left_injective hij
    have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (hz.ne (Fin.castSucc_ne_last i))))
    have hint : (∫ y in decreasingInterlacingRegion b,
          angularVandermonde w * ((descendingVandermonde y : ℂ) *
            orbitalTraceFourier n (sortedRow y) w)) =
        unitaryOrbitalFactor (n+1) *
          ∫ y in decreasingInterlacingRegion b, (exponentialPairingMatrix w y).det := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      have hinj : ∀ᵐ (y : Fin (n+1) → ℝ) ∂volume, Function.Injective y := by
        rw [volume_pi]
        exact InterlacingDiffusions.ae_injective_tuple volume (n+1)
      filter_upwards [ae_restrict_of_ae hinj, ae_restrict_mem (measurableSet_decreasingInterlacingRegion b)]
        with y hiy hy
      let a : Row (n+1) := ⟨y, antitone_of_mem_decreasingInterlacingRegion hy⟩
      have h := ih a (a.property.strictAnti_of_injective hiy) w hw
      rw [show sortedRow y = a from sortedRow_of_row a]
      simpa only [a, mul_assoc] using h
    have hbox : (∫ y in decreasingInterlacingRegion b, (exponentialPairingMatrix w y).det) =
        e⁻¹ * (exponentialPairingMatrix z b.val).det / D := by
      have h := integral_orbitalExponentialDet_interlacing b.val z b.property hz
      simpa only [decreasingInterlacingRegion, exponentialPairingMatrix, D, w, e,
        rowSum, Complex.ofReal_sum, neg_mul, Complex.exp_neg] using h
    have he : e ≠ 0 := Complex.exp_ne_zero _
    have hzA : angularVandermonde z = angularVandermonde w * D := angularVandermonde_succ z
    have hΦ : orbitalTraceFourier (n+1) b z =
        e * ∫ a, orbitalTraceFourier n a w ∂dixonAnderson (.finite thetaOne) n b :=
      orbitalTraceFourier_succ n b z
    calc
      _ = (D * e) * angularVandermonde w * ((descendingVandermonde b.val : ℂ) *
            (∫ a, orbitalTraceFourier n a w ∂dixonAnderson (.finite thetaOne) n b)) := by
        rw [hzA, hΦ]
        ring
      _ = (D * e) * ((n+1).factorial : ℂ) *
          (∫ y in decreasingInterlacingRegion b, angularVandermonde w *
            ((descendingVandermonde y : ℂ) * orbitalTraceFourier n (sortedRow y) w)) := by
        rw [integral_orbitalTraceFourier_adjacent n b hb w, integral_const_mul]
        ring
      _ = _ := by
        rw [hint, hbox, unitaryOrbitalFactor_succ (n+1)]
        field_simp

/-- The unitary orbital integral with its two Vandermondes moved to the
left. On tied frequency vectors both sides vanish, so no exclusion of
frequencies is needed. The top row is strictly decreasing. -/
theorem angularVandermonde_mul_orbitalTraceFourier (n : ℕ) (b : Row (n+1))
    (hb : StrictAnti b.val) (z : Fin (n+1) → ℝ) :
    angularVandermonde z * (descendingVandermonde b.val : ℂ) * orbitalTraceFourier n b z =
      unitaryOrbitalFactor (n+1) * (exponentialPairingMatrix z b.val).det := by
  by_cases hz : Function.Injective z
  · exact angularVandermonde_mul_orbitalTraceFourier_injective n b hb z hz
  · obtain ⟨i,j,he,hne⟩ := Function.not_injective_iff.mp hz
    have hv : descendingVandermonde z = 0 := by
      unfold descendingVandermonde
      exact Matrix.det_zero_of_row_eq hne (funext fun k => by simp [he])
    have hd : (exponentialPairingMatrix z b.val).det = 0 := by
      exact Matrix.det_zero_of_row_eq hne (funext fun k => by simp [exponentialPairingMatrix, he])
    simp [angularVandermonde, hv, hd]

end ISDE.Approximation
