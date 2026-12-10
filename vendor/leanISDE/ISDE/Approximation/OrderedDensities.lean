import ISDE.Approximation.DeterminantDensities
import ISDE.Approximation.SymmetrizedRows

/-! Passing the ordered determinant density (58) or (63) to the
normalized weak formula on the full coordinate space. -/

open Filter MeasureTheory
open scoped BigOperators ContDiff ENNReal SchwartzMap Topology

namespace ISDE.Approximation

open OrbitalBeta.Draft

private noncomputable def orderedSplineFactor (K : ℕ) : ℝ :=
  ∏ i : Fin K, (i.val.factorial : ℝ)⁻¹

private noncomputable def splineDerivativeMatrix {K : ℕ} (p : Fin K → ℝ → ℝ)
    (y : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j => iteratedDeriv i.val (p i) (y j)

/-- The real density before restricting to the ordered chamber. -/
noncomputable def orderedSplineWeight {K : ℕ} (p : Fin K → ℝ → ℝ)
    (y : Fin K → ℝ) : ℝ :=
  orderedSplineFactor K * (splineDerivativeMatrix p y).det * descendingVandermonde y

theorem descendingVandermonde_comp_perm {K : ℕ} (σ : Equiv.Perm (Fin K)) (y : Fin K → ℝ) :
    descendingVandermonde (y ∘ σ) =
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * descendingVandermonde y :=
  Matrix.det_permute σ (Matrix.vandermonde (fun i => -y i))

theorem orderedSplineWeight_comp_perm {K : ℕ} (p : Fin K → ℝ → ℝ)
    (σ : Equiv.Perm (Fin K)) (y : Fin K → ℝ) :
    orderedSplineWeight p (y ∘ σ) = orderedSplineWeight p y := by
  have hd : (splineDerivativeMatrix p (y ∘ σ)).det =
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * (splineDerivativeMatrix p y).det :=
    Matrix.det_permute' σ (splineDerivativeMatrix p y)
  have hσ : ((Equiv.Perm.sign σ : ℤ) : ℝ) ^ 2 = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  unfold orderedSplineWeight
  rw [hd, descendingVandermonde_comp_perm]
  calc
    _ = ((Equiv.Perm.sign σ : ℤ) : ℝ) ^ 2 *
          (orderedSplineFactor K * (splineDerivativeMatrix p y).det * descendingVandermonde y) := by ring
    _ = _ := by rw [hσ, one_mul]

/-- Measurability needs the derivatives occurring in the determinant. -/
theorem measurable_orderedSplineWeight {K : ℕ} (p : Fin K → ℝ → ℝ)
    (hp : ∀ i, Measurable (iteratedDeriv i.val (p i))) : Measurable (orderedSplineWeight p) := by
  have hc (i j : Fin K) : Measurable (fun y : Fin K → ℝ => iteratedDeriv i.val (p i) (y j)) :=
    (hp i).comp (measurable_pi_apply j)
  have hm : Measurable (fun y => (splineDerivativeMatrix p y).det) := by
    simp only [Matrix.det_apply', splineDerivativeMatrix, Matrix.of_apply]
    exact Finset.measurable_fun_sum _ fun σ _ => measurable_const.mul
      (Finset.measurable_fun_prod _ fun i _ => hc (σ i) i)
  exact (measurable_const.mul hm).mul contDiff_descendingVandermonde.continuous.measurable

/-- The ordinary determinant weight is continuous for smooth scalar
densities, including at repeated observation coordinates. -/
theorem continuous_orderedSplineWeight {K : ℕ} (p : Fin K → ℝ → ℝ)
    (hp : ∀ i, ContDiff ℝ ∞ (p i)) : Continuous (orderedSplineWeight p) := by
  have hc (i j : Fin K) : Continuous (fun y : Fin K → ℝ => iteratedDeriv i.val (p i) (y j)) :=
    (ContDiff.continuous_iteratedDeriv i.val (hp i) (by simp)).comp (continuous_apply j)
  have hm : Continuous (fun y => (splineDerivativeMatrix p y).det) := by
    simp only [Matrix.det_apply', splineDerivativeMatrix, Matrix.of_apply]
    exact continuous_finsetSum _ fun σ _ => continuous_const.mul
      (continuous_finsetProd _ fun i _ => hc (σ i) i)
  exact (continuous_const.mul hm).mul contDiff_descendingVandermonde.continuous

/-- The normalized full-space integral of the ordinary determinant
weight equals the weak determinant on each smooth compact test. -/
theorem integral_orderedSplineWeight_eq_weakSplineDeterminant {K : ℕ}
    (p : Fin K → ℝ → ℝ) (hp : ∀ i, ContDiff ℝ ∞ (p i))
    (hi : ∀ i, Integrable (p i)) (hpos : ∀ i x, 0 ≤ p i x)
    {g : (Fin K → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) :
    (K.factorial : ℝ)⁻¹ * (∫ y, orderedSplineWeight p y * g y) =
      weakSplineDeterminant (fun i => volume.withDensity (fun x => ENNReal.ofReal (p i x)))
        (vandermondeTest hg hs) := by
  rw [← integral_smoothDensityDeterminant_eq_weakSplineDeterminant p hp hi hpos
    (vandermondeTest hg hs) (HasCompactSupport.mul_left (f := descendingVandermonde) hs)]
  unfold fullDeterminantPrefactor orderedSplineWeight orderedSplineFactor splineDerivativeMatrix
  conv_rhs => rw [mul_assoc, ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by simp only [vandermondeTest_apply]; ring

/-- The ordered real density gives the normalized ordinary determinant
pairing after permutation averaging. This step uses measurability and
almost-everywhere nonnegativity of the density. -/
theorem integral_symmetrize_eq_weightedDeterminant {K : ℕ}
    (μ : Measure (Row K)) (p : Fin K → ℝ → ℝ) (hp : Measurable (orderedSplineWeight p))
    (hweight : ∀ᵐ y ∂volume, 0 ≤ orderedSplineWeight p y)
    (hμ : μ.map Subtype.val = (volume.restrict (descendingChamber K)).withDensity
      (fun y => ENNReal.ofReal (orderedSplineWeight p y))) {g : (Fin K → ℝ) → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) :
    (∫ y, g y ∂symmetrizeRowMeasure μ) =
      fullDeterminantPrefactor K * ∫ y,
        (Matrix.of (fun (i j : Fin K) => iteratedDeriv i.val (p i) (y j))).det *
          vandermondeTest hg hs y := by
  rw [symmetrizeRowMeasure_eq_smul_withDensity μ
    (fun y => ENNReal.ofReal (orderedSplineWeight p y))
    (fun σ x => congrArg ENNReal.ofReal (orderedSplineWeight_comp_perm p σ x)) hμ,
    integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
    integral_withDensity_eq_integral_toReal_smul hp.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have he : (∫ y, (ENNReal.ofReal (orderedSplineWeight p y)).toReal • g y) =
      orderedSplineFactor K *
        ∫ y, (splineDerivativeMatrix p y).det * vandermondeTest hg hs y := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hweight] with y hy
    rw [ENNReal.toReal_ofReal hy, smul_eq_mul, vandermondeTest_apply, orderedSplineWeight]
    ring
  rw [he, ← mul_assoc]
  rfl

/-- The smooth ordered density implies the weak pairing of the symmetrized
law. The hypothesis gives the density and its almost-everywhere nonnegativity. -/
theorem integral_symmetrize_of_orderedSmoothDensity {K : ℕ}
    (μ : Measure (Row K)) (p : Fin K → ℝ → ℝ) (hp : ∀ i, ContDiff ℝ ∞ (p i))
    (hi : ∀ i, Integrable (p i)) (hpos : ∀ i x, 0 ≤ p i x)
    (hweight : ∀ᵐ y ∂volume, 0 ≤ orderedSplineWeight p y)
    (hμ : μ.map Subtype.val = (volume.restrict (descendingChamber K)).withDensity
      (fun y => ENNReal.ofReal (orderedSplineWeight p y))) {g : (Fin K → ℝ) → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) :
    (∫ y, g y ∂symmetrizeRowMeasure μ) =
      weakSplineDeterminant (fun i => volume.withDensity (fun x => ENNReal.ofReal (p i x)))
        (vandermondeTest hg hs) := by
  have hm := measurable_orderedSplineWeight p fun i =>
    ((hp i).continuous_iteratedDeriv i.val (by simp)).measurable
  rw [integral_symmetrize_eq_weightedDeterminant μ p hm hweight hμ hg hs]
  exact integral_smoothDensityDeterminant_eq_weakSplineDeterminant p hp hi hpos
    (vandermondeTest hg hs)
    (HasCompactSupport.mul_left (f := descendingVandermonde) hs)

end ISDE.Approximation
