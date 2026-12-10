import ISDE.Intertwiners.HaarGaussianGamma
import ISDE.Intertwiners.PositiveChart
import OrbitalBeta.Foundations.GammaMoments
import Mathlib.Probability.Independence.InfinitePi

/-! The Gaussian rank-one model for the positive orbital boundary in
(42)–(43) of arXiv:2408.00717v2. The scalar normalization agrees with
`OV.RankOneModel.standardComplexGaussian` in the bundled `OV` library. For the positive boundary the
series converges absolutely, and the remaining mass is a scalar diagonal. 
-/

open Matrix MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace ISDE

open OV.MatrixModel OrbitalBeta.Foundations

/-- The complex Gaussian with mean zero and independent real and imaginary
parts of variance one half. -/
noncomputable def positiveStandardComplexGaussian : Measure ℂ :=
  (stdGaussian ℂ).map (fun z : ℂ => (Real.sqrt 2)⁻¹ • z)

instance positiveStandardComplexGaussian_isProbabilityMeasure :
    IsProbabilityMeasure positiveStandardComplexGaussian := by
  unfold positiveStandardComplexGaussian
  infer_instance

private theorem inv_sqrt_two_sq : (Real.sqrt 2)⁻¹ ^ 2 = (2 : ℝ)⁻¹ := by
  rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem positiveStandardComplexGaussian_map_realImag :
    positiveStandardComplexGaussian.map Complex.measurableEquivRealProd =
      (gaussianReal 0 (1/2)).prod (gaussianReal 0 (1/2)) := by
  rw [positiveStandardComplexGaussian, stdGaussian_complex_eq_prod,
    Measure.map_map Complex.measurableEquivRealProd.measurable (by fun_prop),
    Measure.map_map (Complex.measurableEquivRealProd.measurable.comp (by fun_prop))
      Complex.measurableEquivRealProd.symm.measurable]
  have h : (Complex.measurableEquivRealProd ∘ (fun z : ℂ => (Real.sqrt 2)⁻¹ • z)) ∘
      Complex.measurableEquivRealProd.symm =
      Prod.map ((Real.sqrt 2)⁻¹ * ·) ((Real.sqrt 2)⁻¹ * ·) := by
    funext p
    have hs : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
      field_simp [show Real.sqrt 2 ≠ 0 by positivity]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ext <;> simp [Complex.measurableEquivRealProd, Complex.equivRealProdCLM_symm_apply, hs]
  rw [h, ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
  have hvar : NNReal.mk ((Real.sqrt 2)⁻¹ ^ 2) (sq_nonneg _) = (1/2 : ℝ≥0) := by
    ext
    rw [NNReal.coe_mk, inv_sqrt_two_sq]
    norm_num
  rw [gaussianReal_map_const_mul, hvar]
  simp

theorem positiveStandardComplexGaussian_map_sq :
    positiveStandardComplexGaussian.map (fun z => ‖z‖ ^ 2) = gammaMeasure 1 1 := by
  rw [positiveStandardComplexGaussian, Measure.map_map (by fun_prop) (by fun_prop),
    ← stdGaussian_complex_halfSquared_gamma]
  congr 1
  funext z
  change ‖(Real.sqrt 2)⁻¹ • z‖ ^ 2 = ‖z‖ ^ 2 / 2
  rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    inv_sqrt_two_sq]
  ring

/-- All the coordinates of all the columns are independently Gaussian. -/
noncomputable def positiveGaussianArrayLaw (ι : Type*) : Measure (ℕ → ι → ℂ) :=
  Measure.infinitePi (fun _ : ℕ =>
    Measure.infinitePi (fun _ : ι => positiveStandardComplexGaussian))

instance positiveGaussianArrayLaw_isProbabilityMeasure (ι : Type*) :
    IsProbabilityMeasure (positiveGaussianArrayLaw ι) := by
  unfold positiveGaussianArrayLaw
  infer_instance

theorem measurable_positiveGaussianEntry {ι : Type*} (m : ℕ) (i : ι) :
    Measurable (fun ξ : ℕ → ι → ℂ => ξ m i) :=
  (measurable_pi_apply i).comp (measurable_pi_apply m)

theorem positiveGaussianArrayLaw_map_eval {ι : Type*} (m : ℕ) (i : ι) :
    (positiveGaussianArrayLaw ι).map (fun ξ => ξ m i) = positiveStandardComplexGaussian := by
  unfold positiveGaussianArrayLaw
  change Measure.map ((fun v : ι → ℂ => v i) ∘ (fun ξ : ℕ → ι → ℂ => ξ m)) _ = _
  rw [← Measure.map_map (measurable_pi_apply i) (measurable_pi_apply m),
    Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]

/-- The row-wise product factorization is obtained by transposing the
underlying product on pairs of indices. -/
theorem positiveGaussianArrayLaw_map_transpose (ι : Type*) :
    (positiveGaussianArrayLaw ι).map (fun ξ i m => ξ m i) =
      Measure.infinitePi (fun _ : ι =>
        Measure.infinitePi (fun _ : ℕ => positiveStandardComplexGaussian)) := by
  unfold positiveGaussianArrayLaw
  rw [← Measure.infinitePi_map_curry (fun (_ : ℕ) (_ : ι) => positiveStandardComplexGaussian),
    ← Measure.infinitePi_map_curry (fun (_ : ι) (_ : ℕ) => positiveStandardComplexGaussian)]
  have hm : Measurable (fun (ξ : (ℕ × ι) → ℂ) (p : ι × ℕ) => ξ p.swap) :=
    Measurable.of_eval fun p => measurable_pi_apply p.swap
  have ht : Measurable (fun (ξ : ℕ → ι → ℂ) (i : ι) (m : ℕ) => ξ m i) :=
    Measurable.of_eval fun i => Measurable.of_eval fun m => measurable_positiveGaussianEntry m i
  rw [Measure.map_map ht (MeasurableEquiv.curry ℕ ι ℂ).measurable]
  have hswap : (Measure.infinitePi (fun _ : ℕ × ι => positiveStandardComplexGaussian)).map
      (fun ξ (p : ι × ℕ) => ξ p.swap) =
      Measure.infinitePi (fun _ : ι × ℕ => positiveStandardComplexGaussian) :=
    Measure.map_infinitePi_infinitePi_of_inj (Equiv.prodComm ι ℕ).injective
  rw [← hswap, Measure.map_map (MeasurableEquiv.curry ι ℕ ℂ).measurable hm]
  rfl

theorem positiveGaussianArrayLaw_map_firstCoordinates (N : ℕ) :
    (positiveGaussianArrayLaw ℕ).map
      (fun ξ m (i : Fin N) => ξ m i.val) = positiveGaussianArrayLaw (Fin N) := by
  unfold positiveGaussianArrayLaw
  rw [Measure.infinitePi_map_pi _ (fun _ =>
    Measurable.of_eval fun i => measurable_pi_apply (i : Fin N).val)]
  simp_rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective]

/-- The enhanced trace that is absent from the summable particle sequence. -/
noncomputable def positivePureResidualMass (w : OmegaPlus) : ℝ :=
  (gamma w : ℝ) - mass (particles w)

theorem positivePureResidualMass_nonneg (w : OmegaPlus) :
    0 ≤ positivePureResidualMass w := sub_nonneg.mpr (mass_le_gamma w)

noncomputable def positivePureRankOneTerm {ι : Type*} (w : OmegaPlus)
    (ξ : ℕ → ι → ℂ) (m : ℕ) (i j : ι) : ℂ :=
  ((particles w).val m : ℂ) * (ξ m i * star (ξ m j))

private theorem positivePureRankOneTerm_star {ι : Type*} (w : OmegaPlus)
    (ξ : ℕ → ι → ℂ) (m : ℕ) (i j : ι) :
    star (positivePureRankOneTerm w ξ m i j) = positivePureRankOneTerm w ξ m j i := by
  simp [positivePureRankOneTerm, star_mul, mul_comm]

/-- The literal matrix expression is defined on any of the coordinate sets.
Its entries share one absolute-convergence event under the Gaussian law. -/
noncomputable def positivePureMatrixEntries {ι : Type*} [DecidableEq ι]
    (w : OmegaPlus) (ξ : ℕ → ι → ℂ) : Matrix ι ι ℂ :=
  fun i j => (if i = j then (positivePureResidualMass w : ℂ) else 0) +
    ∑' m, positivePureRankOneTerm w ξ m i j

theorem positivePureMatrixEntries_isHermitian {ι : Type*} [DecidableEq ι]
    (w : OmegaPlus) (ξ : ℕ → ι → ℂ) :
    (positivePureMatrixEntries w ξ).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  unfold positivePureMatrixEntries
  rw [star_add, tsum_star]
  simp only [positivePureRankOneTerm_star]
  congr 1
  by_cases hij : i = j
  · subst j
    simp
  · simp [hij, Ne.symm hij]

theorem measurable_positivePureMatrixEntries {ι : Type*} [DecidableEq ι] [Countable ι]
    (w : OmegaPlus) : Measurable (positivePureMatrixEntries (ι := ι) w) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  change Measurable (fun ξ => (if i = j then (positivePureResidualMass w : ℂ) else 0) +
    ∑' m, positivePureRankOneTerm w ξ m i j)
  apply measurable_const.add
  apply StronglyMeasurable.measurable
  refine StronglyMeasurable.tsum fun m => ?_
  exact (measurable_const.mul ((measurable_positiveGaussianEntry m i).mul
    ((continuous_star : Continuous (star : ℂ → ℂ)).measurable.comp
      (measurable_positiveGaussianEntry m j)))).stronglyMeasurable

noncomputable def positivePureMatrix (w : OmegaPlus) (ξ : ℕ → ℕ → ℂ) : InfiniteHermitian :=
  ⟨positivePureMatrixEntries w ξ, positivePureMatrixEntries_isHermitian w ξ⟩

theorem measurable_positivePureMatrix (w : OmegaPlus) : Measurable (positivePureMatrix w) :=
  (measurable_positivePureMatrixEntries w).subtype_mk

noncomputable def positivePureFiniteMatrix {N : ℕ} (w : OmegaPlus)
    (ξ : ℕ → Fin N → ℂ) : Hermitian N :=
  ⟨positivePureMatrixEntries w ξ, positivePureMatrixEntries_isHermitian w ξ⟩

theorem measurable_positivePureFiniteMatrix (N : ℕ) (w : OmegaPlus) :
    Measurable (positivePureFiniteMatrix (N := N) w) :=
  (measurable_positivePureMatrixEntries w).subtype_mk

theorem corner_positivePureMatrix (N : ℕ) (w : OmegaPlus) (ξ : ℕ → ℕ → ℂ) :
    corner N (positivePureMatrix w ξ) =
      positivePureFiniteMatrix w (fun m (i : Fin N) => ξ m i.val) := by
  apply Subtype.ext
  ext i j
  change ((if i.val = j.val then (positivePureResidualMass w : ℂ) else 0) + _) =
    ((if i = j then (positivePureResidualMass w : ℂ) else 0) + _)
  simp only [Fin.val_inj]
  rfl

/-- The law of the infinite matrix made from the iid Gaussian array. -/
noncomputable def positivePureMatrixLaw (w : OmegaPlus) : Measure InfiniteHermitian :=
  (positiveGaussianArrayLaw ℕ).map (positivePureMatrix w)

noncomputable def positivePureFiniteMatrixLaw (N : ℕ) (w : OmegaPlus) : Measure (Hermitian N) :=
  (positiveGaussianArrayLaw (Fin N)).map (positivePureFiniteMatrix w)

instance positivePureMatrixLaw_isProbabilityMeasure (w : OmegaPlus) :
    IsProbabilityMeasure (positivePureMatrixLaw w) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_positivePureMatrix w).aemeasurable).2 inferInstance

instance positivePureFiniteMatrixLaw_isProbabilityMeasure (N : ℕ) (w : OmegaPlus) :
    IsProbabilityMeasure (positivePureFiniteMatrixLaw N w) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_positivePureFiniteMatrix N w).aemeasurable).2 inferInstance

theorem positivePureMatrixLaw_map_corner (N : ℕ) (w : OmegaPlus) :
    (positivePureMatrixLaw w).map (corner N) = positivePureFiniteMatrixLaw N w := by
  rw [positivePureMatrixLaw, positivePureFiniteMatrixLaw,
    Measure.map_map (measurable_corner N) (measurable_positivePureMatrix w)]
  have hm : Measurable (fun (ξ : ℕ → ℕ → ℂ) m (i : Fin N) => ξ m i.val) :=
    Measurable.of_eval fun m => Measurable.of_eval fun i => measurable_positiveGaussianEntry m i.val
  rw [← positiveGaussianArrayLaw_map_firstCoordinates N,
    Measure.map_map (measurable_positivePureFiniteMatrix N w) hm]
  congr 1
  funext ξ
  exact corner_positivePureMatrix N w ξ

end ISDE
