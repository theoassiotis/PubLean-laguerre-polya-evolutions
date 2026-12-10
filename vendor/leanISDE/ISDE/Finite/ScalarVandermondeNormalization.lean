import ISDE.Finite.PositiveAndreief
import ISDE.Finite.ScalarAffineOffsetMoments
import ISDE.Finite.ScalarTransitionDensity
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.Block

/-! The scalar moment integral normalizing the Vandermonde transform in
arXiv:2408.00717v2, §3.1, equation (78). -/

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace ISDE.Finite

open ISDE.Approximation
open InterlacingDiffusions (determinantKernel)
open LaguerreGeneral.Internal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem integrable_pow_mul_pow {A Z : Ω → ℝ}
    (hA : ∀ n : ℕ, Integrable (fun w => A w ^ n) P)
    (hZ : ∀ n : ℕ, Integrable (fun w => Z w ^ n) P) (i j : ℕ) :
    Integrable (fun w => A w ^ i * Z w ^ j) P := by
  have hA₂ : MemLp (fun w => A w ^ i) 2 P :=
    (memLp_two_iff_integrable_sq (hA i).aestronglyMeasurable).mpr
      (by simpa only [pow_mul] using hA (i * 2))
  have hZ₂ : MemLp (fun w => Z w ^ j) 2 P :=
    (memLp_two_iff_integrable_sq (hZ j).aestronglyMeasurable).mpr
      (by simpa only [pow_mul] using hZ (j * 2))
  exact hA₂.integrable_mul hZ₂

section ScalarMoments

variable [IsProbabilityMeasure P]

private noncomputable def scalarMomentSlope (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) (T : ℝ≥0) (w : Ω) : ℝ :=
  scalarAffineExp b (fun t => D.B 0 t w) T

private noncomputable def scalarMomentCoefficient (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) (T : ℝ≥0) (i j : ℕ) : ℝ :=
  (j.choose i : ℝ) * ∫ w, scalarMomentSlope D b T w ^ i *
    (-scalarAffineProcess b 0 (D.B 0) T w) ^ (j - i) ∂P

private theorem scalarAffineNegPow_moments (D : SourceBrownianBasis 1 Ω P)
    (b x : ℝ) (T : ℝ≥0) (j : ℕ) :
    Integrable (fun w => (-scalarAffineProcess b x (D.B 0) T w) ^ j) P ∧
    (∫ w, (-scalarAffineProcess b x (D.B 0) T w) ^ j ∂P) =
      ∑ i ∈ range (j + 1), (-x) ^ i * scalarMomentCoefficient D b T i j := by
  let A := scalarMomentSlope D b T
  let Z := scalarAffineProcess b 0 (D.B 0) T
  let Y := scalarAffineProcess b x (D.B 0) T
  have hA (n : ℕ) : Integrable (fun w => A w ^ n) P := by
    have h := integrable_brownian_exp_nat (D.brownian 0).toIsPreBrownianReal (b - 1 / 2) T n
    apply h.congr
    filter_upwards with w
    change ‖A w‖ ^ n = A w ^ n
    have hpos : 0 ≤ A w := (scalarAffineExp_pos b (fun t => D.B 0 t w) T).le
    rw [Real.norm_of_nonneg hpos]
  have hZ (n : ℕ) : Integrable (fun w => (-Z w) ^ n) P := by
    simp_rw [← neg_one_mul (Z _), mul_pow]
    exact (integrable_scalarAffineOffset_pow D b T n).const_mul ((-1 : ℝ) ^ n)
  let F (i : ℕ) (w : Ω) : ℝ :=
    ((-x) ^ i * (j.choose i : ℝ)) * (A w ^ i * (-Z w) ^ (j - i))
  have hiF (i : ℕ) : Integrable (F i) P :=
    (integrable_pow_mul_pow hA hZ i (j - i)).const_mul ((-x) ^ i * (j.choose i : ℝ))
  have hsum : (fun w => (-Y w) ^ j) =ᵐ[P] fun w => ∑ i ∈ range (j + 1), F i w := by
    filter_upwards [(D.brownian 0).cont] with w hw
    have he : Y w = A w * x + Z w := by
      have h := scalarAffineFlow_sub b (fun r => D.B 0 r w) x 0 T
      rw [← scalarAffineProcess_eq_flow b x (D.B 0) T w hw,
        ← scalarAffineProcess_eq_flow b 0 (D.B 0) T w hw, sub_zero] at h
      exact sub_eq_iff_eq_add.mp h
    change (-Y w) ^ j = ∑ i ∈ range (j + 1), F i w
    rw [he, neg_add, ← mul_neg, add_pow]
    apply sum_congr rfl
    intro i _
    dsimp only [F]
    rw [mul_pow]
    ring
  refine ⟨(integrable_finsetSum _ (fun i _ => hiF i)).congr hsum.symm, ?_⟩
  rw [integral_congr_ae hsum, integral_finsetSum _ (fun i _ => hiF i)]
  apply sum_congr rfl
  intro i _
  change (∫ w, ((-x) ^ i * (j.choose i : ℝ)) * (A w ^ i * (-Z w) ^ (j - i)) ∂P) = _
  rw [integral_const_mul]
  unfold scalarMomentCoefficient
  ring

omit [IsProbabilityMeasure P] in
private theorem scalarMomentCoefficient_diag (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (N : ℕ) (T : ℝ≥0) (j : ℕ) :
    scalarMomentCoefficient D (1 - η / 2 - (N : ℝ)) T j j =
      Real.exp (monomialRate η N j * (T : ℝ)) := by
  let b : ℝ := 1 - η / 2 - (N : ℝ)
  let A := scalarMomentSlope D b T
  calc
    _ = ∫ w, ‖A w‖ ^ j ∂P := by
      simp only [scalarMomentCoefficient, Nat.choose_self, Nat.cast_one, one_mul,
        Nat.sub_self, pow_zero, mul_one]
      apply integral_congr_ae
      filter_upwards with w
      change A w ^ j = ‖A w‖ ^ j
      have hpos : 0 ≤ A w := (scalarAffineExp_pos b (fun t => D.B 0 t w) T).le
      rw [Real.norm_of_nonneg hpos]
    _ = Real.exp ((j : ℝ) * (b - 1 / 2) * (T : ℝ) + (T : ℝ) * (j : ℝ) ^ 2 / 2) :=
      integral_brownian_exp_nat (D.brownian 0).toIsPreBrownianReal (b - 1 / 2) T j
    _ = _ := by
      congr 1
      dsimp only [b, monomialRate]
      ring

/-- A signed polynomial moment of the positive scalar density agrees with
the corresponding moment of its actual affine endpoint. -/
theorem scalarAffineTransitionDensity_negPow_moment (D : SourceBrownianBasis 1 Ω P) (b : ℝ)
    (T : ℝ≥0) (hT : 0 < T) (x : ℝ≥0) (j : ℕ) :
    IntegrableOn (fun z => scalarAffineTransitionDensity D b T hT x z * (-z) ^ j) (Ioi 0) ∧
    (∫ z in Ioi (0 : ℝ), scalarAffineTransitionDensity D b T hT x z * (-z) ^ j) =
      ∫ w, (-scalarAffineProcess b (x : ℝ) (D.B 0) T w) ^ j ∂P := by
  let K := scalarAffineTransitionKernel D b T (x : ℝ)
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let p := scalarAffineTransitionDensity D b T hT x
  let q : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (p z)
  let f : ℝ → ℝ := fun z => (-z) ^ j
  have hK : K = ν.withDensity q := by
    have he : K.restrict (Ioi 0) = K := Measure.restrict_eq_self_of_ae_mem
      (ae_pos_scalarAffineTransitionKernel D b x.coe_nonneg hT)
    rw [← he]
    change (scalarAffineTransitionKernel D b T (x : ℝ)).restrict (Ioi 0) = _
    rw [scalarAffineTransitionKernel_eq_withDensity D b T hT x, restrict_withDensity measurableSet_Ioi]
  have hp : Measurable p := (measurable_scalarAffineTransitionDensity D b T hT).comp
    (measurable_const.prodMk measurable_id)
  have hq : Measurable q := hp.ennreal_ofReal
  have hqfinite : ∀ᵐ z ∂ν, q z < ∞ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hqreal (z : ℝ) : (q z).toReal = p z :=
    ENNReal.toReal_ofReal (scalarAffineTransitionDensity_nonneg D b T hT x z)
  have hf : Measurable f := by
    unfold f
    fun_prop
  have hXm : AEMeasurable (scalarAffineProcess b (x : ℝ) (D.B 0) T) P :=
    ((stronglyAdapted_scalarAffineProcess b (x : ℝ) (D.adapted 0) T).mono
      (D.filtration.le T)).measurable.aemeasurable
  have hint : Integrable f K := by
    change Integrable f (scalarAffineTransitionKernel D b T (x : ℝ))
    rw [scalarAffineTransitionKernel_apply]
    exact (integrable_map_measure hf.aestronglyMeasurable hXm).mpr
      (scalarAffineNegPow_moments D b (x : ℝ) T j).1
  rw [hK] at hint
  refine ⟨?_, ?_⟩
  · change Integrable (fun z => p z * f z) ν
    simpa only [hqreal, smul_eq_mul] using
      (integrable_withDensity_iff_integrable_smul' hq hqfinite).mp hint
  calc
    _ = ∫ z, f z ∂ν.withDensity q := by
      symm
      change (∫ z, f z ∂ν.withDensity q) = ∫ z, p z * f z ∂ν
      simpa only [hqreal, smul_eq_mul] using integral_withDensity_eq_integral_toReal_smul hq hqfinite f
    _ = ∫ z, f z ∂K := by rw [hK]
    _ = _ := by
      change (∫ z, f z ∂scalarAffineTransitionKernel D b T (x : ℝ)) = _
      rw [scalarAffineTransitionKernel_apply]
      exact integral_map hXm hf.aestronglyMeasurable

private theorem det_scalarAffineMomentMatrix (D : SourceBrownianBasis 1 Ω P) (η : ℝ)
    (N : ℕ) (T : ℝ≥0) (x : Fin N → ℝ) :
    (Matrix.of (fun i j : Fin N =>
      ∫ w, (-scalarAffineProcess (1 - η / 2 - (N : ℝ)) (x i) (D.B 0) T w) ^ j.val ∂P)).det =
      Real.exp (vandermondeEigenvalue η N * (T : ℝ)) * descendingVandermonde x := by
  let b : ℝ := 1 - η / 2 - (N : ℝ)
  let C : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j => scalarMomentCoefficient D b T i.val j.val
  have hC : C.IsUpperTriangular := by
    intro i j hji
    have hlt : j.val < i.val := hji
    simp only [C, Matrix.of_apply, scalarMomentCoefficient, Nat.choose_eq_zero_of_lt hlt,
      Nat.cast_zero, zero_mul]
  have hMatrix :
      Matrix.of (fun i j : Fin N =>
        ∫ w, (-scalarAffineProcess b (x i) (D.B 0) T w) ^ j.val ∂P) =
      Matrix.vandermonde (fun i => -x i) * C := by
    ext i j
    rw [Matrix.of_apply, Matrix.mul_apply, (scalarAffineNegPow_moments D b (x i) T j.val).2]
    simp only [Matrix.vandermonde, Matrix.of_apply, C]
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (-x i) ^ k * scalarMomentCoefficient D b T k j.val)]
    apply sum_subset (range_mono (Nat.succ_le_of_lt j.isLt))
    intro k _ hk
    have hjk : j.val < k := by
      simp only [Finset.mem_range, not_lt] at hk
      omega
    simp [scalarMomentCoefficient, Nat.choose_eq_zero_of_lt hjk]
  change (Matrix.of (fun i j : Fin N =>
    ∫ w, (-scalarAffineProcess b (x i) (D.B 0) T w) ^ j.val ∂P)).det = _
  rw [hMatrix, Matrix.det_mul, Matrix.det_of_isUpperTriangular hC, ← descendingVandermonde]
  simp only [C, Matrix.of_apply, b, scalarMomentCoefficient_diag, ← Real.exp_sum,
    ← Finset.sum_mul, sum_monomialRate_fin]
  exact mul_comm _ _

/-- Both integrability and the exact mass factor for the Vandermonde-weighted
scalar transition determinant in (78). -/
theorem scalarAffineVandermondeNormalization (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (N : ℕ) (T : ℝ≥0) (hT : 0 < T) (x : Fin N → ℝ) (hx : ∀ i, 0 ≤ x i) :
    let p (a z : ℝ) := scalarAffineTransitionDensity D (1 - η / 2 - (N : ℝ)) T hT a.toNNReal z
    Integrable (fun y => determinantKernel p x y * descendingVandermonde y) (positiveChamberLebesgue N) ∧
    (∫ y, determinantKernel p x y * descendingVandermonde y ∂positiveChamberLebesgue N) =
      Real.exp (vandermondeEigenvalue η N * (T : ℝ)) * descendingVandermonde x := by
  let b : ℝ := 1 - η / 2 - (N : ℝ)
  let p (a z : ℝ) := scalarAffineTransitionDensity D b T hT a.toNNReal z
  let f (i : Fin N) (z : ℝ) := p (x i) z
  let g (j : Fin N) (z : ℝ) := (-z) ^ j.val
  have hfg (i j : Fin N) : Integrable (fun z => f i z * g j z) (volume.restrict (Ioi (0 : ℝ))) :=
    (scalarAffineTransitionDensity_negPow_moment D b T hT (x i).toNNReal j.val).1
  have hΔ (y : Fin N → ℝ) : (Matrix.of (fun i j => g i (y j))).det = descendingVandermonde y := by
    rw [← Matrix.det_transpose]
    rfl
  change Integrable (fun y => determinantKernel p x y * descendingVandermonde y)
      (positiveChamberLebesgue N) ∧
    (∫ y, determinantKernel p x y * descendingVandermonde y ∂positiveChamberLebesgue N) = _
  refine ⟨?_, ?_⟩
  · simpa only [determinantKernel, ← hΔ] using integrable_positiveAndreief f g hfg
  calc
    _ = (Matrix.of (fun i j => ∫ z in Ioi (0 : ℝ), f i z * g j z)).det := by
      simpa only [determinantKernel, hΔ] using integral_positiveAndreief f g hfg
    _ = (Matrix.of (fun i j : Fin N =>
        ∫ w, (-scalarAffineProcess b (x i) (D.B 0) T w) ^ j.val ∂P)).det := by
      congr 1
      ext i j
      simp only [Matrix.of_apply, f, g, p,
        (scalarAffineTransitionDensity_negPow_moment D b T hT (x i).toNNReal j.val).2,
        Real.coe_toNNReal _ (hx i)]
    _ = _ := det_scalarAffineMomentMatrix D η N T x

/-- The exact mass factor in (78) for the paper's scalar transition density. -/
theorem integral_scalarAffineDeterminant_mul_descendingVandermonde (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (N : ℕ) (T : ℝ≥0) (hT : 0 < T) (x : Fin N → ℝ) (hx : ∀ i, 0 ≤ x i) :
    let p (a z : ℝ) := scalarAffineTransitionDensity D (1 - η / 2 - (N : ℝ)) T hT a.toNNReal z
    (∫ y, determinantKernel p x y * descendingVandermonde y ∂positiveChamberLebesgue N) =
      Real.exp (vandermondeEigenvalue η N * (T : ℝ)) * descendingVandermonde x :=
  (scalarAffineVandermondeNormalization D η N T hT x hx).2

/-- The density expression printed in (78) integrates to one for a strictly
ordered nonnegative start. -/
theorem integral_scalarAffineVandermondeTransform_eq_one (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (N : ℕ) (T : ℝ≥0) (hT : 0 < T) (x : Fin N → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hxStrict : StrictAnti x) :
    let p (a z : ℝ) := scalarAffineTransitionDensity D (1 - η / 2 - (N : ℝ)) T hT a.toNNReal z
    (∫ y, Real.exp (-vandermondeEigenvalue η N * (T : ℝ)) *
      (descendingVandermonde y / descendingVandermonde x) * determinantKernel p x y
      ∂positiveChamberLebesgue N) = 1 := by
  let p (a z : ℝ) := scalarAffineTransitionDensity D (1 - η / 2 - (N : ℝ)) T hT a.toNNReal z
  let rate := vandermondeEigenvalue η N
  have hne : descendingVandermonde x ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr (neg_injective.comp hxStrict.injective)
  have he (y : Fin N → ℝ) :
      Real.exp (-rate * (T : ℝ)) * (descendingVandermonde y / descendingVandermonde x) *
          determinantKernel p x y =
        (Real.exp (-rate * (T : ℝ)) / descendingVandermonde x) *
          (determinantKernel p x y * descendingVandermonde y) := by
    simp only [div_eq_mul_inv]
    ring
  have hm : (∫ y, determinantKernel p x y * descendingVandermonde y ∂positiveChamberLebesgue N) =
      Real.exp (rate * (T : ℝ)) * descendingVandermonde x :=
    integral_scalarAffineDeterminant_mul_descendingVandermonde D η N T hT x hx
  change (∫ y, Real.exp (-rate * (T : ℝ)) *
    (descendingVandermonde y / descendingVandermonde x) * determinantKernel p x y
      ∂positiveChamberLebesgue N) = 1
  simp_rw [he]
  rw [integral_const_mul, hm]
  calc
    _ = Real.exp (-rate * (T : ℝ)) * Real.exp (rate * (T : ℝ)) := by
      field_simp [hne]
    _ = 1 := by
      rw [← Real.exp_add, show -rate * (T : ℝ) + rate * (T : ℝ) = 0 by ring, Real.exp_zero]

end ScalarMoments

end ISDE.Finite
