import ISDE.Intertwiners.HuaPickrellFiniteCorrelations
import ISDE.Intertwiners.HuaPickrellGaussianRemainder
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Qiu's comparison with the real parameter in arXiv:1410.1167, §2.2.4.
The Cayley transform gives the scalar tilt `exp (2 * s.im * arctan x)`.
We use the equivalent Christoffel comparison on the real line, expressing
the squared norm of evaluation in the finite polynomial span through its
Gram matrix. -/

open Filter Finset MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace ISDE

noncomputable section

open Approximation CauchyMoments OrbitalBeta.Draft
open MatrixBougerol MatrixBougerol.ChamberDensity MatrixBougerol.HuaPickrellOrdered

private def featureGram {N : ℕ} (F : Fin N → ℝ → ℝ) (w : ℝ → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of (fun i j => ∫ x, w x * (F i x * F j x))

private theorem weighted_feature_sq_expansion {N : ℕ}
    (F : Fin N → ℝ → ℝ) (w : ℝ → ℝ) (v : Fin N → ℝ) (x : ℝ) :
    w x * (∑ i, v i * F i x) ^ 2 =
      ∑ i, ∑ j, (v i * v j) * (w x * (F i x * F j x)) := by
  rw [pow_two, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem integrable_weighted_feature_sq {N : ℕ}
    (F : Fin N → ℝ → ℝ) (w : ℝ → ℝ) (v : Fin N → ℝ)
    (hint : ∀ i j, Integrable (fun x => w x * (F i x * F j x))) :
    Integrable (fun x => w x * (∑ i, v i * F i x) ^ 2) := by
  simp_rw [weighted_feature_sq_expansion]
  exact integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => (hint i j).const_mul _

private theorem featureGram_dotProduct {N : ℕ}
    (F : Fin N → ℝ → ℝ) (w : ℝ → ℝ) (v : Fin N → ℝ)
    (hint : ∀ i j, Integrable (fun x => w x * (F i x * F j x))) :
    v ⬝ᵥ (featureGram F w *ᵥ v) = ∫ x, w x * (∑ i, v i * F i x) ^ 2 := by
  simp_rw [weighted_feature_sq_expansion]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
    (hint i j).const_mul _)]
  simp_rw [integral_finsetSum _ (fun j _ => (hint _ j).const_mul _), integral_const_mul]
  simp only [dotProduct, mulVec, featureGram, of_apply, Finset.mul_sum]
  congr 1
  funext i
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem featureGram_one {N : ℕ} (F : Fin N → ℝ → ℝ)
    (hF : ∀ i j, (∫ x, F i x * F j x) = if i = j then 1 else 0) :
    featureGram F (fun _ => 1) = 1 := by
  ext i j
  simp [featureGram, hF, Matrix.one_apply]

private theorem featureGram_lower_bound {N : ℕ} (F : Fin N → ℝ → ℝ)
    (hF : ∀ i j, Integrable (fun x => F i x * F j x))
    (hOrtho : ∀ i j, (∫ x, F i x * F j x) = if i = j then 1 else 0)
    (w : ℝ → ℝ) (hw : Measurable w) (L U : ℝ)
    (hL : 0 < L) (hlower : ∀ x, L ≤ w x) (hupper : ∀ x, w x ≤ U)
    (v : Fin N → ℝ) :
    L * (v ⬝ᵥ v) ≤ v ⬝ᵥ (featureGram F w *ᵥ v) := by
  have h1 (i j : Fin N) : Integrable (fun x => (1 : ℝ) * (F i x * F j x)) := by
    simpa only [one_mul] using hF i j
  have hint (i j : Fin N) : Integrable (fun x => w x * (F i x * F j x)) :=
    (hF i j).bdd_mul hw.aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (hL.trans_le (hlower x))]
        exact hupper x)
  have hv : Integrable (fun x => (∑ i, v i * F i x) ^ 2) := by
    simpa only [one_mul] using integrable_weighted_feature_sq F (fun _ => 1) v h1
  have hbase : v ⬝ᵥ v = ∫ x, (∑ i, v i * F i x) ^ 2 := by
    simpa only [featureGram_one F hOrtho, one_mulVec, one_mul] using
      featureGram_dotProduct F (fun _ => 1) v h1
  rw [hbase, featureGram_dotProduct F w v hint, ← integral_const_mul]
  exact integral_mono (hv.const_mul L) (integrable_weighted_feature_sq F w v hint)
    (fun x => mul_le_mul_of_nonneg_right (hlower x) (sq_nonneg _))

private theorem featureGram_isHermitian {N : ℕ} (F : Fin N → ℝ → ℝ) (w : ℝ → ℝ) :
    (featureGram F w).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, featureGram, of_apply]
  simp_rw [mul_comm (F j _) (F i _)]

private theorem featureGram_posDef {N : ℕ} (F : Fin N → ℝ → ℝ) (w : ℝ → ℝ) (L : ℝ)
    (hL : 0 < L) (hle : ∀ v, L * (v ⬝ᵥ v) ≤ v ⬝ᵥ (featureGram F w *ᵥ v)) :
    (featureGram F w).PosDef := by
  refine posDef_iff_dotProduct_mulVec.mpr ⟨featureGram_isHermitian F w, fun v hv => ?_⟩
  have hpos : 0 < v ⬝ᵥ v := by
    have hnonneg : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))
    exact lt_of_le_of_ne hnonneg (Ne.symm fun h => hv (dotProduct_self_eq_zero.mp h))
  simpa only [star_trivial] using (mul_pos hL hpos).trans_le (hle v)

/-- The finite-dimensional Christoffel comparison in an orthonormal
reference basis. A lower bound on the weighted squared norm controls
the squared norm of evaluation for the new weight. -/
private theorem inverse_gram_dotProduct_le {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.PosDef) {L : ℝ} (hL : 0 < L)
    (hle : ∀ v, L * (v ⬝ᵥ v) ≤ v ⬝ᵥ (G *ᵥ v))
    (v : Fin N → ℝ) :
    v ⬝ᵥ (G⁻¹ *ᵥ v) ≤ L⁻¹ * (v ⬝ᵥ v) := by
  let c := G⁻¹ *ᵥ v
  have hc : G *ᵥ c = v := by
    rw [show c = G⁻¹ *ᵥ v from rfl, mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hG.det_pos.ne'), one_mulVec]
  have hbase : L * (c ⬝ᵥ c) ≤ c ⬝ᵥ v := by simpa only [hc] using hle c
  have hsq : 0 ≤ L ^ 2 * (c ⬝ᵥ c) - 2 * L * (c ⬝ᵥ v) + v ⬝ᵥ v := by
    have heq :
        (∑ i, (L * c i - v i) ^ 2) =
          L ^ 2 * (c ⬝ᵥ c) - 2 * L * (c ⬝ᵥ v) + v ⬝ᵥ v := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [← heq]
    exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left hbase hL.le
  change v ⬝ᵥ c ≤ _
  rw [dotProduct_comm v c, inv_mul_eq_div]
  apply (le_div_iff₀ hL).2
  nlinarith

private theorem integral_sum_of_product_det {N : ℕ} (μ : Measure (Fin N → ℝ))
    [IsFiniteMeasure μ] (g : ℝ → ℝ) (hg : Measurable g) (D : ℝ) (hD : ∀ x, ‖g x‖ ≤ D)
    (A : Matrix (Fin N) (Fin N) ℝ)
    (hdet : ∀ t : ℝ, (∫ x : Fin N → ℝ, (∏ i, (1 + t * g (x i))) ∂μ) = (1 + t • A).det) :
    (∫ x : Fin N → ℝ, (∑ i, g (x i)) ∂μ) = A.trace := by
  classical
  let p : Polynomial ℝ := ∑ S ∈ (Finset.univ : Finset (Fin N)).powerset,
    Polynomial.monomial S.card (∫ x : Fin N → ℝ, (∏ i ∈ S, g (x i)) ∂μ)
  have hint (S : Finset (Fin N)) :
      Integrable (fun x : Fin N → ℝ => ∏ i ∈ S, g (x i)) μ := by
    apply Integrable.of_bound ((Finset.measurable_fun_prod S
      (fun i _ => hg.comp (measurable_pi_apply i))).aestronglyMeasurable) (D ^ S.card)
    refine Eventually.of_forall fun x => ?_
    simp only [Real.norm_eq_abs, Finset.abs_prod]
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hD (x i))
  have hp : p = Matrix.det ((1 : Matrix (Fin N) (Fin N) (Polynomial ℝ)) +
      (Polynomial.X : Polynomial ℝ) • A.map Polynomial.C) := by
    apply Polynomial.funext
    intro t
    rw [eval_det_one_add_X_smul, ← hdet]
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
    have hprod (x : Fin N → ℝ) : (∏ i, (1 + t * g (x i))) =
        ∑ S ∈ (Finset.univ : Finset (Fin N)).powerset, (∏ i ∈ S, g (x i)) * t ^ S.card := by
      calc
        _ = ∏ i : Fin N, (t * g (x i) + 1) :=
          Finset.prod_congr rfl (fun i _ => add_comm _ _)
        _ = _ := by
          rw [Finset.prod_add]
          simp only [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const]
          exact Finset.sum_congr rfl (fun S _ => mul_comm _ _)
    simp_rw [hprod]
    rw [integral_finsetSum _ (fun S _ => (hint S).mul_const _)]
    simp_rw [integral_mul_const]
  have hc := congrArg (fun q : Polynomial ℝ => q.coeff 1) hp
  rw [Matrix.coeff_det_one_add_X_smul_one] at hc
  rw [← hc, integral_finsetSum _ (fun i _ => by simpa using hint {i})]
  simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, ← Finset.sum_filter]
  rw [← Finset.powersetCard_eq_filter, Finset.powersetCard_one, Finset.sum_map]
  simp

private theorem featureGram_one_add_mul {N : ℕ} (F : Fin N → ℝ → ℝ)
    (w g : ℝ → ℝ) (t : ℝ)
    (hbase : ∀ i j, Integrable (fun x => w x * (F i x * F j x)))
    (hmark : ∀ i j, Integrable (fun x => (w x * g x) * (F i x * F j x))) :
    featureGram F (fun x => w x * (1 + t * g x)) =
      featureGram F w + t • featureGram F (fun x => w x * g x) := by
  ext i j
  simp only [featureGram, of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hpoint (x : ℝ) : w x * (1 + t * g x) * (F i x * F j x) =
      w x * (F i x * F j x) + t * ((w x * g x) * (F i x * F j x)) := by ring
  simp_rw [hpoint]
  rw [integral_add (hbase i j) ((hmark i j).const_mul t), integral_const_mul]

private theorem det_add_smul {N : ℕ} (G H : Matrix (Fin N) (Fin N) ℝ) (hG : G.PosDef)
    (t : ℝ) : (G + t • H).det = G.det * (1 + t • (G⁻¹ * H)).det := by
  rw [← Matrix.det_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hG.det_pos.ne'), Matrix.one_mul]

private theorem weighted_feature_quadratic_expansion {N : ℕ} (F : Fin N → ℝ → ℝ)
    (w : ℝ → ℝ) (A : Matrix (Fin N) (Fin N) ℝ) (x : ℝ) :
    w x * ((fun i => F i x) ⬝ᵥ (A *ᵥ fun i => F i x)) =
      ∑ i, ∑ j, A i j * (w x * (F j x * F i x)) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem trace_mul_featureGram {N : ℕ} (F : Fin N → ℝ → ℝ)
    (w : ℝ → ℝ) (A : Matrix (Fin N) (Fin N) ℝ)
    (hint : ∀ i j, Integrable (fun x => w x * (F i x * F j x))) :
    (A * featureGram F w).trace =
      ∫ x, w x * ((fun i => F i x) ⬝ᵥ (A *ᵥ fun i => F i x)) := by
  simp_rw [weighted_feature_quadratic_expansion]
  have hi (i : Fin N) : Integrable (fun x => ∑ j, A i j * (w x * (F j x * F i x))) :=
    integrable_finsetSum _ (fun j _ => (hint j i).const_mul (A i j))
  rw [integral_finsetSum _ (fun i _ => hi i)]
  change (∑ i, ∑ j, A i j * ∫ x, w x * (F j x * F i x)) = _
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => (hint j i).const_mul (A i j))]
  simp_rw [integral_const_mul]

/-- The ratio of the complex and real Cayley-real-line weights. -/
private def huaPickrellCayleyTilt (s : ℂ) (x : ℝ) : ℝ :=
  Real.exp (2 * s.im * Real.arctan x)

private theorem measurable_huaPickrellCayleyTilt (s : ℂ) : Measurable (huaPickrellCayleyTilt s) := by
  unfold huaPickrellCayleyTilt
  exact (Real.continuous_exp.comp (continuous_const.mul Real.continuous_arctan)).measurable

private theorem huaPickrellCayleyTilt_bounds (s : ℂ) (x : ℝ) :
    Real.exp (-(Real.pi * |s.im|)) ≤ huaPickrellCayleyTilt s x ∧
      huaPickrellCayleyTilt s x ≤ Real.exp (Real.pi * |s.im|) := by
  have hx : |Real.arctan x| ≤ Real.pi / 2 :=
    abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan x).le, (Real.arctan_lt_pi_div_two x).le⟩
  have hb : |2 * s.im * Real.arctan x| ≤ Real.pi * |s.im| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ 2 * |s.im| * (Real.pi / 2) := mul_le_mul_of_nonneg_left hx (by positivity)
      _ = _ := by ring
  exact ⟨Real.exp_le_exp.mpr (abs_le.mp hb).1, Real.exp_le_exp.mpr (abs_le.mp hb).2⟩

private theorem eigenvalueWeight_complex_eq_real_mul_tilt (s : ℂ) (N : ℕ) (x : Fin N → ℝ) :
    eigenvalueWeight s N x =
      eigenvalueWeight (s.re : ℂ) N x * ∏ i, huaPickrellCayleyTilt s (x i) := by
  have hscalar (y : ℝ) : scalarWeight s N y =
      scalarWeight (s.re : ℂ) N y * huaPickrellCayleyTilt s y := by
    simp [scalarWeight, huaPickrellCayleyTilt]
  unfold eigenvalueWeight
  simp_rw [hscalar]
  rw [Finset.prod_mul_distrib, mul_assoc]

private theorem integral_symmetrize_signedRow_density (s : ℂ) (N : ℕ)
    (hs : (-1 / 2 : ℝ) < s.re) (f : (Fin N → ℝ) → ℝ) :
    (∫ x, f x ∂symmetrizeRowMeasure (huaPickrellSignedRowMeasure s N hs)) =
      (N.factorial : ℝ)⁻¹ * ((orderedNormalizer s N hs)⁻¹ *
        ∫ x, eigenvalueWeight s N x * f x) := by
  let Z := orderedNormalizer s N hs
  let p := fun x => ENNReal.ofReal (eigenvalueWeight s N x / Z)
  have hm : (huaPickrellSignedRowMeasure s N hs).map Subtype.val =
      (volume.restrict (descendingChamber N)).withDensity p :=
    map_val_huaPickrellSignedRowMeasure s N hs
  have hp (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) : p (x ∘ σ) = p x := by
    simp only [p, eigenvalueWeight_comp_perm]
  have hpMeas : Measurable p := ((continuous_eigenvalueWeight s N).div_const Z).measurable.ennreal_ofReal
  rw [symmetrizeRowMeasure_eq_smul_withDensity _ p hp hm, integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul hpMeas
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  have hpoint (x : Fin N → ℝ) : (p x).toReal * f x = Z⁻¹ * (eigenvalueWeight s N x * f x) := by
    rw [show p x = ENNReal.ofReal (eigenvalueWeight s N x / Z) from rfl,
      ENNReal.toReal_ofReal (div_nonneg (eigenvalueWeight_nonneg s N x)
        (orderedNormalizer_pos s N hs).le), div_eq_inv_mul, mul_assoc]
  simp_rw [hpoint, integral_const_mul]
  rfl

private theorem integral_symmetrize_signedRow_tilt (s : ℂ) (N : ℕ)
    (hs : (-1 / 2 : ℝ) < s.re) (f : (Fin N → ℝ) → ℝ) :
    (∫ x, f x ∂symmetrizeRowMeasure (huaPickrellSignedRowMeasure s N hs)) =
      (orderedNormalizer (s.re : ℂ) N (by simpa only [Complex.ofReal_re] using hs) /
        orderedNormalizer s N hs) *
      ∫ x, (∏ i, huaPickrellCayleyTilt s (x i)) * f x
        ∂generalizedCauchyEigenvalueMeasure s.re N hs := by
  rw [← symmetrize_huaPickrellSignedRowMeasure, integral_symmetrize_signedRow_density,
    integral_symmetrize_signedRow_density]
  simp_rw [eigenvalueWeight_complex_eq_real_mul_tilt s, mul_assoc]
  have hZ : orderedNormalizer (s.re : ℂ) N (by simpa only [Complex.ofReal_re] using hs) ≠ 0 :=
    (orderedNormalizer_pos _ _ _).ne'
  field_simp

private theorem huaPickrellTilt_gram_lower_bound (s : ℂ) (N : ℕ)
    (hs : (-1 / 2 : ℝ) < s.re) (v : Fin N → ℝ) :
    Real.exp (-(Real.pi * |s.im|)) * (v ⬝ᵥ v) ≤
      v ⬝ᵥ (featureGram (huaPickrellFiniteFeature s.re N hs) (huaPickrellCayleyTilt s) *ᵥ v) :=
  featureGram_lower_bound (huaPickrellFiniteFeature s.re N hs)
    (integrable_huaPickrellFiniteFeature_mul s.re N hs)
    (integral_huaPickrellFiniteFeature_mul s.re N hs) (huaPickrellCayleyTilt s)
    (measurable_huaPickrellCayleyTilt s) _ (Real.exp (Real.pi * |s.im|)) (Real.exp_pos _)
    (fun x => (huaPickrellCayleyTilt_bounds s x).1)
    (fun x => (huaPickrellCayleyTilt_bounds s x).2) v

/-- The finite complex-parameter one-point intensity at the unscaled
real eigenvalue. The normalized real pseudo-Jacobi features serve as a
basis for computing the new weighted evaluation norm. -/
def huaPickrellComplexOnePointDensity (s : ℂ) (N : ℕ)
    (hs : (-1 / 2 : ℝ) < s.re) (x : ℝ) : ℝ :=
  let F := huaPickrellFiniteFeature s.re N hs
  let w := huaPickrellCayleyTilt s
  let G := featureGram F w
  w x * ((fun i => F i x) ⬝ᵥ (G⁻¹ *ᵥ fun i => F i x))

/-- The scalar tilt changes the diagonal of the finite projection kernel
by at most `exp (2π |Im s|)`, independently of the rank. -/
theorem huaPickrellComplexOnePointDensity_le (s : ℂ) (N : ℕ)
    (hs : (-1 / 2 : ℝ) < s.re) (x : ℝ) :
    huaPickrellComplexOnePointDensity s N hs x ≤
      Real.exp (2 * Real.pi * |s.im|) * generalizedCauchyOnePointDensity s.re N hs x := by
  let F := huaPickrellFiniteFeature s.re N hs
  let w := huaPickrellCayleyTilt s
  let v : Fin N → ℝ := fun i => F i x
  let G := featureGram F w
  let L := Real.exp (-(Real.pi * |s.im|))
  let U := Real.exp (Real.pi * |s.im|)
  have hL : 0 < L := Real.exp_pos _
  have hG : G.PosDef := featureGram_posDef F w L hL (huaPickrellTilt_gram_lower_bound s N hs)
  have hK : v ⬝ᵥ v = generalizedCauchyOnePointDensity s.re N hs x :=
    huaPickrellFiniteKernel_diagonal s.re N hs x
  have hv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))
  change w x * (v ⬝ᵥ (G⁻¹ *ᵥ v)) ≤ _
  calc
    _ ≤ w x * (L⁻¹ * (v ⬝ᵥ v)) :=
      mul_le_mul_of_nonneg_left (inverse_gram_dotProduct_le hG hL
        (huaPickrellTilt_gram_lower_bound s N hs) v) (Real.exp_pos _).le
    _ ≤ U * (L⁻¹ * (v ⬝ᵥ v)) :=
      mul_le_mul_of_nonneg_right (huaPickrellCayleyTilt_bounds s x).2
        (mul_nonneg (inv_nonneg.mpr hL.le) hv)
    _ = _ := by
      rw [hK, ← mul_assoc]
      dsimp [U, L]
      rw [← Real.exp_neg, neg_neg, ← Real.exp_add]
      congr 2
      ring

/-- The Gram formula gives the actual finite complex-parameter signed-row
one-point intensity against every bounded measurable real test. -/
theorem integral_huaPickrellComplexSignedRow_onePoint (s : ℂ) (N : ℕ)
    (hs : (-1 / 2 : ℝ) < s.re) (g : ℝ → ℝ) (hg : Measurable g) (D : ℝ)
    (hD : ∀ x, ‖g x‖ ≤ D) :
    (∫ b : Row N, (∑ i, g (b.val i)) ∂huaPickrellSignedRowMeasure s N hs) =
      ∫ x, g x * huaPickrellComplexOnePointDensity s N hs x := by
  let μ := symmetrizeRowMeasure (huaPickrellSignedRowMeasure s N hs)
  let F := huaPickrellFiniteFeature s.re N hs
  let w := huaPickrellCayleyTilt s
  let G := featureGram F w
  let H := featureGram F (fun x => w x * g x)
  let L := Real.exp (-(Real.pi * |s.im|))
  let U := Real.exp (Real.pi * |s.im|)
  let c := orderedNormalizer (s.re : ℂ) N (by simpa only [Complex.ofReal_re] using hs) /
    orderedNormalizer s N hs
  have hG : G.PosDef := featureGram_posDef F w L (Real.exp_pos _)
    (huaPickrellTilt_gram_lower_bound s N hs)
  have hw : Measurable w := measurable_huaPickrellCayleyTilt s
  have hwNorm (x : ℝ) : ‖w x‖ ≤ U := by
    have hwpos : 0 < w x := Real.exp_pos _
    rw [Real.norm_eq_abs, abs_of_pos hwpos]
    exact (huaPickrellCayleyTilt_bounds s x).2
  have hbase (i j : Fin N) : Integrable (fun x => w x * (F i x * F j x)) :=
    (integrable_huaPickrellFiniteFeature_mul s.re N hs i j).bdd_mul
      hw.aestronglyMeasurable (Eventually.of_forall hwNorm)
  have hmark (i j : Fin N) : Integrable (fun x => (w x * g x) * (F i x * F j x)) :=
    (integrable_huaPickrellFiniteFeature_mul s.re N hs i j).bdd_mul
      (hw.mul hg).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [norm_mul]
        exact mul_le_mul (hwNorm x) (hD x) (norm_nonneg _) (Real.exp_pos _).le)
  have hProd (u : ℝ → ℝ) (hu : Measurable u) (E : ℝ) (hE : ∀ x, ‖u x‖ ≤ E) :
      (∫ x : Fin N → ℝ, (∏ i, u (x i)) ∂μ) =
        c * (featureGram F (fun x => w x * u x)).det := by
    rw [show μ = symmetrizeRowMeasure (huaPickrellSignedRowMeasure s N hs) from rfl,
      integral_symmetrize_signedRow_tilt]
    have hpoint (x : Fin N → ℝ) :
        (∏ i, huaPickrellCayleyTilt s (x i)) * (∏ i, u (x i)) = ∏ i, w (x i) * u (x i) :=
      Finset.prod_mul_distrib.symm
    simp_rw [hpoint]
    exact congrArg (c * ·) (integral_prod_generalizedCauchyEigenvalueMeasure s.re N hs
       (fun x => w x * u x) (hw.mul hu) (U * E) (fun x => by
         rw [norm_mul]
         exact mul_le_mul (hwNorm x) (hE x) (norm_nonneg _) (Real.exp_pos _).le))
  have hNorm : c * G.det = 1 := by
    simpa only [Finset.prod_const_one, integral_const, measureReal_def, measure_univ,
      ENNReal.toReal_one, smul_eq_mul, mul_one] using
      (hProd (fun _ => 1) measurable_const 1 (fun _ => by simp)).symm
  have hDet (t : ℝ) :
      (∫ x : Fin N → ℝ, (∏ i, (1 + t * g (x i))) ∂μ) = (1 + t • (G⁻¹ * H)).det := by
    calc
      _ = c * (featureGram F (fun x => w x * (1 + t * g x))).det :=
        hProd _ (by fun_prop) (1 + ‖t‖ * D) (fun x =>
          (norm_add_le _ _).trans (by
            rw [norm_one, norm_mul]
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hD x) (norm_nonneg _))))
      _ = _ := by
        rw [featureGram_one_add_mul F w g t hbase hmark, ← show G = featureGram F w from rfl,
          ← show H = featureGram F (fun x => w x * g x) from rfl, det_add_smul G H hG,
          ← mul_assoc, hNorm, one_mul]
  have hSymm : (∫ b : Row N, (∑ i, g (b.val i)) ∂huaPickrellSignedRowMeasure s N hs) =
      ∫ x : Fin N → ℝ, (∑ i, g (x i)) ∂μ :=
    integrate_symmetric_real_statistic _ _ (Finset.measurable_fun_sum _ (fun i _ =>
      hg.comp (measurable_pi_apply i))) (fun σ x => Equiv.sum_comp σ (fun i => g (x i)))
  rw [hSymm, integral_sum_of_product_det μ g hg D hD (G⁻¹ * H) hDet]
  change (G⁻¹ * featureGram F (fun x => w x * g x)).trace = _
  rw [trace_mul_featureGram F (fun x => w x * g x) G⁻¹ hmark]
  apply integral_congr_ae
  filter_upwards with x
  change (w x * g x) * _ = g x * (w x * _)
  ring

theorem huaPickrellComplexOnePointDensity_nonneg (s : ℂ) (N : ℕ)
    (hs : (-1 / 2 : ℝ) < s.re) (x : ℝ) :
    0 ≤ huaPickrellComplexOnePointDensity s N hs x := by
  unfold huaPickrellComplexOnePointDensity
  have hG := featureGram_posDef (huaPickrellFiniteFeature s.re N hs) (huaPickrellCayleyTilt s)
    _ (Real.exp_pos _) (huaPickrellTilt_gram_lower_bound s N hs)
  exact mul_nonneg (Real.exp_pos _).le (by
    simpa only [star_trivial] using
      hG.inv.posSemidef.dotProduct_mulVec_nonneg (fun i => huaPickrellFiniteFeature s.re N hs i x))

/-- Qiu's uniform comparison for every nonnegative bounded one-point
statistic of the actual signed equilibrium rows. -/
theorem integral_huaPickrellSignedRow_onePoint_le_real (s : ℂ) (N : ℕ)
    (hs : (-1 / 2 : ℝ) < s.re) (g : ℝ → ℝ) (hg : Measurable g) (D : ℝ)
    (hD : ∀ x, ‖g x‖ ≤ D) (hg₀ : ∀ x, 0 ≤ g x) :
    (∫ b : Row N, (∑ i, g (b.val i)) ∂huaPickrellSignedRowMeasure s N hs) ≤
      Real.exp (2 * Real.pi * |s.im|) *
        ∫ b : Row N, (∑ i, g (b.val i))
          ∂huaPickrellSignedRowMeasure (s.re : ℂ) N (by simpa only [Complex.ofReal_re] using hs) := by
  rw [integral_huaPickrellComplexSignedRow_onePoint s N hs g hg D hD,
    integral_huaPickrellSignedRow_onePoint s.re N hs g hg D hD, ← integral_const_mul]
  have hint : Integrable (fun x => g x * generalizedCauchyOnePointDensity s.re N hs x) :=
    (integrable_generalizedCauchyOnePointDensity s.re N hs).bdd_mul
      hg.aestronglyMeasurable (Eventually.of_forall hD)
  apply integral_mono_of_nonneg
  · exact Eventually.of_forall fun x =>
      mul_nonneg (hg₀ x) (huaPickrellComplexOnePointDensity_nonneg s N hs x)
  · exact hint.const_mul _
  · exact Eventually.of_forall fun x => by
      change _ ≤ Real.exp (2 * Real.pi * |s.im|) * (g x * _)
      rw [mul_left_comm (Real.exp (2 * Real.pi * |s.im|)) (g x)]
      exact mul_le_mul_of_nonneg_left (huaPickrellComplexOnePointDensity_le s N hs x) (hg₀ x)

/-- Qiu's finite small-square estimate at the real part implies the exact
estimate for the complex parameter, uniformly in the rank and cutoff. -/
theorem huaPickrellFiniteSmallSquareBound_complex_of_real (s : ℂ)
    (hs : (-1 / 2 : ℝ) < s.re)
    (hReal : HuaPickrellFiniteSmallSquareBound (s.re : ℂ)
      (by simpa only [Complex.ofReal_re] using hs)) :
    HuaPickrellFiniteSmallSquareBound s hs := by
  obtain ⟨C, hC, hBound⟩ := hReal
  let K := Real.exp (2 * Real.pi * |s.im|)
  have hK : 0 ≤ K := (Real.exp_pos _).le
  refine ⟨K * C, mul_nonneg hK hC, fun n ε hε hε₁ => ?_⟩
  let g (x : ℝ) := if |x / (n + 1 : ℕ)| ≤ ε then (x / (n + 1 : ℕ)) ^ 2 else 0
  have hg : Measurable g := Measurable.ite
    (measurableSet_le (continuous_abs.measurable.comp (measurable_id.div_const _)) measurable_const)
    ((measurable_id.div_const _).pow_const _) measurable_const
  have hg₀ (x : ℝ) : 0 ≤ g x := by
    unfold g
    split <;> positivity
  have hD (x : ℝ) : ‖g x‖ ≤ ε ^ 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hg₀ x)]
    unfold g
    split_ifs with h
    · exact sq_le_sq.mpr (h.trans_eq (abs_of_nonneg hε.le).symm)
    · positivity
  have hSmallNonneg (b : Row (n + 1)) : 0 ≤ huaPickrellFiniteSmallSquare n ε b :=
    Finset.sum_nonneg (fun i _ => hg₀ (b.val i))
  have hSmallIntegrable (μ : Measure (Row (n + 1))) [IsFiniteMeasure μ] :
      Integrable (huaPickrellFiniteSmallSquare n ε) μ := by
    apply Integrable.of_bound (measurable_huaPickrellFiniteSmallSquare n ε).aestronglyMeasurable
      ((n + 1 : ℕ) * ε ^ 2)
    refine Eventually.of_forall fun b => ?_
    change ‖∑ i : Fin (n + 1), g (b.val i)‖ ≤ _
    calc
      _ ≤ ∑ i : Fin (n + 1), ‖g (b.val i)‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin (n + 1), ε ^ 2 := Finset.sum_le_sum (fun i _ => hD (b.val i))
      _ = _ := by simp [nsmul_eq_mul]
  let μ := huaPickrellSignedRowMeasure s (n + 1) hs
  let μReal := huaPickrellSignedRowMeasure (s.re : ℂ) (n + 1)
    (by simpa only [Complex.ofReal_re] using hs)
  have hTest := integral_huaPickrellSignedRow_onePoint_le_real s (n + 1) hs g hg (ε ^ 2) hD hg₀
  change (∫ b, huaPickrellFiniteSmallSquare n ε b ∂μ) ≤
    K * ∫ b, huaPickrellFiniteSmallSquare n ε b ∂μReal at hTest
  change (∫⁻ b, ENNReal.ofReal (huaPickrellFiniteSmallSquare n ε b) ∂μ) ≤ _
  calc
    _ = ENNReal.ofReal (∫ b, huaPickrellFiniteSmallSquare n ε b ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (hSmallIntegrable μ)
        (Eventually.of_forall hSmallNonneg)).symm
    _ ≤ ENNReal.ofReal (K * ∫ b, huaPickrellFiniteSmallSquare n ε b ∂μReal) :=
      ENNReal.ofReal_mono hTest
    _ = ENNReal.ofReal K * ∫⁻ b, ENNReal.ofReal (huaPickrellFiniteSmallSquare n ε b) ∂μReal := by
      rw [ENNReal.ofReal_mul hK, ofReal_integral_eq_lintegral_ofReal (hSmallIntegrable μReal)
        (Eventually.of_forall hSmallNonneg)]
    _ ≤ ENNReal.ofReal K * ENNReal.ofReal (C * ε) := by
      gcongr
      exact hBound n ε hε hε₁
    _ = ENNReal.ofReal (K * C * ε) := by rw [← ENNReal.ofReal_mul hK, mul_assoc]

end

end ISDE
