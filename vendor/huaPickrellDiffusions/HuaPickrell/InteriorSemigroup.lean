module

public import HuaPickrell.VandermondeGenerator
public import InterlacingDiffusions.Kernel.GaussianSemigroup
import Mathlib.Tactic

/-! The finite strict-chamber Markov semigroup from scalar kernel identities.
This is the analytic Karlin–McGregor and Vandermonde part of Lemma 4.2. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace HuaPickrell

open InterlacingDiffusions (StrictY determinantKernel densityKernel)

variable {n : ℕ}

abbrev Interior (n : ℕ) := StrictY n

def Interior.toChamber (x : Interior n) : Chamber n := ⟨x.val, x.property.monotone⟩

/-- Scalar density Chapman–Kolmogorov with integrable integrands. -/
def ScalarDensityComposition (p : TransitionDensity) : Prop :=
  ∀ (t u : Time), 0 < t → 0 < u → ∀ x z : ℝ,
    Integrable (fun y => p t x y * p u y z) volume ∧
      (∫ y, p t x y * p u y z) = p (t + u) x z

/-- The scalar semigroup on polynomials of degree below n. The upper triangular
matrix is in ascending monomial order, so its determinant is the required eigenvalue. -/
structure ScalarPolynomialMoments (s : ℂ) (n : ℕ) (p : TransitionDensity) : Prop where
  integrable : ∀ t : Time, 0 < t → ∀ x : ℝ, ∀ j : Fin n,
    Integrable (fun y => p t x y * y ^ j.val) volume
  triangular : ∀ t : Time, 0 < t → ∃ C : Matrix (Fin n) (Fin n) ℝ,
    C.IsUpperTriangular ∧
      (∀ j, C j j = Real.exp
        (((j.val : ℝ) * ((j.val : ℝ) - 1) +
          (2 - 2 * (n : ℝ) - 2 * s.re) * (j.val : ℝ)) * (t : ℝ))) ∧
      ∀ x : ℝ, ∀ j, (∫ y, p t x y * y ^ j.val) = ∑ k : Fin n, x ^ k.val * C k j

set_option backward.isDefEq.respectTransparency false in
/-- The eigenintegral follows from ordered Andréief and the scalar polynomial moments. -/
theorem interior_vandermonde_eigenintegral {s : ℂ} {p : TransitionDensity}
    (hM : ScalarPolynomialMoments s n p) {t : Time} (ht : 0 < t) (x : Interior n) :
    Integrable (fun y : Interior n => determinantKernel (p t) x.val y.val * vandermonde y.val)
        (InterlacingDiffusions.chamberVolume n) ∧
      (∫ y : Interior n, determinantKernel (p t) x.val y.val * vandermonde y.val
        ∂InterlacingDiffusions.chamberVolume n) =
        Real.exp (eigenvalue s n * (t : ℝ)) * vandermonde x.val := by
  let f := fun (i : Fin n) (y : ℝ) => p t (x.val i) y
  let g := fun (j : Fin n) (y : ℝ) => y ^ j.val
  have hg (y : Fin n → ℝ) : (Matrix.of (fun i j => g i (y j))).det = vandermonde y := by
    rw [vandermonde_eq_det, ← Matrix.det_transpose]
    rfl
  have hp (i j : Fin n) : Integrable (fun y => f i y * g j y) volume := hM.integrable t ht _ j
  have h1 := InterlacingDiffusions.integrableOn_ordered_andreief volume f g hp
  have h2 := InterlacingDiffusions.integral_ordered_andreief volume f g hp
  have hI : IntegrableOn (fun y : Fin n → ℝ => determinantKernel (p t) x.val y * vandermonde y)
      (InterlacingDiffusions.strictChamber n) volume := by
    simpa only [volume_pi, hg, determinantKernel, f] using h1
  refine ⟨InterlacingDiffusions.integrable_chamberVolume hI, ?_⟩
  rw [InterlacingDiffusions.integral_chamberVolume n
    (fun y => determinantKernel (p t) x.val y * vandermonde y)]
  obtain ⟨C, hC, hDiag, hCM⟩ := hM.triangular t ht
  have hMmat : (Matrix.of (fun i j : Fin n => ∫ y, f i y * g j y)) =
      (Matrix.vandermonde x.val) * C := by
    ext i j
    exact hCM (x.val i) j
  have hCdet : C.det = Real.exp (eigenvalue s n * (t : ℝ)) := by
    rw [Matrix.det_of_isUpperTriangular hC]
    simp_rw [hDiag]
    rw [← Real.exp_sum, ← Finset.sum_mul, sum_monomialGenerator_diagonal]
  rw [hMmat, Matrix.det_mul, hCdet, ← vandermonde_eq_det, mul_comm] at h2
  simpa only [volume_pi, hg, determinantKernel, f] using h2

noncomputable def interiorKMPositive (p : TransitionDensity) (n : ℕ) (t : Time) :
    Kernel (Interior n) (Interior n) :=
  densityKernel (InterlacingDiffusions.chamberVolume n) fun x y =>
    ENNReal.ofReal (determinantKernel (p t) x.val y.val)

noncomputable def interiorKM (p : TransitionDensity) (n : ℕ) (t : Time) :
    Kernel (Interior n) (Interior n) :=
  if t = 0 then Kernel.id else interiorKMPositive p n t

instance interiorKM_sFinite (p : TransitionDensity) (n : ℕ) (t : Time) :
    IsSFiniteKernel (interiorKM p n t) := by
  by_cases ht : t = 0
  · simp only [interiorKM, ht, ite_true]
    infer_instance
  · simp only [interiorKM, ht, ite_false, interiorKMPositive, densityKernel]
    apply Kernel.IsSFiniteKernel.withDensity
    intro x y
    exact ENNReal.ofReal_ne_top

private theorem measurable_interiorKMDensity {p : TransitionDensity} {t : Time}
    (hP : Continuous (Function.uncurry (p t))) :
    Measurable (Function.uncurry fun x y : Interior n =>
      ENNReal.ofReal (determinantKernel (p t) x.val y.val)) := by
  apply Measurable.ennreal_ofReal
  apply Continuous.measurable
  apply Continuous.matrix_det
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have hi : Continuous (fun x : Interior n => x.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  have hj : Continuous (fun y : Interior n => y.val j) :=
    (continuous_apply j).comp continuous_subtype_val
  exact hP.comp ((hi.comp continuous_fst).prodMk (hj.comp continuous_snd))

set_option backward.isDefEq.respectTransparency false in
theorem interiorKM_add {p : TransitionDensity}
    (hCont : ∀ t : Time, 0 < t → Continuous (Function.uncurry (p t)))
    (hPos : ∀ t : Time, 0 < t → ∀ x y : Interior n, 0 ≤ determinantKernel (p t) x.val y.val)
    (hComp : ScalarDensityComposition p) (t u : Time) :
    interiorKM p n (t + u) = (interiorKM p n u).comp (interiorKM p n t) := by
  by_cases ht : t = 0
  · subst t
    simp [interiorKM, Kernel.comp_id]
  by_cases hu : u = 0
  · subst u
    simp [interiorKM, Kernel.id_comp]
  have ht' := pos_of_ne_zero ht
  have hu' := pos_of_ne_zero hu
  have htu : t + u ≠ 0 := by positivity
  simp only [interiorKM, htu, ht, hu, ite_false, interiorKMPositive]
  rw [InterlacingDiffusions.densityKernel_comp _ _
    (measurable_interiorKMDensity (hCont t ht')) (measurable_interiorKMDensity (hCont u hu'))]
  congr 1
  funext x z
  have hI (i j : Fin n) := (hComp t u ht' hu' (x.val i) (z.val j)).1
  have hh := InterlacingDiffusions.integral_determinantKernel_comp volume
    (p t) (p u) (p (t + u)) x.val z.val hI
    (fun i j => (hComp t u ht' hu' (x.val i) (z.val j)).2)
  have hInt : Integrable (fun y : Interior n =>
      determinantKernel (p t) x.val y.val * determinantKernel (p u) y.val z.val)
      (InterlacingDiffusions.chamberVolume n) :=
    InterlacingDiffusions.integrable_chamberVolume (by
      simpa only [volume_pi] using
        InterlacingDiffusions.integrableOn_determinantKernel_comp volume
          (p t) (p u) x.val z.val hI)
  have hnn : 0 ≤ᵐ[InterlacingDiffusions.chamberVolume n] (fun y : Interior n =>
      determinantKernel (p t) x.val y.val * determinantKernel (p u) y.val z.val) :=
    Eventually.of_forall fun y => mul_nonneg (hPos t ht' x y) (hPos u hu' y z)
  simp_rw [← ENNReal.ofReal_mul (hPos t ht' x _)]
  rw [← ofReal_integral_eq_lintegral_ofReal hInt hnn,
    InterlacingDiffusions.integral_chamberVolume n
      (fun y => determinantKernel (p t) x.val y * determinantKernel (p u) y z.val)]
  simpa only [volume_pi] using congrArg ENNReal.ofReal hh.symm

noncomputable def interiorWeight (n : ℕ) (x : Interior n) : ℝ≥0∞ :=
  ENNReal.ofReal (vandermonde x.val)

theorem interiorWeight_measurable (n : ℕ) : Measurable (interiorWeight n) := by
  unfold interiorWeight
  simp_rw [vandermonde_eq_det]
  exact (Continuous.matrix_det (continuous_pi fun i : Fin n => continuous_pi fun j : Fin n =>
    (((continuous_apply i).comp continuous_subtype_val :
      Continuous (fun x : Interior n => x.val i))).pow j.val)).measurable.ennreal_ofReal

theorem interiorWeight_pos_finite (n : ℕ) (x : Interior n) :
    0 < interiorWeight n x ∧ interiorWeight n x < ∞ :=
  ⟨ENNReal.ofReal_pos.mpr (vandermonde_pos_of_strictMono x.property), ENNReal.ofReal_lt_top⟩

noncomputable def interiorEigenvalue (s : ℂ) (n : ℕ) (t : Time) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (eigenvalue s n * (t : ℝ)))

set_option backward.isDefEq.respectTransparency false in
theorem interiorKM_eigen {s : ℂ} {p : TransitionDensity}
    (hM : ScalarPolynomialMoments s n p)
    (hCont : ∀ t : Time, 0 < t → Continuous (Function.uncurry (p t)))
    (hPos : ∀ t : Time, 0 < t → ∀ x y : Interior n, 0 ≤ determinantKernel (p t) x.val y.val)
    (t : Time) (x : Interior n) :
    (∫⁻ y, interiorWeight n y ∂interiorKM p n t x) =
      interiorEigenvalue s n t * interiorWeight n x := by
  by_cases ht : t = 0
  · subst t
    simp only [interiorKM, ite_true, Kernel.lintegral_id' (interiorWeight_measurable n),
      interiorEigenvalue, NNReal.coe_zero, mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul]
  have ht' := pos_of_ne_zero ht
  have hmeas := measurable_interiorKMDensity (n := n) (hCont t ht')
  simp only [interiorKM, ht, ite_false, interiorKMPositive, densityKernel]
  rw [Kernel.lintegral_withDensity _ hmeas _ (interiorWeight_measurable n)]
  obtain ⟨hI, hEq⟩ := interior_vandermonde_eigenintegral hM ht' x
  have hnn : 0 ≤ᵐ[InterlacingDiffusions.chamberVolume n] (fun y : Interior n =>
      determinantKernel (p t) x.val y.val * vandermonde y.val) :=
    Eventually.of_forall fun y => mul_nonneg (hPos t ht' x y) (vandermonde_pos_of_strictMono y.property).le
  simp only [Kernel.const_apply, interiorWeight]
  simp_rw [← ENNReal.ofReal_mul (hPos t ht' x _)]
  rw [← ofReal_integral_eq_lintegral_ofReal hI hnn, hEq, interiorEigenvalue,
    ENNReal.ofReal_mul (Real.exp_pos _).le]

/-- Analytic strict-chamber Hua–Pickrell semigroup, with scalar kernel inputs explicit. -/
noncomputable def hpInteriorSemigroup (s : ℂ) (p : TransitionDensity) (n : ℕ)
    (hM : ScalarPolynomialMoments s n p)
    (hCont : ∀ t : Time, 0 < t → Continuous (Function.uncurry (p t)))
    (hPos : ∀ t : Time, 0 < t → ∀ x y : Interior n, 0 ≤ determinantKernel (p t) x.val y.val)
    (hComp : ScalarDensityComposition p) : MarkovSemigroup (Interior n) := by
  let h := InterlacingDiffusions.hTransform_semigroup (interiorKM p n)
    (interiorEigenvalue s n) (interiorWeight_measurable n) (interiorWeight_pos_finite n)
    (fun _ => ⟨ENNReal.ofReal_pos.mpr (Real.exp_pos _), ENNReal.ofReal_lt_top⟩)
    (by simp [interiorEigenvalue]) (by
      intro t u
      simp only [interiorEigenvalue, NNReal.coe_add, mul_add, Real.exp_add,
        ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm])
    (by simp [interiorKM]) (interiorKM_add hCont hPos hComp)
    (interiorKM_eigen hM hCont hPos)
  exact ⟨fun t => InterlacingDiffusions.hTransform (interiorKM p n t)
    (interiorEigenvalue s n t) (interiorWeight n), h.2.1, h.1, h.2.2⟩

set_option backward.isDefEq.respectTransparency false in
/-- The strict semigroup carries the source Vandermonde-normalized density. -/
theorem hpInteriorSemigroup_density {s : ℂ} {p : TransitionDensity}
    (hM : ScalarPolynomialMoments s n p)
    (hCont : ∀ t : Time, 0 < t → Continuous (Function.uncurry (p t)))
    (hPos : ∀ t : Time, 0 < t → ∀ x y : Interior n, 0 ≤ determinantKernel (p t) x.val y.val)
    (hComp : ScalarDensityComposition p) {t : Time} (ht : 0 < t) (x : Interior n) :
    (hpInteriorSemigroup s p n hM hCont hPos hComp).kernel t x =
      (InterlacingDiffusions.chamberVolume n).withDensity
        (fun y => ENNReal.ofReal (hpDensity s p t (Interior.toChamber x) (Interior.toChamber y))) := by
  let w := interiorWeight n
  let c := interiorEigenvalue s n t
  have hm := measurable_interiorKMDensity (n := n) (hCont t ht)
  have hw := InterlacingDiffusions.measurable_weight (interiorWeight_measurable n)
    (interiorWeight_measurable n) c⁻¹
  have hwx : Measurable (fun y : Interior n => c⁻¹ * w y / w x) :=
    (measurable_const.mul (interiorWeight_measurable n)).div_const _
  change (InterlacingDiffusions.weightedKernel (interiorKM p n t) c⁻¹ w w) x = _
  rw [InterlacingDiffusions.weightedKernel, Kernel.withDensity_apply _ hw]
  have hK : interiorKM p n t x = (InterlacingDiffusions.chamberVolume n).withDensity
      (fun y => ENNReal.ofReal (determinantKernel (p t) x.val y.val)) := by
    simp only [interiorKM, ht.ne', ite_false, interiorKMPositive]
    exact InterlacingDiffusions.densityKernel_apply _ hm x
  have hmx : Measurable (fun y : Interior n => ENNReal.ofReal (determinantKernel (p t) x.val y.val)) :=
    hm.comp (measurable_const.prodMk measurable_id)
  rw [hK, ← withDensity_mul _ hmx hwx]
  congr 1
  funext y
  have hx := vandermonde_pos_of_strictMono x.property
  change ENNReal.ofReal (determinantKernel (p t) x.val y.val) *
    ((ENNReal.ofReal (Real.exp (eigenvalue s n * (t : ℝ))))⁻¹ *
      ENNReal.ofReal (vandermonde y.val) / ENNReal.ofReal (vandermonde x.val)) = _
  rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_div_of_pos hx,
    ← ENNReal.ofReal_mul (hPos t ht x y)]
  congr 1
  unfold hpDensity
  have hdet : karlinMcGregor p t (Interior.toChamber x) (Interior.toChamber y) =
      determinantKernel (p t) x.val y.val := rfl
  rw [hdet]
  simp only [Interior.toChamber]
  ring_nf

end HuaPickrell
