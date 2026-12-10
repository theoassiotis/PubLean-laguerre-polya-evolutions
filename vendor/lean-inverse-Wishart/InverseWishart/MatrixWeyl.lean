module

public import InverseWishart.ReciprocalDensity

/-! Identification of the finite matrix density with its spectral weight in Section 2. -/

@[expose] public section

open scoped BigOperators Classical ENNReal
open Matrix MeasureTheory Set

namespace InverseWishart

@[to_additive]
private theorem prod_ordered_eigenvalues {N : ℕ} (A : Hermitian N)
    {R : Type*} [CommMonoid R] (f : ℝ → R) :
    (∏ i : Fin N, f (A.property.eigenvalues i)) = ∏ i : Fin N, f (eigenvalues A i) := by
  let e : Fin N ≃ Fin (Fintype.card (Fin N)) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))).symm
  calc
    _ = ∏ i : Fin (Fintype.card (Fin N)), f (A.property.eigenvalues₀ i) :=
      Equiv.prod_comp e _
    _ = _ := (Equiv.prod_comp (finCongr (Fintype.card_fin N).symm)
      (fun i => f (A.property.eigenvalues₀ i))).symm

theorem det_re_eq_prod_ordered_eigenvalues {N : ℕ} (A : Hermitian N) :
    A.val.det.re = ∏ i, eigenvalues A i := by
  rw [A.property.det_eq_prod_eigenvalues]
  exact (congrArg Complex.re (prod_ordered_eigenvalues A (fun x : ℝ => (x : ℂ)))).trans
    (by rw [← Complex.ofReal_prod, Complex.ofReal_re])

theorem trace_inv_re_eq_sum_inv_ordered_eigenvalues {N : ℕ} (A : Hermitian N)
    (hA : A ∈ positiveHermitian N) :
    A.val⁻¹.trace.re = ∑ i, (eigenvalues A i)⁻¹ := by
  let μ := A.property.eigenvalues
  let u := A.property.eigenvectorUnitary
  let U : Matrix (Fin N) (Fin N) ℂ := u
  let D := Matrix.diagonal fun i => (μ i : ℂ)
  let E := Matrix.diagonal fun i => (μ i : ℂ)⁻¹
  have ha : A.val = U * D * star U := A.property.spectral_theorem
  have hU : star U * U = 1 := Unitary.coe_star_mul_self u
  have hU' : U * star U = 1 := Unitary.coe_mul_star_self u
  have hμ (i) : (μ i : ℂ) ≠ 0 := by
    change (A.property.eigenvalues₀ _ : ℂ) ≠ 0
    let e := finCongr (Fintype.card_fin N)
    apply Complex.ofReal_ne_zero.mpr
    exact (hA (e _)).ne'
  have hE : E * D = 1 := by
    change Matrix.diagonal _ * Matrix.diagonal _ = _
    rw [Matrix.diagonal_mul_diagonal]
    simp only [inv_mul_cancel₀ (hμ _), Matrix.diagonal_one]
  have hinv : A.val⁻¹ = U * E * star U := by
    rw [ha, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_left_inv hU,
      Matrix.inv_eq_left_inv hU', Matrix.inv_eq_left_inv hE, Matrix.mul_assoc]
  rw [hinv, Matrix.trace_mul_cycle U E (star U), hU, Matrix.one_mul]
  change Complex.reCLM (Matrix.diagonal (fun i : Fin N => (μ i : ℂ)⁻¹)).trace = _
  rw [Matrix.trace_diagonal, map_sum]
  simp only [Complex.reCLM_apply, ← Complex.ofReal_inv, Complex.ofReal_re]
  exact sum_ordered_eigenvalues A (fun x => x⁻¹)

/-- Away from the positive spectrum the density is zero, as in (1.3). -/
noncomputable def inverseWishartSpectralWeight (ν : ℝ) (N : ℕ) (x : Fin N → ℝ) : ℝ :=
  if ∀ i, 0 < x i then ∏ i, inverseLaguerreWeight ν N (x i) else 0

theorem measurable_inverseWishartSpectralWeight (ν : ℝ) (N : ℕ) :
    Measurable (inverseWishartSpectralWeight ν N) := by
  unfold inverseWishartSpectralWeight
  apply Measurable.ite
  · simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      measurableSet_lt measurable_const (measurable_pi_apply i)
  · apply Finset.measurable_prod
    intro i _
    change Measurable (fun x : Fin N → ℝ => (x i) ^ (-ν - 2 * (N : ℝ)) * Real.exp (-2 / x i))
    exact ((measurable_pi_apply i).pow_const _).mul (by fun_prop)
  · exact measurable_const

/-- Equation (1.3) has exactly the one-body factors of Section 2 at positive eigenvalues. -/
theorem inverseWishartWeight_eq_spectralWeight (ν : ℝ) {N : ℕ} (A : Hermitian N) :
    inverseWishartWeight ν A = inverseWishartSpectralWeight ν N (eigenvalues A) := by
  by_cases hA : A ∈ positiveHermitian N
  · have hp : ∀ i, 0 < eigenvalues A i := hA
    rw [inverseWishartWeight, inverseWishartSpectralWeight, ite_eq_left hA, ite_eq_left hp,
      det_re_eq_prod_ordered_eigenvalues, trace_inv_re_eq_sum_inv_ordered_eigenvalues A hA]
    change (∏ i, eigenvalues A i) ^ (-ν - 2 * (N : ℝ)) *
      Real.exp (-2 * ∑ i, (eigenvalues A i)⁻¹) = _
    rw [← Real.finsetProd_rpow Finset.univ (eigenvalues A) (fun i _ => (hp i).le), Finset.mul_sum, Real.exp_sum,
      ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    simp [inverseLaguerreWeight, div_eq_mul_inv]
  · have hn : ¬∀ i, 0 < eigenvalues A i := hA
    rw [inverseWishartWeight, inverseWishartSpectralWeight, ite_eq_right hA, ite_eq_right hn]

/-- Section 2's raw Weyl formula with any finite positive normalization constant. -/
def FiniteWeylFormula : Prop :=
  ∀ N : ℕ, Measurable (@eigenvalues N) ∧
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ⊤ ∧ (hermitianLebesgue N).map eigenvalues =
      C • ((volume.restrict {x : Fin N → ℝ | Antitone x}).withDensity
        (fun x => ENNReal.ofReal (vandermonde x ^ 2)))

private theorem map_withDensity_spectral {N : ℕ}
    (he : Measurable (@eigenvalues N)) {w : (Fin N → ℝ) → ℝ≥0∞} (hw : Measurable w) :
    ((hermitianLebesgue N).withDensity (w ∘ eigenvalues)).map eigenvalues =
      ((hermitianLebesgue N).map eigenvalues).withDensity w := by
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply he hs, withDensity_apply _ (he hs), withDensity_apply _ hs]
  exact (setLIntegral_map hs hw he).symm

/-- The specialization of the raw Weyl formula to the paper's normalized matrix law. -/
theorem finiteEigenvalueIdentification_of_weyl (hW : FiniteWeylFormula) :
    Draft.FiniteEigenvalueIdentification := by
  intro ν _ N _
  obtain ⟨he, C, hC, hCt, hW⟩ := hW N
  let w : (Fin N → ℝ) → ℝ≥0∞ := fun x => ENNReal.ofReal (inverseWishartSpectralWeight ν N x)
  have hw : Measurable w := (measurable_inverseWishartSpectralWeight ν N).ennreal_ofReal
  let S : Set (Fin N → ℝ) := {x | Antitone x}
  let P : Set (Fin N → ℝ) := {x | ∀ i, 0 < x i}
  let v : (Fin N → ℝ) → ℝ≥0∞ := fun x => ENNReal.ofReal (vandermonde x ^ 2)
  let b : (Fin N → ℝ) → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (vandermonde x ^ 2 * ∏ i, inverseLaguerreWeight ν N (x i))
  have hv : Measurable v := by
    apply Measurable.ennreal_ofReal
    unfold vandermonde
    fun_prop
  have hP : MeasurableSet P := by
    simp only [P, ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      measurableSet_lt measurable_const (measurable_pi_apply i)
  have hmul : v * w = P.indicator b := by
    funext x
    by_cases hx : x ∈ P
    · have hp : ∀ i, 0 < x i := hx
      change ENNReal.ofReal (vandermonde x ^ 2) *
        ENNReal.ofReal (inverseWishartSpectralWeight ν N x) = P.indicator b x
      rw [indicator_of_mem hx, inverseWishartSpectralWeight, ite_eq_left hp,
        ← ENNReal.ofReal_mul (sq_nonneg _)]
    · have hp : ¬∀ i, 0 < x i := hx
      change ENNReal.ofReal (vandermonde x ^ 2) *
        ENNReal.ofReal (inverseWishartSpectralWeight ν N x) = P.indicator b x
      rw [indicator_of_notMem hx, inverseWishartSpectralWeight, ite_eq_right hp,
        ENNReal.ofReal_zero, mul_zero]
  have hf : (fun A => ENNReal.ofReal (inverseWishartWeight ν A)) = w ∘ eigenvalues :=
    funext fun A => congrArg ENNReal.ofReal (inverseWishartWeight_eq_spectralWeight ν A)
  unfold finiteInverseWishart inverseLaguerreEigenvalueLaw
  rw [normalize_map _ he, hf, map_withDensity_spectral he hw, hW,
    withDensity_smul_measure, normalize_smul _ hC hCt]
  change normalize (((volume.restrict S).withDensity v).withDensity w) = _
  rw [← withDensity_mul _ hv hw, hmul, withDensity_indicator hP,
    Measure.restrict_restrict hP, inter_comm]
  rfl

end InverseWishart
