import ISDE.Intertwiners.OrbitalContinuity
import ISDE.Intertwiners.LinkFellerCriterion

/-! The trace escape estimate for the boundary links in Proposition 2.20
of arXiv:2408.00717v2, using the nonnegative rank-one law. -/

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped Topology ProbabilityTheory ENNReal BoundedContinuousFunction

namespace ISDE

open OrbitalBeta OrbitalBeta.Draft OrbitalBeta.Foundations Approximation

private theorem one_add_sum_le_prod_one_add {I : Type*} (J : Finset I)
    (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) :
    1 + ∑ i ∈ J, a i ≤ ∏ i ∈ J, (1 + a i) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert j J hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    have hJ : 0 ≤ ∑ i ∈ J, a i := Finset.sum_nonneg fun i _ => ha i
    calc
      _ ≤ (1 + a j) * (1 + ∑ i ∈ J, a i) := by nlinarith [mul_nonneg (ha j) hJ]
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (by linarith [ha j])

private noncomputable def positiveLaplaceTest : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => Real.exp (-max x 0))
    (Real.continuous_exp.comp ((continuous_id.max continuous_const).neg)) 1 (fun x => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _)))

private theorem finiteDiagonalLaw_orbitalPositive_ae_nonnegative (w : OmegaPlus) :
    ∀ᵐ y ∂finiteDiagonalLaw thetaOne (orbitalPositive w), 0 ≤ y := by
  have hm : Measurable (fun b : Row 1 => b.val 0) :=
    (measurable_pi_apply 0).comp measurable_subtype_coe
  rw [← boundaryDACorner_bottom]
  apply (ae_map_iff hm.aemeasurable measurableSet_Ici).mpr
  filter_upwards [boundaryDACorner_ae_nonnegative 0 w] with b hb
  exact hb 0

private theorem integral_positiveLaplaceTest_eq (w : OmegaPlus) :
    (∫ y, positiveLaplaceTest y ∂finiteDiagonalLaw thetaOne (orbitalPositive w)) =
      ∫ y, Real.exp (-y) ∂finiteDiagonalLaw thetaOne (orbitalPositive w) := by
  apply integral_congr_ae
  filter_upwards [finiteDiagonalLaw_orbitalPositive_ae_nonnegative w] with y hy
  change Real.exp (-max y 0) = _
  rw [max_eq_left hy]

private theorem rankOne_laplace_bound_finite {N : ℕ} (b : WFin N) :
    (∫ y, Real.exp (-y) ∂rankOneEmbeddedBoundary b.val) ≤
      (1 + ∑ i : Fin N, b.val i / (N : ℝ))⁻¹ := by
  have h := integral_exp_neg_rankOneEmbeddedBoundary b.val b.property.2 (s := 1) zero_le_one
  simp only [one_mul] at h
  rw [h, Finset.prod_inv_distrib]
  have ha (i : Fin N) : 0 ≤ b.val i / (N : ℝ) :=
    div_nonneg (b.property.2 i) (Nat.cast_nonneg N)
  have hpos : 0 < 1 + ∑ i : Fin N, b.val i / (N : ℝ) := by
    have := Finset.sum_nonneg (s := (Finset.univ : Finset (Fin N))) (fun i _ => ha i)
    linarith
  exact inv_anti₀ hpos (one_add_sum_le_prod_one_add _ _ ha)

/-- The scalar boundary law has a uniform Laplace bound in the full trace,
including the mass that does not appear as individual particles. -/
theorem integral_exp_neg_finiteDiagonalLaw_orbitalPositive (w : OmegaPlus) :
    (∫ y, Real.exp (-y) ∂finiteDiagonalLaw thetaOne (orbitalPositive w)) ≤
      (1 + (gamma w : ℝ))⁻¹ := by
  let p (v : OmegaPlus) := (finiteDiagonalLaw thetaOne (orbitalPositive v)).toProbabilityMeasure
  have hp : Continuous p := (continuous_finiteDiagonalLaw thetaOne).comp continuous_orbitalPositive
  have ht := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction positiveLaplaceTest).tendsto (p w)
  have hlim := ht.comp ((hp.tendsto w).comp (tendsto_embedScaled_approximateScaled w))
  have he (v : OmegaPlus) : (∫ y, positiveLaplaceTest y ∂(p v : Measure ℝ)) =
      ∫ y, Real.exp (-y) ∂finiteDiagonalLaw thetaOne (orbitalPositive v) :=
    integral_positiveLaplaceTest_eq v
  change Tendsto (fun n => ∫ y, positiveLaplaceTest y ∂(p (embedScaled (approximateScaled w n)) : Measure ℝ))
    atTop (𝓝 (∫ y, positiveLaplaceTest y ∂(p w : Measure ℝ))) at hlim
  simp_rw [he] at hlim
  apply le_of_tendsto_of_tendsto' hlim tendsto_const_nhds
  intro n
  let b := approximateUnscaled w n
  have hb : embedUnscaled b = embedScaled (approximateScaled w n) := by
    exact congrArg embedScaled (scaleFiniteRow_approximateUnscaled w n)
  rw [← hb, ← embedOrbitalRow_of_positive n b, finiteDiagonalLaw_embedOrbitalRow]
  have hw : (gamma (embedUnscaled b) : ℝ) = (gamma w : ℝ) := by
    rw [hb, gamma_embedScaled_approximateScaled]
  rw [gamma_embedUnscaled] at hw
  change (∫ y, Real.exp (-y) ∂rankOneEmbeddedBoundary b.val) ≤ _
  simpa only [← Finset.sum_div, hw] using rankOne_laplace_bound_finite b

theorem finiteDiagonalLaw_orbitalPositive_Iic_le (w : OmegaPlus) {R : ℝ} (hR : 0 ≤ R) :
    finiteDiagonalLaw thetaOne (orbitalPositive w) (Iic R) ≤
      ENNReal.ofReal (Real.exp R * (1 + (gamma w : ℝ))⁻¹) := by
  let μ := finiteDiagonalLaw thetaOne (orbitalPositive w)
  let f (x : ℝ) := Real.exp R * positiveLaplaceTest x
  have hf : Integrable f μ := (positiveLaplaceTest.integrable (μ := μ)).const_mul _
  have hμ : μ (Iic R) ≤ ENNReal.ofReal (∫ y, f y ∂μ) := by
    apply hf.measure_le_integral
    · exact Eventually.of_forall fun x => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    · intro x hx
      change 1 ≤ Real.exp R * Real.exp (-max x 0)
      rw [← Real.exp_add]
      exact Real.one_le_exp_iff.mpr (by
        have hm : max x 0 ≤ R := max_le (mem_Iic.mp hx) hR
        linarith)
  exact hμ.trans (ENNReal.ofReal_le_ofReal (by
    rw [show (∫ y, f y ∂μ) = Real.exp R * ∫ y, positiveLaplaceTest y ∂μ from integral_const_mul _ _,
      integral_positiveLaplaceTest_eq]
    exact mul_le_mul_of_nonneg_left (integral_exp_neg_finiteDiagonalLaw_orbitalPositive w)
      (Real.exp_pos _).le))

private theorem bottom_le_level_top (a : Array) (ha : IsInterlacing a) (k : ℕ) :
    (a 0).val 0 ≤ (a k).val 0 := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    exact ih.trans ((ha k (0 : Fin (k+1))).2)

theorem positiveBoundaryLink_top_Iic_le (k : ℕ) (w : OmegaPlus) {R : ℝ} (hR : 0 ≤ R) :
    positiveBoundaryLink k w {b | b.val 0 ≤ R} ≤
      ENNReal.ofReal (Real.exp R * (1 + (gamma w : ℝ))⁻¹) := by
  let M := unitaryOrbitalBoundary.pure (orbitalPositive w)
  let U : Set (Row (k+1)) := {b | b.val 0 ≤ R}
  have hx : Measurable (fun b : Row (k+1) => b.val 0) :=
    (measurable_pi_apply 0).comp measurable_subtype_coe
  have hU : MeasurableSet U :=
    measurableSet_le hx measurable_const
  have hm : Measurable (fun b : Row 1 => b.val 0) :=
    (measurable_pi_apply 0).comp measurable_subtype_coe
  have htop :
      positiveBoundaryLink k w {b | b.val 0 ≤ R} =
        (M : Measure Array) {a | (a k).val 0 ≤ R} := by
    have h := congrArg (fun ν : Measure (Row (k+1)) => ν U) (map_positiveBoundaryLink k w)
    rw [Measure.map_apply continuous_orbitalRow.measurable hU, boundaryDACorner_apply,
      Measure.map_apply (measurable_pi_apply k) hU] at h
    exact h
  have hbottom : finiteDiagonalLaw thetaOne (orbitalPositive w) (Iic R) =
      (M : Measure Array) {a | (a 0).val 0 ≤ R} := by
    rw [← boundaryDACorner_bottom, boundaryDACorner_apply, Measure.map_map hm (measurable_pi_apply 0),
      Measure.map_apply (hm.comp (measurable_pi_apply 0)) measurableSet_Iic]
    rfl
  rw [htop]
  refine (measure_mono_ae ?_).trans (hbottom ▸ finiteDiagonalLaw_orbitalPositive_Iic_le w hR)
  filter_upwards [(unitaryOrbitalBoundary.classification.1 (orbitalPositive w)).1.1] with a ha
  exact fun hs => (bottom_le_level_top a ha k).trans hs

theorem tendsto_gamma_cocompact :
    Tendsto (fun w : OmegaPlus => (gamma w : ℝ)) (cocompact OmegaPlus) atTop := by
  apply tendsto_atTop.mpr
  intro R
  filter_upwards [(isCompact_gamma_sublevel R.toNNReal).compl_mem_cocompact] with w hw
  change ¬ gamma w ≤ R.toNNReal at hw
  exact (Real.le_coe_toNNReal R).trans (by exact_mod_cast (not_le.mp hw).le)

/-- Proposition 2.20 for the boundary-to-level kernels on the positive
space. Weak continuity and the trace escape bound give the two properties
required to map each vanishing-at-infinity function into the same class. -/
theorem preservesC0_positiveBoundaryLink (k : ℕ) : PreservesC0 (positiveBoundaryLink k) := by
  apply preservesC0_of_compact_escape _ (continuous_positiveBoundaryLink k)
  intro C hC
  have ht : Continuous (fun b : WFin (k+1) => b.val 0) :=
    (continuous_apply 0).comp continuous_subtype_val
  obtain ⟨R, hR⟩ := hC.bddAbove_image ht.continuousOn
  let A := max R 0
  have hsub : C ⊆ {b : WFin (k+1) | b.val 0 ≤ A} :=
    fun b hb => (hR (mem_image_of_mem _ hb)).trans (le_max_left _ _)
  have hlim : Tendsto (fun w : OmegaPlus => Real.exp A * (1 + (gamma w : ℝ))⁻¹)
      (cocompact OmegaPlus) (𝓝 0) := by
    have hTop := tendsto_atTop_mono (fun w => show (gamma w : ℝ) ≤ 1 + (gamma w : ℝ) by linarith)
      tendsto_gamma_cocompact
    simpa only [mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp hTop).const_mul (Real.exp A)
  apply squeeze_zero (fun _ => ENNReal.toReal_nonneg) (fun w => ?_) hlim
  have hprob := (measure_mono hsub).trans (positiveBoundaryLink_top_Iic_le k w (le_max_right R 0))
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hprob
  rwa [ENNReal.toReal_ofReal (by positivity)] at hr

end ISDE
