import GLNSpde.Entire.Covariation
import Mathlib.Analysis.Calculus.ParametricCircleIntegral

/-! The spectral jets of the additive SPDE bracket, including its
removable diagonal. These are the input for Itô on the logarithmic derivative. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology

namespace GLNSpde
open Draft

theorem covariationDensity_comm (f : ℂ → ℂ) (z w : ℂ) :
    covariationDensity f z w = covariationDensity f w z := by
  by_cases h : z = w
  · subst w
    rfl
  · simp only [covariationDensity, ite_eq_right h, ite_eq_right (Ne.symm h)]
    field_simp [sub_ne_zero.mpr h, sub_ne_zero.mpr (Ne.symm h)]
    ring

theorem covariationDensity_eq_dslope (f : Entire) (z w : ℂ) :
    covariationDensity f.val z w =
      z * w * (deriv f.val z * dslope f.val z w - f.val z * dslope (deriv f.val) z w) := by
  by_cases h : z = w
  · subst w
    simp only [covariationDensity, ite_true, dslope_same, deriv₂, pow_two]
  · rw [covariationDensity, ite_eq_right h]
    simp only [dslope_of_ne _ (Ne.symm h), slope_def_field]
    field_simp [sub_ne_zero.mpr h, sub_ne_zero.mpr (Ne.symm h)]
    ring

theorem differentiable_dslope_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    Differentiable ℂ (dslope f z) :=
  differentiableOn_univ.mp ((Complex.differentiableOn_dslope (s := univ)
    (show (univ : Set ℂ) ∈ 𝓝 z from Filter.univ_mem)).mpr hf.differentiableOn)

theorem differentiable_covariationDensity_right (f : Entire) (z : ℂ) :
    Differentiable ℂ (covariationDensity f.val z) := by
  change Differentiable ℂ (fun w => covariationDensity f.val z w)
  simp_rw [covariationDensity_eq_dslope]
  exact ((differentiable_const z).mul differentiable_id).mul
    (((differentiable_dslope_entire f.property z).const_mul _).sub
      ((differentiable_dslope_entire (differentiable_deriv_entire f) z).const_mul _))

theorem differentiable_covariationDensity_left (f : Entire) (w : ℂ) :
    Differentiable ℂ (fun z => covariationDensity f.val z w) := by
  rw [show (fun z => covariationDensity f.val z w) = covariationDensity f.val w from
    funext fun z => covariationDensity_comm f.val z w]
  exact differentiable_covariationDensity_right f w

private def covariationEntireRight (f : Entire) (z : ℂ) : Entire :=
  ⟨⟨covariationDensity f.val z, (differentiable_covariationDensity_right f z).continuous⟩,
    differentiable_covariationDensity_right f z⟩

private theorem continuous_covariationEntireRight :
    Continuous (fun p : Entire × ℂ => covariationEntireRight p.1 p.2) := by
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (Entire × ℂ) × ℂ => covariationDensity p.1.1.val p.1.2 p.2)
  exact continuous_covariationDensity_entire.comp
    ((continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).prodMk continuous_snd))

theorem continuous_covariationDensity_deriv_right :
    Continuous (fun p : Entire × ℂ × ℂ => deriv (covariationDensity p.1.val p.2.1) p.2.2) :=
  continuous_entire_eval.comp
    ((continuous_entireDeriv.comp (continuous_covariationEntireRight.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))).prodMk
      (continuous_snd.comp continuous_snd))

theorem continuous_covariationDensity_deriv_left :
    Continuous (fun p : Entire × ℂ × ℂ => deriv (fun z => covariationDensity p.1.val z p.2.2) p.2.1) := by
  have h := continuous_covariationDensity_deriv_right.comp
    (continuous_fst.prodMk ((continuous_snd.comp continuous_snd).prodMk (continuous_fst.comp continuous_snd)))
  apply h.congr
  intro p
  change deriv (covariationDensity p.1.val p.2.2) p.2.1 = _
  rw [show covariationDensity p.1.val p.2.2 = (fun z => covariationDensity p.1.val z p.2.2) from
    funext fun z => covariationDensity_comm p.1.val _ _]

private theorem circleIntegral_covariationKernel_derivative (K : ℂ → ℂ → ℂ)
    (hR : ∀ z, Differentiable ℂ (K z)) (w z : ℂ) :
    circleIntegral (fun u => (u-w)⁻¹ ^ 2 * K z u) w 1 =
      (2 * (Real.pi : ℂ) * Complex.I) * deriv (K z) w := by
  simpa only [one_div, inv_pow, smul_eq_mul] using
    (DifferentiableOn.deriv_eq_smul_circleIntegral (by norm_num : (0 : ℝ) < 1)
      ((hR z).differentiableOn :
        DifferentiableOn ℂ (K z) (closedBall w 1)))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
private theorem differentiable_deriv_right_of_separate (K : ℂ → ℂ → ℂ)
    (hR : ∀ z, Differentiable ℂ (K z)) (hL : ∀ u, Differentiable ℂ (fun z => K z u))
    (hG₀ : Continuous (fun p : ℂ × ℂ => deriv (fun z => K z p.2) p.1)) (w : ℂ) :
    Differentiable ℂ (fun z => deriv (K z) w) := by
  let C : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  have hC : C ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  let weight (u : ℂ) := (u - w)⁻¹ ^ 2
  let F (z u : ℂ) := weight u * K z u
  let G (z u : ℂ) := weight u * deriv (fun t => K t u) z
  have hwt : ContinuousOn weight (sphere w (1 : ℝ)) := by
    apply ContinuousOn.pow
    exact (continuous_id.sub continuous_const).continuousOn.inv₀ fun u hu => by
      intro he
      change u - w = 0 at he
      have h := mem_sphere.mp hu
      rw [sub_eq_zero.mp he, dist_self] at h
      norm_num at h
  have hF (z : ℂ) : ContinuousOn (F z) (sphere w 1) :=
    hwt.mul (hR z).continuous.continuousOn
  have hWs : MapsTo (Prod.snd : ℂ × ℂ → ℂ) (univ ×ˢ sphere w (1 : ℝ)) (sphere w 1) :=
    fun _ h => h.2
  have hG : ContinuousOn (Function.uncurry G) (univ ×ˢ sphere w (1 : ℝ)) :=
    (hwt.comp continuous_snd.continuousOn hWs).mul hG₀.continuousOn
  have hEq : (fun z => deriv (K z) w) =
      fun z => C⁻¹ * circleIntegral (F z) w 1 := by
    funext z
    rw [show circleIntegral (F z) w 1 = _ from circleIntegral_covariationKernel_derivative K hR w z,
      ← mul_assoc, inv_mul_cancel₀ hC, one_mul]
  rw [hEq]
  intro z
  have hK : IsCompact (closedBall z 1 ×ˢ sphere w (1 : ℝ)) :=
    (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn
    (hG.mono fun _ ht => ⟨mem_univ _, ht.2⟩)
  let Pz (u : ℂ) : ℂ × ℂ := (z,u)
  have hPz : Continuous Pz := continuous_const.prodMk continuous_id
  have hPzm : MapsTo Pz (sphere w (1 : ℝ)) (univ ×ˢ sphere w (1 : ℝ)) :=
    fun _ hu => ⟨mem_univ _, hu⟩
  have hGz : ContinuousOn (G z) (sphere w (1 : ℝ)) :=
    hG.comp' (f := Pz) hPz.continuousOn hPzm
  have hMap : MapsTo (circleMap w 1) univ (sphere w (1 : ℝ)) := fun t _ =>
    circleMap_mem_sphere w (by norm_num) t
  have hFM (y : ℂ) : Continuous (fun t => F y (circleMap w 1 t)) :=
    continuousOn_univ.mp ((hF y).comp (continuous_circleMap _ _).continuousOn hMap)
  have hGM : Continuous (fun t => G z (circleMap w 1 t)) :=
    continuousOn_univ.mp (hGz.comp (continuous_circleMap _ _).continuousOn hMap)
  have hcalc := hasDerivAt_circleIntegral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (c := w) (R := 1) (bound := fun _ => D)
    (ball_mem_nhds z (by norm_num : (0 : ℝ) < 1))
    (Eventually.of_forall fun y => (hFM y).aestronglyMeasurable)
    ((hF z).circleIntegrable (by norm_num)) hGM.aestronglyMeasurable
    (fun u hu y hy => hD (y,u) ⟨ball_subset_closedBall hy, by simpa using hu⟩)
    (continuous_const.continuousOn.circleIntegrable (by norm_num : (0 : ℝ) ≤ 1))
    (fun u _ y _ => ((hL u y).hasDerivAt).const_mul (weight u))
  exact (hcalc.2.const_mul C⁻¹).differentiableAt

/-- The right spectral derivative is holomorphic in the left spectral
argument on the whole plane, including at coincident arguments. -/
theorem differentiable_covariationDensity_mixed (f : Entire) (w : ℂ) :
    Differentiable ℂ (fun z => deriv (covariationDensity f.val z) w) :=
  differentiable_deriv_right_of_separate (covariationDensity f.val)
    (differentiable_covariationDensity_right f) (differentiable_covariationDensity_left f)
    (continuous_covariationDensity_deriv_left.comp (continuous_const.prodMk continuous_id)) w

/-- Joint continuity of the mixed jet in the entire function and both
spectral arguments. -/
theorem continuous_covariationDensity_deriv_mixed :
    Continuous (fun p : Entire × ℂ × ℂ =>
      deriv (fun z => deriv (covariationDensity p.1.val z) p.2.2) p.2.1) := by
  let K (f : Entire) (w : ℂ) : Entire :=
    ⟨⟨_, (differentiable_covariationDensity_mixed f w).continuous⟩,
      differentiable_covariationDensity_mixed f w⟩
  have hK : Continuous (fun q : Entire × ℂ => K q.1 q.2) := by
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_covariationDensity_deriv_right.comp
      ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.prodMk
        (continuous_snd.comp continuous_fst)))
  exact continuous_entire_eval.comp
    ((continuous_entireDeriv.comp (hK.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).prodMk
      (continuous_fst.comp continuous_snd))

end GLNSpde
