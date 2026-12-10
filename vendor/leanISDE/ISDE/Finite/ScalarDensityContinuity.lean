import ISDE.Finite.ScalarTransitionDensity
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Jensen domination for the bridge mixture and continuity of the scalar
transition density in its starting point and positive terminal value. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal

private theorem exp_two_mul_halfIntervalIntegral_le {f : ℝ → ℝ} (hf : Continuous f) :
    Real.exp (2 * ∫ r in (0 : ℝ)..(1 / 2), f r) ≤
      2 * ∫ r in (0 : ℝ)..(1 / 2), Real.exp (f r) := by
  let I := Ioc (0 : ℝ) (1 / 2)
  have hI : volume I = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [show I = Ioc (0 : ℝ) (1 / 2) from rfl, Real.volume_Ioc, sub_zero]
  have hreal : (volume : Measure ℝ).real I = (1 / 2 : ℝ) := by
    rw [measureReal_def, hI, ENNReal.toReal_ofReal (by norm_num)]
  have h := convexOn_exp.map_set_average_le (μ := (volume : Measure ℝ)) (t := I)
    Real.continuous_exp.continuousOn isClosed_univ
    (by rw [hI]; exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne')
    (by rw [hI]; exact ENNReal.ofReal_ne_top)
    (ae_of_all _ fun _ => mem_univ _)
    ((hf.intervalIntegrable 0 (1 / 2)).1)
    (((Real.continuous_exp.comp hf).intervalIntegrable 0 (1 / 2)).1)
  simp only [setAverage_eq, hreal, show (1 / 2 : ℝ)⁻¹ = 2 by norm_num, smul_eq_mul] at h
  simpa only [I, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] using h

/-- A uniform-in-start lower bound for the conditional endpoint slope.
Jensen's inequality uses the average bridge on the first half of the interval. -/
theorem scalarBridgeEndpointDeriv_lower_bound (b : ℝ) (T : ℝ≥0) (x : ℝ)
    (β : C(BrownianBridgeTime, ℝ)) (hx : 0 ≤ x) (u : ℝ) :
    ((T : ℝ) / 8) * Real.exp (min (u + (b - 1 / 2) * (T : ℝ)) 0 -
      2 * ∫ r in (0 : ℝ)..(1 / 2), β (scalarBridgeTimeAt r)) ≤ scalarBridgeEndpointDeriv b T x β u := by
  let A := u + (b - 1 / 2) * (T : ℝ)
  let B (r : ℝ) := β (scalarBridgeTimeAt r)
  let F (r : ℝ) := (1 - r) * Real.exp ((1 - r) * A - B r)
  let L (r : ℝ) := ((1 / 2 : ℝ) * Real.exp (min A 0)) * Real.exp (-B r)
  have hB : Continuous B := β.continuous.comp continuous_scalarBridgeTimeAt
  have hF : Continuous F := by
    have hm : Continuous (fun r : ℝ => 1 - r) := continuous_const.sub continuous_id
    exact hm.mul (Real.continuous_exp.comp ((hm.mul continuous_const).sub hB))
  have hL : Continuous L := continuous_const.mul (Real.continuous_exp.comp hB.neg)
  have hhalf : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hFpoint (r : ℝ) (hr : r ∈ Icc 0 (1 / 2 : ℝ)) : L r ≤ F r := by
    have hnonneg : 0 ≤ 1 - r := sub_nonneg.mpr (hr.2.trans hhalf)
    have hmul : min A 0 ≤ (1 - r) * A := by
      by_cases h : 0 ≤ A
      · rw [min_eq_right h]
        exact mul_nonneg hnonneg h
      · rw [min_eq_left (le_of_not_ge h)]
        nlinarith [hr.1]
    have hfactor : (1 / 2 : ℝ) ≤ 1 - r := by linarith [hr.2]
    have hexp : Real.exp (min A 0 - B r) ≤ Real.exp ((1 - r) * A - B r) :=
      Real.exp_le_exp.mpr (sub_le_sub_right hmul _)
    dsimp only [L, F]
    rw [mul_assoc, ← Real.exp_add, ← sub_eq_add_neg]
    exact mul_le_mul hfactor hexp (Real.exp_pos _).le hnonneg
  have hL_le : (∫ r in (0 : ℝ)..(1 / 2), L r) ≤ ∫ r in (0 : ℝ)..(1 / 2), F r :=
    intervalIntegral.integral_mono_on (by norm_num) (hL.intervalIntegrable _ _)
      (hF.intervalIntegrable _ _) hFpoint
  have hFshort : (∫ r in (0 : ℝ)..(1 / 2), F r) ≤ ∫ r in (0 : ℝ)..1, F r := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable _ _)
      (hF.intervalIntegrable (1 / 2) 1)]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hhalf fun r hr =>
      mul_nonneg (sub_nonneg.mpr hr.2) (Real.exp_pos _).le)
  have hJ := exp_two_mul_halfIntervalIntegral_le hB.neg
  simp only [Pi.neg_apply, intervalIntegral.integral_neg, mul_neg] at hJ
  have he := mul_le_mul_of_nonneg_left hJ
    (show 0 ≤ ((T : ℝ) / 16) * Real.exp (min A 0) from
      mul_nonneg (div_nonneg T.property (by norm_num)) (Real.exp_pos _).le)
  calc
    ((T : ℝ) / 8) * Real.exp (min A 0 - 2 * ∫ r in (0 : ℝ)..(1 / 2), B r) =
        2 * (((T : ℝ) / 16) * Real.exp (min A 0)) * Real.exp (-(2 * ∫ r in (0 : ℝ)..(1 / 2), B r)) := by
      rw [sub_eq_add_neg, Real.exp_add]
      ring
    _ ≤ (T : ℝ) / 2 * ∫ r in (0 : ℝ)..(1 / 2), L r := by
      unfold L
      rw [intervalIntegral.integral_const_mul]
      nlinarith only [he]
    _ ≤ (T : ℝ) / 2 * ∫ r in (0 : ℝ)..1, F r :=
      mul_le_mul_of_nonneg_left (hL_le.trans hFshort) (div_nonneg T.property (by norm_num))
    _ ≤ scalarBridgeEndpointDeriv b T x β u := le_add_of_nonneg_left (mul_nonneg hx (Real.exp_pos _).le)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

private theorem hasGaussianLaw_normalizedBrownianBridge_eval (hB : IsPreBrownianReal B P)
    (T : ℝ≥0) (r : BrownianBridgeTime) :
    HasGaussianLaw (fun ω => normalizedBrownianBridge B T ω r) P := by
  classical
  let s := T * (r : ℝ≥0)
  let I : Finset ℝ≥0 := {s, T}
  let L : (I → ℝ) →L[ℝ] ℝ :=
    { toFun x := x ⟨s, by simp [I]⟩ - ((r : ℝ≥0) : ℝ) * x ⟨T, by simp [I]⟩
      map_add' x y := by simp; ring
      map_smul' c x := by simp; ring }
  exact (hB.isGaussianProcess.hasGaussianLaw I).map L

/-- At normalized time r, a Brownian bridge on the horizon T has Gaussian
variance T*r*(1-r). This uses the exact Brownian covariance without a
supremum-moment hypothesis. -/
theorem hasLaw_normalizedBrownianBridgePath_eval (hB : IsBrownianReal B P)
    (T : ℝ≥0) (r : BrownianBridgeTime) :
    HasLaw (fun p : C(BrownianBridgeTime, ℝ) => p r)
      (gaussianReal 0 (T * (r : ℝ≥0) * (1 - (r : ℝ≥0))))
      (P.map (normalizedBrownianBridgePath B T)) := by
  let hpre := hB.toIsPreBrownianReal
  have : IsProbabilityMeasure P := hpre.isGaussianProcess.isProbabilityMeasure
  let s := T * (r : ℝ≥0)
  let a := ((r : ℝ≥0) : ℝ)
  let X (ω : Ω) := normalizedBrownianBridge B T ω r
  have hX : HasGaussianLaw X P := hasGaussianLaw_normalizedBrownianBridge_eval hpre T r
  have hs : s ≤ T := mul_le_of_le_one_right zero_le r.property.2
  have hLp (t : ℝ≥0) : MemLp (B t) 2 P := (hpre.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hM : MemLp (fun ω => a * B T ω) 2 P := (hLp T).const_mul a
  have hmean : (∫ ω, X ω ∂P) = 0 := by
    change (∫ ω, B s ω - a * B T ω ∂P) = 0
    rw [integral_sub (hpre.integrable_eval s) ((hpre.integrable_eval T).const_mul a),
      integral_const_mul, hpre.integral_eval, hpre.integral_eval, mul_zero, sub_zero]
  have hvar : Var[X; P] = ((T * (r : ℝ≥0) * (1 - (r : ℝ≥0)) : ℝ≥0) : ℝ) := by
    rw [← covariance_self hX.aemeasurable]
    change cov[fun ω => B s ω - a * B T ω, fun ω => B s ω - a * B T ω; P] = _
    simp only [covariance_fun_sub_fun_sub (hLp s) hM (hLp s) hM,
      covariance_const_mul_left, covariance_const_mul_right, hpre.covariance_eval,
      min_eq_left hs, min_eq_right hs, min_self, NNReal.coe_mul, NNReal.coe_sub r.property.2,
      NNReal.coe_one, s, a]
    ring
  have hpath : AEMeasurable (normalizedBrownianBridgePath B T) P :=
    aemeasurable_normalizedBrownianBridgePath hB T
  have hEval := ContinuousMap.measurable_eval (Y := ℝ) r
  have heq : ((fun p : C(BrownianBridgeTime, ℝ) => p r) ∘ normalizedBrownianBridgePath B T) =ᵐ[P] X :=
    (normalizedBrownianBridgePath_ae_eq hB T).mono fun _ he => congrFun he r
  refine ⟨hEval.aemeasurable, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable hEval.aemeasurable hpath, Measure.map_congr heq,
    hX.map_eq_gaussianReal, hmean, hvar, Real.toNNReal_coe]

private noncomputable def firstHalfBridgeAverage (β : C(BrownianBridgeTime, ℝ)) : ℝ :=
  2 * ∫ r in (0 : ℝ)..(1 / 2), β (scalarBridgeTimeAt r)

private theorem measurable_firstHalfBridgeAverage : Measurable firstHalfBridgeAverage := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 (1 / 2))
  have h : Continuous (fun p : C(BrownianBridgeTime, ℝ) × ℝ => p.1 (scalarBridgeTimeAt p.2)) :=
    continuous_eval.comp (continuous_fst.prodMk (continuous_scalarBridgeTimeAt.comp continuous_snd))
  refine measurable_const.mul ?_
  simp only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact (h.measurable.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

private theorem integrable_exp_firstHalfBridgeAverage (hB : IsBrownianReal B P) (T : ℝ≥0) :
    Integrable (fun β => Real.exp (firstHalfBridgeAverage β))
      (P.map (normalizedBrownianBridgePath B T)) := by
  have : IsProbabilityMeasure P := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  let μ := P.map (normalizedBrownianBridgePath B T)
  have : IsFiniteMeasure μ := Measure.isFiniteMeasure_map P _
  let ν : Measure ℝ := volume.restrict (Ioc 0 (1 / 2))
  let f (p : C(BrownianBridgeTime, ℝ) × ℝ) := Real.exp (p.1 (scalarBridgeTimeAt p.2))
  have hf : Continuous f := Real.continuous_exp.comp (continuous_eval.comp
    (continuous_fst.prodMk (continuous_scalarBridgeTimeAt.comp continuous_snd)))
  have hmoment (r : ℝ) : ∫⁻ β, ENNReal.ofReal (f (β, r)) ∂μ ≤ ENNReal.ofReal (Real.exp ((T : ℝ) / 2)) := by
    let s := scalarBridgeTimeAt r
    let v := T * (s : ℝ≥0) * (1 - (s : ℝ≥0))
    have hlaw : HasLaw (fun β : C(BrownianBridgeTime, ℝ) => β s) (gaussianReal 0 v) μ :=
      hasLaw_normalizedBrownianBridgePath_eval hB T s
    have hInt : Integrable (fun β : C(BrownianBridgeTime, ℝ) => f (β, r)) μ := by
      simpa only [f, ← show s = scalarBridgeTimeAt r from rfl, Function.comp_def, one_mul] using
        hlaw.integrable_comp (integrable_exp_mul_gaussianReal (μ := 0) (v := v) 1)
    have hm : (∫ β, f (β, r) ∂μ) = Real.exp ((v : ℝ) / 2) := by
      simpa only [mgf, one_mul, mul_zero, zero_add, one_pow, mul_one] using mgf_gaussianReal hlaw 1
    have hv : v ≤ T := (mul_le_of_le_one_right zero_le (tsub_le_self : (1 : ℝ≥0) - (s : ℝ≥0) ≤ 1)).trans
      (mul_le_of_le_one_right zero_le s.property.2)
    rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _ => (Real.exp_pos _).le), hm]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (show (v : ℝ) ≤ T from hv) (by norm_num)))
  have hfInt : Integrable f (μ.prod ν) := by
    refine ⟨hf.measurable.aestronglyMeasurable, ?_⟩
    have he (p) : ‖f p‖ₑ = ENNReal.ofReal (f p) := Real.enorm_eq_ofReal (Real.exp_pos _).le
    simp only [hasFiniteIntegral_iff_enorm, he]
    rw [lintegral_prod_symm' _ hf.measurable.ennreal_ofReal]
    refine (lintegral_mono hmoment).trans_lt ?_
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν univ)
  have hg : Integrable (fun β => 2 * ∫ r in (0 : ℝ)..(1 / 2), f (β, r)) μ := by
    simpa only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] using
      hfInt.integral_prod_left.const_mul (2 : ℝ)
  apply hg.mono (Real.continuous_exp.measurable.comp measurable_firstHalfBridgeAverage).aestronglyMeasurable
  filter_upwards with β
  have hJ : Real.exp (firstHalfBridgeAverage β) ≤ 2 * ∫ r in (0 : ℝ)..(1 / 2), f (β, r) :=
    exp_two_mul_halfIntervalIntegral_le (β.continuous.comp continuous_scalarBridgeTimeAt)
  change ‖Real.exp (firstHalfBridgeAverage β)‖ ≤ ‖2 * ∫ r in (0 : ℝ)..(1 / 2), f (β, r)‖
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg ((Real.exp_pos _).le.trans hJ)]
  exact hJ

private noncomputable def gaussianBridgeBound (b : ℝ) (T : ℝ≥0) : ℝ :=
  (Real.sqrt (2 * Real.pi * (T : ℝ)))⁻¹ * Real.exp ((T : ℝ) / 2 + |(b - 1 / 2) * (T : ℝ)|)

private theorem gaussianPDFReal_mul_exp_negMin_le (b : ℝ) (T : ℝ≥0) (hT : 0 < T) (u : ℝ) :
    gaussianPDFReal 0 T u * Real.exp (-min (u + (b - 1 / 2) * (T : ℝ)) 0) ≤ gaussianBridgeBound b T := by
  let t : ℝ := T
  let c := (b - 1 / 2) * t
  have hden : 0 < 2 * t := mul_pos (by norm_num) (show 0 < t from hT)
  have hmin : -(|u| + |c|) ≤ min (u + c) 0 := by
    apply le_min
    · linarith only [neg_abs_le u, neg_abs_le c]
    · linarith only [abs_nonneg u, abs_nonneg c]
  have hsq : |u| - t / 2 ≤ u ^ 2 / (2 * t) := (le_div_iff₀ hden).mpr <| by
    nlinarith only [sq_nonneg (|u| - t), sq_abs u]
  simp only [gaussianPDFReal_def, sub_zero]
  rw [mul_assoc, ← Real.exp_add, gaussianBridgeBound]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (inv_nonneg.mpr (Real.sqrt_nonneg _))
  change -u ^ 2 / (2 * t) + -min (u + c) 0 ≤ t / 2 + |c|
  rw [neg_div]
  linarith only [hmin, hsq]

private noncomputable def scalarBridgeDensityBound (b : ℝ) (T : ℝ≥0)
    (β : C(BrownianBridgeTime, ℝ)) : ℝ :=
  (8 / (T : ℝ)) * gaussianBridgeBound b T * Real.exp (firstHalfBridgeAverage β)

private theorem scalarBridgeDensityBound_nonneg (b : ℝ) (T : ℝ≥0) (β : C(BrownianBridgeTime, ℝ)) :
    0 ≤ scalarBridgeDensityBound b T β := by
  unfold scalarBridgeDensityBound gaussianBridgeBound
  positivity

private theorem integrable_scalarBridgeDensityBound (hB : IsBrownianReal B P) (b : ℝ) (T : ℝ≥0) :
    Integrable (scalarBridgeDensityBound b T) (P.map (normalizedBrownianBridgePath B T)) :=
  (integrable_exp_firstHalfBridgeAverage hB T).const_mul _

private theorem scalarBridgeEndpointDensity_toReal_eq (b : ℝ) (T : ℝ≥0) (hT : 0 < T)
    (β : C(BrownianBridgeTime, ℝ)) (x : ℝ≥0) {z : ℝ} (hz : 0 < z) :
    (scalarBridgeEndpointDensity b T x β hT x.property z).toReal =
    let u := scalarBridgeEndpointInverse b T x β hT x.property z
    gaussianPDFReal 0 T u / scalarBridgeEndpointDeriv b T x β u := by
  simp only [scalarBridgeEndpointDensity, ite_eq_left hz, ENNReal.toReal_div, gaussianPDF_def]
  rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),
    ENNReal.toReal_ofReal (scalarBridgeEndpointDeriv_pos b T x β hT x.property _).le]

private theorem scalarBridgeEndpointDensity_toReal_le_bound (b : ℝ) (T : ℝ≥0) (hT : 0 < T)
    (β : C(BrownianBridgeTime, ℝ)) (x : ℝ≥0) (z : ℝ) :
    (scalarBridgeEndpointDensity b T x β hT x.property z).toReal ≤ scalarBridgeDensityBound b T β := by
  by_cases hz : 0 < z
  · rw [scalarBridgeEndpointDensity_toReal_eq b T hT β x hz]
    let u := scalarBridgeEndpointInverse b T x β hT x.property z
    let m := min (u + (b - 1 / 2) * (T : ℝ)) 0
    let a := firstHalfBridgeAverage β
    have hlow : (T : ℝ) / 8 * Real.exp (m - a) ≤ scalarBridgeEndpointDeriv b T x β u :=
      scalarBridgeEndpointDeriv_lower_bound b T x β x.property u
    have hpos : 0 < (T : ℝ) / 8 * Real.exp (m - a) :=
      mul_pos (div_pos (show (0 : ℝ) < T from hT) (by norm_num)) (Real.exp_pos _)
    change gaussianPDFReal 0 T u / scalarBridgeEndpointDeriv b T x β u ≤ _
    calc
      gaussianPDFReal 0 T u / scalarBridgeEndpointDeriv b T x β u
          ≤ gaussianPDFReal 0 T u / ((T : ℝ) / 8 * Real.exp (m - a)) :=
        div_le_div_of_nonneg_left (gaussianPDFReal_nonneg _ _ _) hpos hlow
      _ = (8 / (T : ℝ)) * (gaussianPDFReal 0 T u * Real.exp (-m)) * Real.exp a := by
        rw [div_eq_mul_inv, mul_inv_rev, ← Real.exp_neg, neg_sub, sub_eq_add_neg, Real.exp_add, inv_div]
        ring
      _ ≤ scalarBridgeDensityBound b T β := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left (gaussianPDFReal_mul_exp_negMin_le b T hT u)
          (div_nonneg (by norm_num) T.property)
  · simpa only [scalarBridgeEndpointDensity, ite_eq_right hz, ENNReal.toReal_zero] using
      scalarBridgeDensityBound_nonneg b T β

private theorem scalarBridgeEndpointDensity_lt_top (b : ℝ) (T : ℝ≥0) (hT : 0 < T)
    (β : C(BrownianBridgeTime, ℝ)) (x : ℝ≥0) (z : ℝ) :
    scalarBridgeEndpointDensity b T x β hT x.property z < ∞ := by
  by_cases hz : 0 < z
  · simp only [scalarBridgeEndpointDensity, ite_eq_left hz, gaussianPDF_def]
    rw [← ENNReal.ofReal_div_of_pos (scalarBridgeEndpointDeriv_pos b T x β hT x.property _)]
    exact ENNReal.ofReal_lt_top
  · simp only [scalarBridgeEndpointDensity, ite_eq_right hz, ENNReal.zero_lt_top]

private theorem continuous_scalarBridgeEndpointInverse_positive (b : ℝ) (T : ℝ≥0) (hT : 0 < T)
    (β : C(BrownianBridgeTime, ℝ)) :
    Continuous (fun p : ℝ≥0 × Ioi (0 : ℝ) =>
      scalarBridgeEndpointInverse b T p.1 β hT p.1.property p.2) := by
  let X := ℝ≥0 × Ioi (0 : ℝ)
  let H (p : X) := scalarBridgeEndpointInverse b T p.1 β hT p.1.property p.2
  let G (p : X) (u : ℝ) := scalarBridgeEndpoint b T p.1 β u
  let Y (p : X) := (p.2 : ℝ)
  have hY : Continuous Y := continuous_subtype_val.comp continuous_snd
  have hG (u : ℝ) : Continuous (fun p : X => G p u) := by
    have he (p : X) : G p u = (p.1 : ℝ) * Real.exp (u + (b - 1 / 2) * (T : ℝ)) +
        scalarBridgeEndpoint b T 0 β u := by
      simp [G, scalarBridgeEndpoint]
    simp_rw [he]
    exact ((continuous_subtype_val.comp continuous_fst).mul continuous_const).add continuous_const
  have hright (p : X) : G p (H p) = Y p := by
    have hp : Y p ∈ range (scalarBridgeEndpoint b T p.1 β) := by
      rw [range_scalarBridgeEndpoint b T p.1 β hT p.1.property]
      exact p.2.property
    obtain ⟨u, hu⟩ := hp
    have hleft : H p = u := by
      change scalarBridgeEndpointInverse b T p.1 β hT p.1.property (Y p) = u
      rw [← hu]
      exact scalarBridgeEndpointInverse_leftInverse b T p.1 β hT p.1.property u
    rw [hleft]
    exact hu
  have hmono (p : X) : StrictMono (G p) :=
    strictMono_scalarBridgeEndpoint b T p.1 β hT p.1.property
  have hlo (p : X) (u : ℝ) : u < H p ↔ G p u < Y p := by
    rw [← hright p]
    exact (hmono p).lt_iff_lt.symm
  have hhi (p : X) (u : ℝ) : H p < u ↔ Y p < G p u := by
    rw [← hright p]
    exact (hmono p).lt_iff_lt.symm
  apply continuous_iff_continuousAt.mpr
  intro p
  apply tendsto_order.mpr
  constructor
  · intro u hu
    have he : ∀ᶠ q in 𝓝 p, G q u < Y q := (isOpen_lt (hG u) hY).mem_nhds ((hlo p u).mp hu)
    exact he.mono fun q hq => (hlo q u).mpr hq
  · intro u hu
    have he : ∀ᶠ q in 𝓝 p, Y q < G q u := (isOpen_lt hY (hG u)).mem_nhds ((hhi p u).mp hu)
    exact he.mono fun q hq => (hhi q u).mpr hq

private theorem continuous_scalarBridgeEndpointDensity_toReal_positive (b : ℝ) (T : ℝ≥0) (hT : 0 < T)
    (β : C(BrownianBridgeTime, ℝ)) :
    Continuous (fun p : ℝ≥0 × Ioi (0 : ℝ) =>
      (scalarBridgeEndpointDensity b T p.1 β hT p.1.property p.2).toReal) := by
  let X := ℝ≥0 × Ioi (0 : ℝ)
  let H (p : X) := scalarBridgeEndpointInverse b T p.1 β hT p.1.property p.2
  have hH : Continuous H := continuous_scalarBridgeEndpointInverse_positive b T hT β
  have hpdf : Continuous (gaussianPDFReal 0 T) := by
    rw [gaussianPDFReal_def]
    fun_prop
  have he (p : X) : scalarBridgeEndpointDeriv b T p.1 β (H p) =
      (p.1 : ℝ) * Real.exp (H p + (b - 1 / 2) * (T : ℝ)) + scalarBridgeEndpointDeriv b T 0 β (H p) := by
    simp [scalarBridgeEndpointDeriv]
  have hD : Continuous (fun p : X => scalarBridgeEndpointDeriv b T p.1 β (H p)) := by
    simp_rw [he]
    have hE := Real.continuous_exp.comp (hH.add (continuous_const (y := (b - 1 / 2) * (T : ℝ))))
    exact ((continuous_subtype_val.comp continuous_fst).mul hE).add
      ((continuous_scalarBridgeEndpointDeriv b T 0 β).comp hH)
  have hQ (p : X) : (scalarBridgeEndpointDensity b T p.1 β hT p.1.property p.2).toReal =
      gaussianPDFReal 0 T (H p) / scalarBridgeEndpointDeriv b T p.1 β (H p) :=
    scalarBridgeEndpointDensity_toReal_eq b T hT β p.1 p.2.property
  simp_rw [hQ]
  exact (hpdf.comp hH).div hD (fun p => (scalarBridgeEndpointDeriv_pos b T p.1 β hT p.1.property (H p)).ne')

private theorem measurable_scalarBridgeEndpointDensity_bridge (b : ℝ) (T : ℝ≥0) (hT : 0 < T)
    (x : ℝ≥0) (z : ℝ) : Measurable (fun β : C(BrownianBridgeTime, ℝ) =>
      scalarBridgeEndpointDensity b T x β hT x.property z) :=
  (measurable_scalarBridgeEndpointDensity_startValueBridge b T hT).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))

private theorem scalarAffineTransitionDensity_eq_integral (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) (T : ℝ≥0) (hT : 0 < T) (x : ℝ≥0) (z : ℝ) :
    scalarAffineTransitionDensity D b T hT x z =
      ∫ β, (scalarBridgeEndpointDensity b T x β hT x.property z).toReal
        ∂(P.map (normalizedBrownianBridgePath (D.B 0) T)) :=
  (integral_toReal (measurable_scalarBridgeEndpointDensity_bridge b T hT x z).aemeasurable
    (ae_of_all _ fun β => scalarBridgeEndpointDensity_lt_top b T hT β x z)).symm

/-- At fixed positive time, the explicit real transition density is jointly
continuous for all nonnegative starts and positive terminal values. -/
theorem continuous_scalarAffineTransitionDensity_positive (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) (T : ℝ≥0) (hT : 0 < T) :
    Continuous (fun p : ℝ≥0 × Ioi (0 : ℝ) => scalarAffineTransitionDensity D b T hT p.1 p.2) := by
  simp_rw [scalarAffineTransitionDensity_eq_integral D b T hT]
  apply continuous_of_dominated (bound := scalarBridgeDensityBound b T)
  · intro p
    exact (measurable_scalarBridgeEndpointDensity_bridge b T hT p.1 p.2).ennreal_toReal.aestronglyMeasurable
  · intro p
    exact ae_of_all _ fun β => by simpa only [Real.norm_of_nonneg ENNReal.toReal_nonneg] using
      scalarBridgeEndpointDensity_toReal_le_bound b T hT β p.1 p.2
  · exact integrable_scalarBridgeDensityBound (D.brownian 0) b T
  · exact ae_of_all _ (continuous_scalarBridgeEndpointDensity_toReal_positive b T hT)

/-- The fixed-time density is bounded uniformly over all nonnegative starts
and all real terminal values. -/
theorem bounded_scalarAffineTransitionDensity (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) (T : ℝ≥0) (hT : 0 < T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (x : ℝ≥0) (z : ℝ), scalarAffineTransitionDensity D b T hT x z ≤ M := by
  let μ := P.map (normalizedBrownianBridgePath (D.B 0) T)
  have hb := integrable_scalarBridgeDensityBound (D.brownian 0) b T
  refine ⟨∫ β, scalarBridgeDensityBound b T β ∂μ,
    integral_nonneg (scalarBridgeDensityBound_nonneg b T), ?_⟩
  intro x z
  rw [scalarAffineTransitionDensity_eq_integral D b T hT]
  have hle := scalarBridgeEndpointDensity_toReal_le_bound b T hT (x := x) (z := z)
  have hm := (measurable_scalarBridgeEndpointDensity_bridge b T hT x z).ennreal_toReal.aestronglyMeasurable (μ := μ)
  have hInt : Integrable (fun β => (scalarBridgeEndpointDensity b T x β hT x.property z).toReal) μ :=
    hb.mono hm (ae_of_all _ fun β => by
      simpa only [Real.norm_of_nonneg ENNReal.toReal_nonneg,
        Real.norm_of_nonneg (scalarBridgeDensityBound_nonneg b T β)] using hle β)
  exact integral_mono hInt hb hle

end ISDE.Finite
