import ISDE.Finite.ScalarAffineFlow
import ISDE.Finite.ScalarBrownianMoments
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul

/-! Polynomial moments of the immigration part of the actual scalar flow. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem pow_half_setIntegral_le (T : ℝ≥0) (hT : 0 < T) {q : ℝ → ℝ}
    (hq : Continuous q) (hpos : ∀ r, 0 ≤ q r) (n : ℕ) :
    ((1/2) * (∫ r in Ioc 0 (T : ℝ), q r))^n ≤
      ((T : ℝ)/2)^n * (T : ℝ)⁻¹ * ∫ r in Ioc 0 (T : ℝ), q r^n := by
  have hT' : 0 < (T : ℝ) := hT
  have h := (convexOn_pow (𝕜 := ℝ) n).map_set_average_le (continuousOn_pow n) isClosed_Ici
    (by rw [Real.volume_Ioc, sub_zero]; exact ENNReal.ofReal_ne_zero_iff.mpr hT')
    (measure_Ioc_lt_top (μ := volume)).ne (Eventually.of_forall hpos)
    (hq.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((hq.pow n).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  simp only [setAverage_eq, Real.volume_real_Ioc_of_le T.coe_nonneg, sub_zero, smul_eq_mul,
    Function.comp_def] at h
  have he : (T : ℝ)/2 * (T : ℝ)⁻¹ = 1/2 := by field_simp [hT'.ne']
  have h' := mul_le_mul_of_nonneg_left h (pow_nonneg (by positivity : 0 ≤ (T : ℝ)/2) n)
  rwa [← mul_pow, ← mul_assoc ((T : ℝ)/2), he, ← mul_assoc] at h'

set_option maxHeartbeats 1500000 in
/-- The actual affine translation has finite polynomial moments at every finite time. -/
theorem integrable_scalarAffineOffset_pow (D : SourceBrownianBasis 1 Ω P) (b : ℝ) (T : ℝ≥0) (n : ℕ) :
    Integrable (fun w => scalarAffineProcess b 0 (D.B 0) T w ^ n) P := by
  by_cases hn : n = 0
  · simp [hn]
  obtain rfl | hT := eq_or_lt_of_le (zero_le (a := T))
  · exact (integrable_const ((0 : ℝ)^n)).congr
      ((ae_scalarAffineProcess_initial b 0 (D.brownian 0).cont
        (D.brownian 0).eval_zero_ae_eq_zero).symm.mono fun _ hw => congrArg (· ^ n) hw)
  let B := D.B 0
  let E (t : ℝ≥0) (w : Ω) := scalarAffineExp b (fun r => B r w) t
  let K (t : ℝ≥0) (w : Ω) := (E t w)⁻¹
  let H (z : ℝ × Ω) : ℝ := E T z.2 * horizonIntegrand K T z
  have hE (t : ℝ≥0) : StronglyMeasurable (E t) := by
    exact Real.continuous_exp.comp_stronglyMeasurable
      (((D.adapted 0 t).mono (D.filtration.le t)).add stronglyMeasurable_const)
  have hKa : StronglyAdapted D.filtration K := by
    intro t
    exact ((Real.continuous_exp.comp_stronglyMeasurable
      ((D.adapted 0 t).add stronglyMeasurable_const)).measurable.inv).stronglyMeasurable
  have hKc : ∀ᵐ w ∂P, Continuous (fun t => K t w) := by
    filter_upwards [(D.brownian 0).cont] with w hc
    exact (continuous_scalarAffineExp b hc).inv₀ fun t => (scalarAffineExp_pos b _ t).ne'
  have hHm : AEStronglyMeasurable H (volume.prod P) :=
    (((hE T).measurable.comp measurable_snd).stronglyMeasurable.aestronglyMeasurable).mul
      (horizonIntegrand_aestronglyMeasurable_of_continuous_adapted D.filtration K hKa hKc T)
  have hform (r : ℝ) (w : Ω) (hr : r ∈ Ioc 0 (T : ℝ)) :
      H (r,w) = Real.exp (B T w-B r.toNNReal w+(b-1/2)*((T : ℝ)-r)) := by
    have hm : (r,w) ∈ itoTimeWindow T := hr
    simp only [H, horizonIntegrand, indicator_of_mem hm, K, E, scalarAffineExp, ← Real.exp_neg,
      ← Real.exp_add, Real.coe_toNNReal _ hr.1.le]
    congr 1
    ring
  have hzero (r : ℝ) (w : Ω) (hr : r ∉ Ioc 0 (T : ℝ)) : H (r,w) = 0 := by
    have hm : (r,w) ∉ itoTimeWindow T := hr
    simp only [H, horizonIntegrand, indicator_of_notMem hm, mul_zero]
  let M := Real.exp ((n : ℝ)*(|b-1/2|+(n : ℝ)/2)*(T : ℝ))
  have hI : Integrable (fun z => H z ^ n) (volume.prod P) := by
    have hM := (hHm.pow n).norm.integral_prod_right'
    have hpt (r : ℝ) (hr : r ∈ Ioc 0 (T : ℝ)) :
        HasLaw (fun w => B T w - B r.toNNReal w) (gaussianReal 0 (((T : ℝ)-r).toNNReal)) P := by
      have hn : nndist (T : ℝ) (r.toNNReal : ℝ) = ((T : ℝ)-r).toNNReal := by
        apply NNReal.eq
        rw [Real.nndist_eq, Real.coe_nnabs, Real.coe_toNNReal _ hr.1.le,
          abs_of_nonneg (sub_nonneg.mpr hr.2), Real.coe_toNNReal _ (sub_nonneg.mpr hr.2)]
      rw [← hn]
      exact (D.brownian 0).hasLaw_sub T r.toNNReal
    have hex (r : ℝ) (hr : r ∈ Ioc 0 (T : ℝ)) :
        (fun w => H (r,w)^n) = (fun w => Real.exp ((n : ℝ)*(B T w - B r.toNNReal w))) *
          fun _ => Real.exp ((n : ℝ)*(b-1/2)*((T : ℝ)-r)) := by
      funext w
      rw [hform r w hr, ← Real.exp_nat_mul, Pi.mul_apply, ← Real.exp_add]
      congr 1
      ring
    apply (integrable_prod_iff (hHm.pow n)).mpr
    constructor
    · apply Eventually.of_forall
      intro r
      change Integrable (fun w => H (r,w)^n) P
      by_cases hr : r ∈ Ioc 0 (T : ℝ)
      · rw [hex r hr]
        have hg : Integrable (fun w => Real.exp ((n : ℝ)*(B T w - B r.toNNReal w))) P := by
          apply (mgf_pos_iff (t := (n : ℝ))).mp
          rw [mgf_gaussianReal (hpt r hr)]
          positivity
        exact hg.mul_const _
      · simp [fun w => hzero r w hr, hn]
    · have hdom : Integrable ((Ioc 0 (T : ℝ)).indicator (fun _ => M)) volume :=
        (integrableOn_const (measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc
      apply hdom.mono' hM
      filter_upwards with r
      change ‖∫ w, ‖H (r,w)^n‖ ∂P‖ ≤ _
      have hH (w : Ω) : 0 ≤ H (r,w) := by
        by_cases hr : r ∈ Ioc 0 (T : ℝ)
        · rw [hform r w hr]; positivity
        · rw [hzero r w hr]
      have hnn (w : Ω) : ‖H (r,w)^n‖ = H (r,w)^n := Real.norm_of_nonneg (pow_nonneg (hH w) _)
      rw [show (fun w => ‖H (r,w)^n‖) = (fun w => H (r,w)^n) from funext hnn,
        Real.norm_of_nonneg (integral_nonneg fun w => pow_nonneg (hH w) _)]
      by_cases hr : r ∈ Ioc 0 (T : ℝ)
      · rw [indicator_of_mem hr, hex r hr]
        change (∫ w, Real.exp ((n : ℝ)*(B T w-B r.toNNReal w)) *
          Real.exp ((n : ℝ)*(b-1/2)*((T : ℝ)-r)) ∂P) ≤ M
        rw [integral_mul_const]
        change mgf (fun w => B T w - B r.toNNReal w) P (n : ℝ) *
          Real.exp ((n : ℝ)*(b-1/2)*((T : ℝ)-r)) ≤ M
        rw [mgf_gaussianReal (hpt r hr), ← Real.exp_add, Real.coe_toNNReal _ (sub_nonneg.mpr hr.2)]
        apply Real.exp_le_exp.mpr
        have h1 : (b-1/2+(n : ℝ)/2)*((T : ℝ)-r) ≤
            (|b-1/2|+(n : ℝ)/2)*((T : ℝ)-r) := by
          apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hr.2)
          linarith [le_abs_self (b-1/2)]
        have h2 : (|b-1/2|+(n : ℝ)/2)*((T : ℝ)-r) ≤ (|b-1/2|+(n : ℝ)/2)*(T : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith [hr.1]
        have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (Nat.cast_nonneg n : 0 ≤ (n : ℝ))
        nlinarith
      · rw [indicator_of_notMem hr]
        simp [fun w => hzero r w hr, hn]
  have hA := hI.integral_prod_right.const_mul (((T : ℝ)/2)^n * (T : ℝ)⁻¹)
  have hXm : AEStronglyMeasurable (scalarAffineProcess b 0 (D.B 0) T) P :=
    ((stronglyAdapted_scalarAffineProcess b 0 (D.adapted 0) T).mono (D.filtration.le T)).aestronglyMeasurable
  apply hA.mono' (hXm.pow n)
  filter_upwards [(D.brownian 0).cont] with w hw
  let q (r : ℝ) := E T w * (E r.toNNReal w)⁻¹
  have hq : Continuous q := continuous_const.mul
    (((continuous_scalarAffineExp b hw).inv₀ fun t => (scalarAffineExp_pos b _ t).ne').comp
      continuous_real_toNNReal)
  have hqn (r : ℝ) : 0 ≤ q r := mul_nonneg (scalarAffineExp_pos b _ T).le
    (inv_nonneg.mpr (scalarAffineExp_pos b _ r.toNNReal).le)
  have hrewrite : scalarAffineProcess b 0 B T w = (1/2) * ∫ r in Ioc 0 (T : ℝ), q r := by
    rw [scalarAffineProcess_eq_flow b 0 B T w hw, scalarAffineFlow, scalarAffinePrimitive, zero_add,
      intervalIntegral.integral_of_le T.coe_nonneg, integral_const_mul]
    change E T w * (1/2*(∫ r in Ioc 0 (T : ℝ), (E r.toNNReal w)⁻¹)) = _
    ring
  have hsq (r : ℝ) : H (r,w)^n = (Ioc 0 (T : ℝ)).indicator (fun r => q r^n) r := by
    by_cases hr : r ∈ Ioc 0 (T : ℝ)
    · have hm : (r,w) ∈ itoTimeWindow T := hr
      simp [H, horizonIntegrand, indicator_of_mem hm, hr, K, q]
    · simp [hzero r w hr, hr, hn]
  have hnorm : ‖scalarAffineProcess b 0 B T w ^ n‖ = scalarAffineProcess b 0 B T w ^ n :=
    Real.norm_of_nonneg (pow_nonneg (by rw [hrewrite]; exact mul_nonneg (by norm_num) (integral_nonneg hqn)) _)
  change ‖scalarAffineProcess b 0 B T w^n‖ ≤ ((T : ℝ)/2)^n * (T : ℝ)⁻¹ * ∫ r, H (r,w)^n
  rw [hnorm, hrewrite]
  simp_rw [hsq, integral_indicator measurableSet_Ioc]
  exact pow_half_setIntegral_le T hT hq hqn n

/-- The affine translation's second moment as an L² statement. -/
theorem memLp_scalarAffineOffset (D : SourceBrownianBasis 1 Ω P) (b : ℝ) (T : ℝ≥0) :
    MemLp (scalarAffineProcess b 0 (D.B 0) T) 2 P := by
  apply (memLp_two_iff_integrable_sq (μ := P)
    (((stronglyAdapted_scalarAffineProcess b 0 (D.adapted 0) T).mono (D.filtration.le T)).aestronglyMeasurable)).mpr
  exact integrable_scalarAffineOffset_pow D b T 2

end ISDE.Finite
