import ISDE.HuaPickrellBesselAnalysis
import CauchyMoments.BesselInfinityBound
import CauchyMoments.BesselZeroBound
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! The one-point intensity has infinite trace at either side of zero.
The adjacent Bessel energy controls the diagonal after the reciprocal
change of variable in Qiu's kernel. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace ISDE

open CauchyMoments

noncomputable section

private theorem hasDerivAt_realBesselJ_succ_full (a t : ℝ) (ha : -1 < a) (ht : 0 < t) :
    HasDerivAt (realBesselJ (a + 1))
      (realBesselJ a t - (a + 1) / t * realBesselJ (a + 1) t) t := by
  have h := hasDerivAt_realBesselJ (a + 1) t ht
  rw [show a + 1 + 1 = a + 2 by ring] at h
  have hrec := besselJ_recurrence_real_full a t ha ht
  convert h using 1
  linear_combination (norm := ring_nf) hrec

private theorem hasDerivAt_adjacentBesselEnergy_full (a t : ℝ) (ha : -1 < a) (ht : 0 < t) :
    HasDerivAt (adjacentBesselEnergy a)
      ((2 * a + 1) * realBesselJ a t * realBesselJ (a + 1) t / t) t := by
  have hf := hasDerivAt_realBesselJ a t ht
  have hg := hasDerivAt_realBesselJ_succ_full a t ha ht
  have h := ((hasDerivAt_id t).mul ((hf.pow 2).add (hg.pow 2))).sub
    ((hf.mul hg).const_mul (2 * a + 1))
  convert h using 1
  · funext x
    dsimp [adjacentBesselEnergy]
    ring
  · dsimp
    field_simp [ht.ne']
    ring

private theorem bessel_product_abs_le_half_energy (f g : ℝ) :
    |f * g| ≤ (f ^ 2 + g ^ 2) / 2 := by
  rw [abs_mul]
  nlinarith only [sq_nonneg (|f| - |g|), sq_abs f, sq_abs g]

private theorem adjacentBesselEnergy_lower_full (a t : ℝ) (ht : |2 * a + 1| ≤ t) :
    t / 2 * ((realBesselJ a t) ^ 2 + (realBesselJ (a + 1) t) ^ 2) ≤
      adjacentBesselEnergy a t := by
  let f := realBesselJ a t
  let g := realBesselJ (a + 1) t
  have hf : (2 * a + 1) * (f * g) ≤ t / 2 * (f ^ 2 + g ^ 2) := by
    calc
      _ ≤ |(2 * a + 1) * (f * g)| := le_abs_self _
      _ = |2 * a + 1| * |f * g| := abs_mul _ _
      _ ≤ t * ((f ^ 2 + g ^ 2) / 2) :=
        mul_le_mul ht (bessel_product_abs_le_half_energy f g)
          (abs_nonneg _) ((abs_nonneg _).trans ht)
      _ = _ := by ring
  change t / 2 * (f ^ 2 + g ^ 2) ≤ t * (f ^ 2 + g ^ 2) - (2 * a + 1) * f * g
  linarith only [show (2 * a + 1) * f * g ≤ t / 2 * (f ^ 2 + g ^ 2) by
    simpa only [mul_assoc] using hf]


private def weightedBesselEnergy (a b t : ℝ) : ℝ :=
  Real.exp (b / t) * adjacentBesselEnergy a t

private theorem hasDerivAt_weightedBesselEnergy (a b t : ℝ) (ha : -1 < a) (ht : 0 < t) :
    HasDerivAt (weightedBesselEnergy a b)
      (Real.exp (b / t) *
        ((t * ((2 * a + 1) * (realBesselJ a t * realBesselJ (a + 1) t)) -
          b * adjacentBesselEnergy a t) / t ^ 2)) t := by
  have h := (((hasDerivAt_inv ht.ne').const_mul b).exp).mul
    (hasDerivAt_adjacentBesselEnergy_full a t ha ht)
  convert h using 1
  · funext x
    rfl
  · field_simp [ht.ne']
    ring

private theorem abs_adjacentBesselEnergy_scaled_deriv_le (a t : ℝ) (ht : 0 < t)
    (hct : |2 * a + 1| ≤ t) :
    |t * ((2 * a + 1) * (realBesselJ a t * realBesselJ (a + 1) t))| ≤
      |2 * a + 1| * adjacentBesselEnergy a t := by
  let f := realBesselJ a t
  let g := realBesselJ (a + 1) t
  have hE : t * |f * g| ≤ adjacentBesselEnergy a t := by
    calc
      _ ≤ t * ((f ^ 2 + g ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left (bessel_product_abs_le_half_energy f g) ht.le
      _ = t / 2 * (f ^ 2 + g ^ 2) := by ring
      _ ≤ _ := adjacentBesselEnergy_lower_full a t hct
  calc
    _ = |2 * a + 1| * (t * |f * g|) := by
      change |t * ((2 * a + 1) * (f * g))| = _
      simp only [abs_mul, abs_of_pos ht]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hE (abs_nonneg _)

private theorem weightedBesselLowerEnergy_monotoneOn (a R : ℝ) (ha : -1 < a)
    (hR : 0 < R) (hcR : |2 * a + 1| ≤ R) :
    MonotoneOn (weightedBesselEnergy a (-|2 * a + 1|)) (Ici R) := by
  have hd (t : ℝ) (ht : R ≤ t) :=
    hasDerivAt_weightedBesselEnergy a (-|2 * a + 1|) t ha (hR.trans_le ht)
  apply monotoneOn_of_deriv_nonneg (convex_Ici R)
  · intro t ht
    exact (hd t ht).continuousAt.continuousWithinAt
  · intro t ht
    exact (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    have htR : R ≤ t := interior_subset ht
    have hb := (abs_le.mp (abs_adjacentBesselEnergy_scaled_deriv_le a t
      (hR.trans_le htR) (hcR.trans htR))).1
    rw [(hd t htR).deriv]
    exact mul_nonneg (Real.exp_pos _).le (div_nonneg (by linarith only [hb]) (sq_nonneg _))

private theorem weightedBesselUpperEnergy_antitoneOn (a R : ℝ) (ha : -1 < a)
    (hR : 0 < R) (hcR : |2 * a + 1| ≤ R) :
    AntitoneOn (weightedBesselEnergy a |2 * a + 1|) (Ici R) := by
  have hd (t : ℝ) (ht : R ≤ t) :=
    hasDerivAt_weightedBesselEnergy a |2 * a + 1| t ha (hR.trans_le ht)
  apply antitoneOn_of_deriv_nonpos (convex_Ici R)
  · intro t ht
    exact (hd t ht).continuousAt.continuousWithinAt
  · intro t ht
    exact (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    have htR : R ≤ t := interior_subset ht
    have hb := (abs_le.mp (abs_adjacentBesselEnergy_scaled_deriv_le a t
      (hR.trans_le htR) (hcR.trans htR))).2
    rw [(hd t htR).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb) (sq_nonneg _))

private theorem inv_bessel_wronskian (f g : ℝ → ℝ) (x : ℝ) (hx : 0 < x)
    (hf : DifferentiableAt ℝ f x⁻¹) (hg : DifferentiableAt ℝ g x⁻¹) :
    let P := fun t : ℝ => t ^ (-(1 / 2 : ℝ)) * f t⁻¹
    let Q := fun t : ℝ => t ^ (-(1 / 2 : ℝ)) * g t⁻¹
    deriv P x * Q x - P x * deriv Q x =
      (deriv g x⁻¹ * f x⁻¹ - g x⁻¹ * deriv f x⁻¹) / x ^ 3 := by
  dsimp only
  have hw := (hasDerivAt_id x).rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hx.ne')
  have hi := hasDerivAt_inv hx.ne'
  have hp := (hw.mul (hf.hasDerivAt.comp x hi)).deriv
  have hq := (hw.mul (hg.hasDerivAt.comp x hi)).deriv
  have hsquare : (x ^ (-(1 / 2 : ℝ))) ^ 2 = x⁻¹ := by
    rw [← Real.rpow_two, ← Real.rpow_mul hx.le,
      show -(1 / 2 : ℝ) * 2 = -1 by ring, Real.rpow_neg_one]
  change deriv (fun t : ℝ => t ^ (-(1 / 2 : ℝ)) * f t⁻¹) x = _ at hp
  change deriv (fun t : ℝ => t ^ (-(1 / 2 : ℝ)) * g t⁻¹) x = _ at hq
  rw [hp, hq]
  calc
    _ = (x ^ (-(1 / 2 : ℝ))) ^ 2 / x ^ 2 *
        (deriv g x⁻¹ * f x⁻¹ - g x⁻¹ * deriv f x⁻¹) := by
      dsimp
      ring
    _ = _ := by rw [hsquare]; field_simp

/-- The exact positive diagonal of the corrected kernel, over the full
parameter range, in terms of the adjacent Bessel energy. -/
theorem huaPickrellBesselKernel_diagonal_eq_adjacentBesselEnergy
    (s x : ℝ) (hs : (-1 / 2 : ℝ) < s) (hx : 0 < x) :
    huaPickrellBesselKernel s x x = adjacentBesselEnergy (s - 1 / 2) x⁻¹ / (2 * x ^ 2) := by
  let a := s - 1 / 2
  let A := (2 : ℝ) ^ (2 * s - 1 / 2) * Real.Gamma (s + 1 / 2)
  let B := (2 : ℝ) ^ (2 * s + 1 / 2) * Real.Gamma (s + 3 / 2)
  let f := realBesselJ a
  let g := realBesselJ (a + 1)
  let P := fun t : ℝ => t ^ (-(1 / 2 : ℝ)) * f t⁻¹
  let Q := fun t : ℝ => t ^ (-(1 / 2 : ℝ)) * g t⁻¹
  have ha : -1 < a := by dsimp [a]; linarith
  have hOrder : a + 1 = s + 1 / 2 := by dsimp [a]; ring
  have hP : huaPickrellBesselY1 s =ᶠ[𝓝 x] fun t => A * P t := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    rw [huaPickrellBesselY1_eq_besselLimitP s t ht]
    simp only [besselLimitP, A, P, f, a, mul_assoc]
  have hQ : huaPickrellBesselY2 s =ᶠ[𝓝 x] fun t => B * Q t := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    rw [huaPickrellBesselY2_eq_besselLimitQ s t ht]
    simp only [besselLimitQ, B, Q, g, hOrder, mul_assoc]
  have hf := hasDerivAt_realBesselJ a x⁻¹ (inv_pos.mpr hx)
  have hg := hasDerivAt_realBesselJ_succ_full a x⁻¹ ha (inv_pos.mpr hx)
  have hw : deriv P x * Q x - P x * deriv Q x =
      (deriv g x⁻¹ * f x⁻¹ - g x⁻¹ * deriv f x⁻¹) / x ^ 3 :=
    inv_bessel_wronskian f g x hx hf.differentiableAt hg.differentiableAt
  have hCoeff : huaPickrellBesselCoefficient s * A * B = 1 / 2 :=
    huaPickrellBesselCoefficient_mul_factors s (by linarith)
  rw [huaPickrellBesselKernel_diagonal, hP.deriv_eq, hQ.deriv_eq, hP.eq_of_nhds, hQ.eq_of_nhds,
    deriv_const_mul_field, deriv_const_mul_field]
  calc
    _ = huaPickrellBesselCoefficient s * A * B * (deriv P x * Q x - P x * deriv Q x) := by ring
    _ = _ := by
      rw [hCoeff, hw, hf.deriv, hg.deriv]
      change _ = adjacentBesselEnergy a x⁻¹ / (2 * x ^ 2)
      unfold adjacentBesselEnergy
      field_simp [hx.ne']
      ring

private theorem exists_realBesselJ_ne_zero_pos (a : ℝ) (ha : -1 < a) :
    ∃ t : ℝ, 0 < t ∧ realBesselJ a t ≠ 0 := by
  let F (t : ℝ) := Complex.regularizedHGFun 0 {(a : ℂ) + 1} (-((t : ℂ) / 2) ^ 2)
  have hF : Continuous F := (continuous_regularized0F1 _).comp
    (by fun_prop : Continuous (fun t : ℝ => -((t : ℂ) / 2) ^ 2))
  have hΓ : Complex.Gamma ((a : ℂ) + 1) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.ofReal_ne_zero]
    exact (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hF0 : F 0 ≠ 0 := by
    simpa [F, Complex.regularizedHGFun_zero, Complex.regularizedHGFunCoeff] using inv_ne_zero hΓ
  have hevent : ∀ᶠ t in 𝓝 (0 : ℝ), F t ≠ 0 := hF.continuousAt.eventually_ne hF0
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hevent
  let t := ε / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have htball : t ∈ Metric.ball 0 ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
    dsimp [t]
    linarith
  refine ⟨t, ht, ?_⟩
  rw [← Complex.ofReal_ne_zero, realBesselJ_coe a t ht, Complex.besselJ]
  exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl
    (div_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') (by norm_num)))) (hball htball)

private theorem analyticOnNhd_realBesselJ_pos (a : ℝ) :
    AnalyticOnNhd ℝ (realBesselJ a) (Ioi 0) := by
  intro t ht
  exact (Complex.analyticAt_besselJ (a : ℂ)
    (Complex.ofReal_mem_slitPlane.mpr ht)).re_ofReal

private theorem exists_realBesselJ_ne_zero_above (a R : ℝ) (ha : -1 < a) :
    ∃ T : ℝ, R ≤ T ∧ realBesselJ a T ≠ 0 := by
  by_contra! hfar
  let z := max R 0 + 1
  have hz₀ : 0 < z := by dsimp [z]; linarith [le_max_right R (0 : ℝ)]
  have hzR : R < z := by dsimp [z]; linarith [le_max_left R (0 : ℝ)]
  have hvanish : realBesselJ a =ᶠ[𝓝 z] 0 := by
    filter_upwards [eventually_gt_nhds hzR] with t ht
    exact hfar t ht.le
  have hVanishing := (analyticOnNhd_realBesselJ_pos a).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_Ioi (0 : ℝ)).isPreconnected (show z ∈ Ioi 0 from hz₀) hvanish
  obtain ⟨t, ht, hne⟩ := exists_realBesselJ_ne_zero_pos a ha
  exact hne (hVanishing ht)

private theorem exists_adjacentBesselEnergy_pos_lower (a : ℝ) (ha : -1 < a) :
    ∃ T E : ℝ, 0 < T ∧ 0 < E ∧ ∀ t ≥ T, E ≤ adjacentBesselEnergy a t := by
  let R := max 1 |2 * a + 1|
  obtain ⟨T, hRT, hJ⟩ := exists_realBesselJ_ne_zero_above a R ha
  have hT₀ : 0 < T := zero_lt_one.trans_le ((le_max_left _ _).trans hRT)
  have hcT : |2 * a + 1| ≤ T := (le_max_right _ _).trans hRT
  have hE₀ : 0 < adjacentBesselEnergy a T := by
    refine lt_of_lt_of_le ?_ (adjacentBesselEnergy_lower_full a T hcT)
    exact mul_pos (by positivity) (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hJ) (sq_nonneg _))
  refine ⟨T, weightedBesselEnergy a (-|2 * a + 1|) T, hT₀, mul_pos (Real.exp_pos _) hE₀, ?_⟩
  intro t ht
  have hmono := weightedBesselLowerEnergy_monotoneOn a T ha hT₀ hcT
  have ht₀ : 0 < t := hT₀.trans_le ht
  have hE : 0 ≤ adjacentBesselEnergy a t :=
    le_trans (by positivity) (adjacentBesselEnergy_lower_full a t (hcT.trans ht))
  calc
    _ ≤ weightedBesselEnergy a (-|2 * a + 1|) t := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
    _ ≤ _ := by
      apply mul_le_of_le_one_left hE
      exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (abs_nonneg _)) (hT₀.trans_le ht).le)


private theorem huaPickrellBesselKernel_diagonal_abs (s x : ℝ) :
    huaPickrellBesselKernel s x x = huaPickrellBesselKernel s |x| |x| := by
  rcases le_or_gt x 0 with hx | hx
  · rw [abs_of_nonpos hx, huaPickrellBesselKernel_neg_neg]
  · rw [abs_of_pos hx]

/-- The corrected signed Bessel diagonal has a positive inverse-square
lower bound sufficiently near zero on both half-lines. -/
theorem exists_huaPickrellBesselKernel_diagonal_lower (s : ℝ) (hs : (-1 / 2 : ℝ) < s) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ x : ℝ, 0 < |x| → |x| ≤ ε →
      C / x ^ 2 ≤ huaPickrellBesselKernel s x x := by
  obtain ⟨T, E, hT, hE, hbound⟩ := exists_adjacentBesselEnergy_pos_lower (s - 1 / 2) (by linarith)
  refine ⟨T⁻¹, E / 2, inv_pos.mpr hT, by positivity, ?_⟩
  intro x hx hxT
  have hInv : T ≤ |x|⁻¹ := (le_inv_comm₀ hT hx).mpr hxT
  rw [huaPickrellBesselKernel_diagonal_abs s x,
    huaPickrellBesselKernel_diagonal_eq_adjacentBesselEnergy s |x| hs hx,
    sq_abs, div_div]
  exact div_le_div_of_nonneg_right (hbound _ hInv) (by positivity)


private theorem exists_adjacentBesselEnergy_pos_upper (a : ℝ) (ha : -1 < a) :
    ∃ T E : ℝ, 0 < T ∧ 0 < E ∧ ∀ t ≥ T, adjacentBesselEnergy a t ≤ E := by
  let T := max 1 |2 * a + 1|
  have hT : 0 < T := zero_lt_one.trans_le (le_max_left _ _)
  have hcT : |2 * a + 1| ≤ T := le_max_right _ _
  have hE (t : ℝ) (ht : T ≤ t) : 0 ≤ adjacentBesselEnergy a t := by
    have ht₀ := hT.trans_le ht
    exact le_trans (by positivity) (adjacentBesselEnergy_lower_full a t (hcT.trans ht))
  let c := |2 * a + 1|
  have hW : 0 ≤ weightedBesselEnergy a c T := mul_nonneg (Real.exp_pos _).le (hE T le_rfl)
  refine ⟨T, weightedBesselEnergy a c T + 1, hT, by linarith, ?_⟩
  intro t ht
  have ht₀ := hT.trans_le ht
  have hmono := weightedBesselUpperEnergy_antitoneOn a T ha hT hcT
  calc
    _ ≤ weightedBesselEnergy a c t := by
      apply le_mul_of_one_le_left (hE t ht)
      exact Real.one_le_exp (div_nonneg (abs_nonneg _) ht₀.le)
    _ ≤ weightedBesselEnergy a c T := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
    _ ≤ _ := by linarith

/-- The corrected signed Bessel diagonal also has an inverse-square
upper bound sufficiently near zero. -/
theorem exists_huaPickrellBesselKernel_diagonal_upper (s : ℝ) (hs : (-1 / 2 : ℝ) < s) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ x : ℝ, 0 < |x| → |x| ≤ ε →
      huaPickrellBesselKernel s x x ≤ C / x ^ 2 := by
  obtain ⟨T, E, hT, hE, hbound⟩ := exists_adjacentBesselEnergy_pos_upper (s - 1 / 2) (by linarith)
  refine ⟨T⁻¹, E / 2, inv_pos.mpr hT, by positivity, ?_⟩
  intro x hx hxT
  have hInv : T ≤ |x|⁻¹ := (le_inv_comm₀ hT hx).mpr hxT
  rw [huaPickrellBesselKernel_diagonal_abs s x,
    huaPickrellBesselKernel_diagonal_eq_adjacentBesselEnergy s |x| hs hx, sq_abs, div_div]
  exact div_le_div_of_nonneg_right (hbound _ hInv) (by positivity)

/-- The squared-coordinate trace is finite near the excluded point. -/
theorem exists_pos_lintegral_sq_huaPickrellBesselKernel_diagonal_lt_top
    (s : ℝ) (hs : (-1 / 2 : ℝ) < s) :
    ∃ ε > 0, (∫⁻ x in Icc (-ε) ε,
      ENNReal.ofReal (x ^ 2 * huaPickrellBesselKernel s x x)) < ∞ := by
  obtain ⟨ε, C, hε, hC, hUpper⟩ := exists_huaPickrellBesselKernel_diagonal_upper s hs
  refine ⟨ε, hε, ?_⟩
  have hpoint (x : ℝ) (hx : x ∈ Icc (-ε) ε) :
      x ^ 2 * huaPickrellBesselKernel s x x ≤ C := by
    by_cases hz : x = 0
    · simp [hz, hC.le]
    · have h := mul_le_mul_of_nonneg_left
        (hUpper x (abs_pos.mpr hz) (abs_le.mpr hx)) (sq_nonneg x)
      convert h using 1
      field_simp [hz]
  apply lt_of_le_of_lt (lintegral_mono_ae (g := fun _ => ENNReal.ofReal C) ?_)
  · rw [lintegral_const, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top isCompact_Icc.measure_lt_top
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact ENNReal.ofReal_mono (hpoint x hx)


private theorem continuousOn_huaPickrellBesselKernel_diagonal_on (s : ℝ) {K : Set ℝ}
    (hK : K ⊆ huaPickrellPointSpace) :
    ContinuousOn (fun x : ℝ => huaPickrellBesselKernel s x x) K :=
  (continuousOn_huaPickrellBesselKernel s).comp
    (continuous_id.prodMk continuous_id).continuousOn (fun _ hx => ⟨hK hx, hK hx⟩)

/-- A compact test interval shrinking to zero on the selected half-line.
Its reflected version has the same length and the same absolute radii. -/
def huaPickrellBesselTraceWindow (negative : Bool) (r : ℝ) (n : ℕ) : Set ℝ :=
  let a := r / ((n : ℝ) + 2)
  if negative then Icc (-(2 * a)) (-a) else Icc a (2 * a)

theorem isCompact_huaPickrellBesselTraceWindow (negative : Bool) (r : ℝ) (n : ℕ) :
    IsCompact (huaPickrellBesselTraceWindow negative r n) := by
  cases negative <;> exact isCompact_Icc

theorem huaPickrellBesselTraceWindow_subset_halfLine (negative : Bool) {r : ℝ} (hr : 0 < r)
    (n : ℕ) :
    huaPickrellBesselTraceWindow negative r n ⊆ (if negative then Iio 0 else Ioi 0) := by
  have ha : 0 < r / ((n : ℝ) + 2) := by positivity
  intro x hx
  cases negative
  · exact ha.trans_le hx.1
  · exact hx.2.trans_lt (neg_lt_zero.mpr ha)

private theorem abs_mem_Icc_of_mem_huaPickrellBesselTraceWindow {negative : Bool}
    {r : ℝ} (hr : 0 < r) {n : ℕ} {x : ℝ}
    (hx : x ∈ huaPickrellBesselTraceWindow negative r n) :
    |x| ∈ Icc (r / ((n : ℝ) + 2)) (2 * (r / ((n : ℝ) + 2))) := by
  have ha : 0 < r / ((n : ℝ) + 2) := by positivity
  cases negative
  · rw [abs_of_pos (ha.trans_le hx.1)]
    exact hx
  · rw [abs_of_neg (hx.2.trans_lt (neg_lt_zero.mpr ha))]
    exact ⟨by simpa only [neg_neg] using neg_le_neg hx.2,
      by simpa only [neg_neg] using neg_le_neg hx.1⟩

private theorem volume_huaPickrellBesselTraceWindow (negative : Bool) (r : ℝ) (n : ℕ) :
    volume (huaPickrellBesselTraceWindow negative r n) = ENNReal.ofReal (r / ((n : ℝ) + 2)) := by
  cases negative <;> simp [huaPickrellBesselTraceWindow, Real.volume_Icc] <;> congr 1 <;> ring


private theorem two_mul_huaPickrellBesselTraceWindow_radius_le {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    2 * (r / ((n : ℝ) + 2)) ≤ r := by
  rw [← mul_div_assoc]
  exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])

/-- The inverse-square bound gives a linear lower bound for each compact
trace window. Both sides use the same constants. -/
theorem le_integral_huaPickrellBesselTraceWindow (s : ℝ) {ε C : ℝ} (hC : 0 < C)
    (hLower : ∀ x : ℝ, 0 < |x| → |x| ≤ ε → C / x ^ 2 ≤ huaPickrellBesselKernel s x x)
    (negative : Bool) {r : ℝ} (hr : 0 < r) (hrε : r ≤ ε) (n : ℕ) :
    C * ((n : ℝ) + 2) / (4 * r) ≤
      ∫ x in huaPickrellBesselTraceWindow negative r n, huaPickrellBesselKernel s x x := by
  let a := r / ((n : ℝ) + 2)
  let W := huaPickrellBesselTraceWindow negative r n
  have hW : IsCompact W := isCompact_huaPickrellBesselTraceWindow negative r n
  have ha : 0 < a := by dsimp [a]; positivity
  have har : 2 * a ≤ r := two_mul_huaPickrellBesselTraceWindow_radius_le hr.le n
  have hp (x : ℝ) (hx : x ∈ W) : |x| ∈ Icc a (2 * a) :=
    abs_mem_Icc_of_mem_huaPickrellBesselTraceWindow hr hx
  have hD := continuousOn_huaPickrellBesselKernel_diagonal_on s
    (show W ⊆ huaPickrellPointSpace from fun x hx => abs_pos.mp (ha.trans_le (hp x hx).1))
  have hTest (x : ℝ) (hx : x ∈ W) : C / (2 * a) ^ 2 ≤ huaPickrellBesselKernel s x x := by
    have hx₀ : 0 < |x| := ha.trans_le (hp x hx).1
    have hX : x ^ 2 ≤ (2 * a) ^ 2 := by
      rw [← sq_abs x]
      exact pow_le_pow_left₀ (abs_nonneg _) (hp x hx).2 _
    exact (div_le_div_of_nonneg_left hC.le (sq_pos_of_ne_zero (abs_pos.mp hx₀)) hX).trans
      (hLower x hx₀ ((hp x hx).2.trans (har.trans hrε)))
  calc
    _ = ∫ _x : ℝ in W, C / (2 * a) ^ 2 := by
      rw [integral_const, measureReal_def, Measure.restrict_apply_univ,
        volume_huaPickrellBesselTraceWindow, ENNReal.toReal_ofReal ha.le, smul_eq_mul]
      dsimp [a]
      field_simp
      norm_num
    _ ≤ _ := setIntegral_mono_on
      (continuousOn_const.integrableOn_compact hW) (hD.integrableOn_compact hW)
      hW.measurableSet hTest

/-- The deterministic diagonal means on the compact windows tend to
infinity on each signed half-line. -/
theorem exists_huaPickrellBesselTraceWindow_means_tendsto (s : ℝ) (hs : (-1 / 2 : ℝ) < s) :
    ∃ r > 0, ∀ negative : Bool,
      Tendsto (fun n => ∫ x in huaPickrellBesselTraceWindow negative r n,
        huaPickrellBesselKernel s x x) atTop atTop := by
  obtain ⟨ε, C, hε, hC, hLower⟩ := exists_huaPickrellBesselKernel_diagonal_lower s hs
  refine ⟨ε, hε, fun negative => tendsto_atTop.mpr ?_⟩
  intro b
  obtain ⟨N, hN⟩ := exists_nat_gt (b * (4 * ε) / C)
  filter_upwards [eventually_ge_atTop N] with n hn
  refine le_trans ?_ (le_integral_huaPickrellBesselTraceWindow s hC hLower negative hε le_rfl n)
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm C]
  apply (div_le_iff₀ hC).mp
  exact hN.le.trans ((by exact_mod_cast hn : (N : ℝ) ≤ n).trans (by linarith))

/-- Every one-sided neighborhood of zero has infinite diagonal trace. -/
theorem lintegral_huaPickrellBesselKernel_diagonal_eq_top
    (s : ℝ) (hs : (-1 / 2 : ℝ) < s) (negative : Bool) {r : ℝ} (hr : 0 < r) :
    (∫⁻ x in (if negative then Ioo (-r) 0 else Ioo 0 r),
      ENNReal.ofReal (huaPickrellBesselKernel s x x)) = ∞ := by
  obtain ⟨ε, C, hε, hC, hLower⟩ := exists_huaPickrellBesselKernel_diagonal_lower s hs
  let r' := min (r / 2) ε
  have hr' : 0 < r' := lt_min (half_pos hr) hε
  have hr'ε : r' ≤ ε := min_le_right _ _
  have hr'r : r' < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  apply ENNReal.eq_top_of_forall_nnreal_le
  intro b
  obtain ⟨n, hn⟩ := exists_nat_gt ((b : ℝ) * (4 * r') / C)
  have hb : (b : ℝ) ≤ C * ((n : ℝ) + 2) / (4 * r') := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm C]
    exact (div_le_iff₀ hC).mp (hn.le.trans (by linarith))
  let W := huaPickrellBesselTraceWindow negative r' n
  have hW : IsCompact W := isCompact_huaPickrellBesselTraceWindow negative r' n
  have hWbounds (x : ℝ) (hx : x ∈ W) : 0 < |x| ∧ |x| ≤ r' := by
    have h := abs_mem_Icc_of_mem_huaPickrellBesselTraceWindow hr' hx
    exact ⟨(by positivity : 0 < r' / ((n : ℝ) + 2)).trans_le h.1,
      h.2.trans (two_mul_huaPickrellBesselTraceWindow_radius_le hr'.le n)⟩
  have hWsub : W ⊆ (if negative then Ioo (-r) 0 else Ioo 0 r) := by
    intro x hx
    have hx₁ := huaPickrellBesselTraceWindow_subset_halfLine negative hr' n hx
    have hx₂ := abs_lt.mp ((hWbounds x hx).2.trans_lt hr'r)
    cases negative
    · exact ⟨hx₁, hx₂.2⟩
    · exact ⟨hx₂.1, hx₁⟩
  have hD := continuousOn_huaPickrellBesselKernel_diagonal_on s
    (show W ⊆ huaPickrellPointSpace from fun x hx => abs_pos.mp (hWbounds x hx).1)
  have hint : IntegrableOn (fun x : ℝ => huaPickrellBesselKernel s x x) W :=
    hD.integrableOn_compact hW
  have hnonneg : ∀ᵐ x ∂volume.restrict W, 0 ≤ huaPickrellBesselKernel s x x := by
    filter_upwards [ae_restrict_mem hW.measurableSet] with x hx
    obtain ⟨h₁, h₂⟩ := hWbounds x hx
    exact (div_nonneg hC.le (sq_nonneg x)).trans (hLower x h₁ (h₂.trans hr'ε))
  calc
    (b : ℝ≥0∞) = ENNReal.ofReal (b : ℝ) := ENNReal.ofReal_coe_nnreal.symm
    _ ≤ ENNReal.ofReal (∫ x in W, huaPickrellBesselKernel s x x) :=
      ENNReal.ofReal_mono
        (hb.trans (le_integral_huaPickrellBesselTraceWindow s hC hLower negative hr' hr'ε n))
    _ = ∫⁻ x in W, ENNReal.ofReal (huaPickrellBesselKernel s x x) :=
      ofReal_integral_eq_lintegral_ofReal hint hnonneg
    _ ≤ _ := lintegral_mono_set hWsub

end

end ISDE
