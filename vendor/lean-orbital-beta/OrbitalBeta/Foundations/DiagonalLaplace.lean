module

public import OrbitalBeta.Foundations.LaplaceProducts
public import OrbitalBeta.Foundations.PartialSeriesExponential
public import OrbitalBeta.Foundations.DiagonalCharacteristic
public import OrbitalBeta.Foundations.ComplexLaplaceConvergence
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! The actual natural Gamma-series law has the explicit principal-power Laplace product. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators ENNReal
namespace OrbitalBeta.Foundations
open Draft

theorem complexMGF_signedSeriesTerm (t : PositiveTheta) (ω : Omega) (z : ℂ)
    (hz : |z.re| *max (ω.alphaPlus 0) (ω.alphaMinus 0) < t.val)
    (i : Option (Bool × ℕ)) :
    complexMGF (signedSeriesTerm ω i) (seriesInputLaw t ω) z =
      match i with
      | none => Complex.exp ((ω.gamma1 : ℂ)*z+(ω.gamma2 : ℂ)*z^2/(2*(t.val : ℂ)))
      | some (b,k) => laplaceGammaFactor (if b then ω.alphaPlus k else -ω.alphaMinus k) t.val z := by
  rw [← complexMGF_id_map (measurable_signedSeriesTerm ω i).aemeasurable]
  unfold signedSeriesTerm
  rw [show (fun u : Option (Bool × ℕ) → ℝ => signedSeriesMap ω i (u i)) =
    signedSeriesMap ω i ∘ (fun u => u i) from rfl,
    ← Measure.map_map (measurable_signedSeriesMap ω i) (measurable_pi_apply i),
    seriesInputLaw_map_eval]
  cases i with
  | none =>
    let v : NNReal := ⟨ω.gamma2/t.val, div_nonneg ω.gamma2_nonneg t.property.le⟩
    change complexMGF id ((gaussianReal ω.gamma1 v).map id) z = _
    rw [Measure.map_id, complexMGF_id_gaussianReal]
    congr 1
    change z*(ω.gamma1 : ℂ)+((ω.gamma2/t.val : ℝ) : ℂ)*z^2/2 = _
    push_cast
    ring
  | some p =>
    rw [complexMGF_id_map (measurable_signedSeriesMap ω (some p)).aemeasurable]
    exact complexMGF_centered_scaled_gammaMeasure t.property _ z
      (omega_signed_alpha_mul_re_lt t ω z hz p.1 p.2)

theorem complexMGF_pairedPartialSum (t : PositiveTheta) (ω : Omega) (n : ℕ) (z : ℂ)
    (hz : |z.re| *max (ω.alphaPlus 0) (ω.alphaMinus 0) < t.val) :
    complexMGF (pairedPartialSum ω n) (seriesInputLaw t ω) z =
      Complex.exp ((ω.gamma1 : ℂ)*z+(ω.gamma2 : ℂ)*z^2/(2*(t.val : ℂ))) *
        (∏ k ∈ Finset.range n, laplaceGammaFactor (ω.alphaPlus k) t.val z) *
        ∏ k ∈ Finset.range n, laplaceGammaFactor (-ω.alphaMinus k) t.val z := by
  have hind := iIndepFun.precomp (partialSeriesIndex_injective n)
    (signedSeriesTerm_iIndepFun t ω)
  have hm : ∀ i : Option (Fin n ⊕ Fin n),
      AEMeasurable (signedSeriesTerm ω (partialSeriesIndex n i)) (seriesInputLaw t ω) :=
    fun i => (measurable_signedSeriesTerm ω _).aemeasurable
  rw [show pairedPartialSum ω n =
      (fun u => ∑ i : Option (Fin n ⊕ Fin n),
        signedSeriesTerm ω (partialSeriesIndex n i) u) from
    funext (pairedPartialSum_eq_sum ω n)]
  unfold complexMGF
  simp_rw [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  rw [hind.integral_fun_prod_comp hm (fun i =>
    (show Measurable (fun x : ℝ => Complex.exp (z*(x : ℂ))) by fun_prop).aestronglyMeasurable)]
  change (∏ i : Option (Fin n ⊕ Fin n),
    complexMGF (signedSeriesTerm ω (partialSeriesIndex n i)) (seriesInputLaw t ω) z) = _
  simp only [complexMGF_signedSeriesTerm t ω z hz, Fintype.prod_option,
    Fintype.prod_sum_type, partialSeriesIndex, ite_true, Bool.false_eq_true, ite_false]
  rw [Fin.prod_univ_eq_prod_range (fun k => laplaceGammaFactor (ω.alphaPlus k) t.val z) n,
    Fin.prod_univ_eq_prod_range (fun k => laplaceGammaFactor (-ω.alphaMinus k) t.val z) n]
  ring

theorem tendsto_pairedPartialSumLaw (t : PositiveTheta) (ω : Omega) :
    Tendsto (fun n => ((seriesInputLaw t ω).map (pairedPartialSum ω n)).toProbabilityMeasure)
      atTop (𝓝 (finiteDiagonalLaw t ω).toProbabilityMeasure) := by
  exact (tendstoInDistribution_of_ae_tendsto
    (fun n => (measurable_pairedPartialSum ω n).aemeasurable)
    (measurable_seriesValue ω).aemeasurable (ae_tendsto_pairedPartialSum t ω)).tendsto

theorem tendsto_complexMGF_pairedPartialSum_product (t : PositiveTheta) (ω : Omega) (z : ℂ)
    (hz : |z.re| *max (ω.alphaPlus 0) (ω.alphaMinus 0) < t.val) :
    Tendsto (fun n => complexMGF (pairedPartialSum ω n) (seriesInputLaw t ω) z) atTop
      (𝓝 (diagonalLaplaceProduct t ω z)) := by
  obtain ⟨hp,hm⟩ := diagonalLaplaceProductsConverge t ω z hz
  simpa only [complexMGF_pairedPartialSum t ω _ z hz, diagonalLaplaceProduct] using
    ((hp.hasProd.tendsto_prod_nat.const_mul
      (Complex.exp ((ω.gamma1 : ℂ)*z+(ω.gamma2 : ℂ)*z^2/(2*(t.val : ℂ))))).mul
        hm.hasProd.tendsto_prod_nat)

private theorem complexLaplace_finiteDiagonalLaw_eq_product_of_partial_bound
    (t : PositiveTheta) (ω : Omega) (z : ℂ)
    (hz : |z.re| *max (ω.alphaPlus 0) (ω.alphaMinus 0) < t.val) {R C : ℝ}
    (hzR : |z.re| < R)
    (hi : ∀ n, Integrable (fun u => Real.exp (R*|pairedPartialSum ω n u|)) (seriesInputLaw t ω))
    (hb : ∀ n, (∫ u, Real.exp (R*|pairedPartialSum ω n u|) ∂seriesInputLaw t ω) ≤ C) :
    complexLaplace (finiteDiagonalLaw t ω) z = diagonalLaplaceProduct t ω z := by
  have hmap (n : ℕ) : Integrable (fun x : ℝ => Real.exp (R*|x|))
      ((seriesInputLaw t ω).map (pairedPartialSum ω n)) := by
    rw [integrable_map_measure (by fun_prop) (measurable_pairedPartialSum ω n).aemeasurable]
    exact hi n
  have hmapb (n : ℕ) : (∫ x : ℝ, Real.exp (R*|x|)
      ∂(seriesInputLaw t ω).map (pairedPartialSum ω n)) ≤ C := by
    rw [integral_map (measurable_pairedPartialSum ω n).aemeasurable (by fun_prop)]
    exact hb n
  have hweak := tendsto_complexLaplace_of_weak_tendsto (tendsto_pairedPartialSumLaw t ω)
    hmap hmapb z hzR
  have hlim := tendsto_complexMGF_pairedPartialSum_product t ω z hz
  have heq (n : ℕ) : complexLaplace ((seriesInputLaw t ω).map (pairedPartialSum ω n)) z =
      complexMGF (pairedPartialSum ω n) (seriesInputLaw t ω) z := by
    rw [complexLaplace, integral_map (measurable_pairedPartialSum ω n).aemeasurable (by fun_prop)]
    rfl
  simp only [Measure.coe_toProbabilityMeasure, heq] at hweak
  exact tendsto_nhds_unique hweak hlim

private theorem diagonalLaplace_exists_larger_radius (t : PositiveTheta) (ω : Omega) (z : ℂ)
    (hz : |z.re| *max (ω.alphaPlus 0) (ω.alphaMinus 0) < t.val) :
    ∃ R : ℝ, 0 < R ∧ |z.re| < R ∧ R*max (ω.alphaPlus 0) (ω.alphaMinus 0) < t.val := by
  obtain ⟨ε,hε,hεb⟩ := exists_pos_mul_lt (sub_pos.mpr hz)
    (max (ω.alphaPlus 0) (ω.alphaMinus 0))
  refine ⟨|z.re|+ε, add_pos_of_nonneg_of_pos (abs_nonneg _) hε, by linarith, ?_⟩
  nlinarith

private theorem diagonalLaplace_integrable_exp_mul_of_exp_abs {μ : Measure ℝ} {R s : ℝ}
    (hi : Integrable (fun x : ℝ => Real.exp (R*|x|)) μ) (hs : |s| ≤ R) :
    Integrable (fun x : ℝ => Real.exp (s*x)) μ := by
  apply hi.mono' (show AEStronglyMeasurable _ _ from (by fun_prop :
    Measurable (fun x : ℝ => Real.exp (s*x))).aestronglyMeasurable)
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  exact ((le_abs_self (s*x)).trans_eq (abs_mul s x)).trans
    (mul_le_mul_of_nonneg_right hs (abs_nonneg x))

/-- The exact principal-power product on the full symmetric source strip. -/
theorem complexLaplace_finiteDiagonalLaw (t : PositiveTheta) (ω : Omega) (z : ℂ)
    (hz : |z.re| *max (ω.alphaPlus 0) (ω.alphaMinus 0) < t.val) :
    complexLaplace (finiteDiagonalLaw t ω) z = diagonalLaplaceProduct t ω z := by
  obtain ⟨R,hR,hzR,hstrip⟩ := diagonalLaplace_exists_larger_radius t ω z hz
  obtain ⟨C,_,hi,hb⟩ := uniform_exp_abs_pairedPartialSum t ω hR hstrip
  exact complexLaplace_finiteDiagonalLaw_eq_product_of_partial_bound t ω z hz hzR hi hb

theorem integrable_exp_abs_finiteDiagonalLaw_of_partialSeries (t : PositiveTheta) (ω : Omega)
    {R : ℝ} (hR : 0 < R) (hstrip : R*max (ω.alphaPlus 0) (ω.alphaMinus 0) < t.val) :
    Integrable (fun x : ℝ => Real.exp (R*|x|)) (finiteDiagonalLaw t ω) := by
  obtain ⟨C,_,hi,hb⟩ := uniform_exp_abs_pairedPartialSumLaw t ω hR hstrip
  exact (integrable_exp_abs_of_weak_tendsto (tendsto_pairedPartialSumLaw t ω) R C hi hb).1

/-- Both the convergent products and their actual Laplace transform are holomorphic on
the asserted open symmetric strip. -/
theorem analyticOnNhd_diagonalLaplaceProduct (t : PositiveTheta) (ω : Omega) :
    AnalyticOnNhd ℂ (diagonalLaplaceProduct t ω)
      {z : ℂ | |z.re| *max (ω.alphaPlus 0) (ω.alphaMinus 0) < t.val} := by
  let S : Set ℂ := {z : ℂ | |z.re| *max (ω.alphaPlus 0) (ω.alphaMinus 0) < t.val}
  have hS : IsOpen S := isOpen_lt (Complex.continuous_re.abs.mul continuous_const) continuous_const
  have hsubset : ∀ z ∈ S, z.re ∈ interior (integrableExpSet id (finiteDiagonalLaw t ω)) := by
    intro z hz
    obtain ⟨R,hR,hzR,hstrip⟩ := diagonalLaplace_exists_larger_radius t ω z hz
    have hi := integrable_exp_abs_finiteDiagonalLaw_of_partialSeries t ω hR hstrip
    have hI : Set.Ioo (-R) R ⊆ integrableExpSet id (finiteDiagonalLaw t ω) := by
      intro s hs
      exact diagonalLaplace_integrable_exp_mul_of_exp_abs hi (abs_lt.mpr hs).le
    exact (interior_maximal hI isOpen_Ioo) (abs_lt.mp hzR)
  have hmgf : AnalyticOnNhd ℂ (complexMGF id (finiteDiagonalLaw t ω)) S :=
    analyticOnNhd_complexMGF.mono hsubset
  apply AnalyticOnNhd.congr hS hmgf
  intro z hz
  exact complexLaplace_finiteDiagonalLaw t ω z hz

theorem complexLaplace_finiteDiagonalLaw_explicit (t : PositiveTheta) (ω : Omega) (z : ℂ)
    (hz : |z.re| *max (ω.alphaPlus 0) (ω.alphaMinus 0) < t.val) :
    complexLaplace (finiteDiagonalLaw t ω) z =
      Complex.exp ((ω.gamma1 : ℂ)*z+(ω.gamma2 : ℂ)*z^2/(2*(t.val : ℂ))) *
        (∏' k, Complex.exp (-(ω.alphaPlus k : ℂ)*z) /
          (1-(ω.alphaPlus k : ℂ)*z/(t.val : ℂ))^(t.val : ℂ)) *
        ∏' k, Complex.exp ((ω.alphaMinus k : ℂ)*z) /
          (1+(ω.alphaMinus k : ℂ)*z/(t.val : ℂ))^(t.val : ℂ) := by
  simpa only [diagonalLaplaceProduct, laplaceGammaFactor, Complex.ofReal_neg,
    neg_neg, neg_mul, neg_div, sub_neg_eq_add] using complexLaplace_finiteDiagonalLaw t ω z hz

end OrbitalBeta.Foundations
