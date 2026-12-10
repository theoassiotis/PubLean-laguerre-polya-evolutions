module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gamma
import Mathlib.Analysis.InnerProductSpace.TwoDim
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic

/-! # The Gamma law of the squared modulus of a complex Gaussian

The scalar computation follows `OV.ComplexGaussianDensity`, `OV.RadialSquare`,
`OV.ComplexRadial` and `OV.HaarDirichlet` in the bundled `OV` modules. The complex
Gaussian has real and imaginary variances one, so the transformation to a
rate-one Gamma variable is the half-squared norm.

-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Module WithLp Set
open scoped ENNReal

namespace HuaPickrell.BoundaryMatrix

private theorem map_withDensity_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (e : α ≃ᵐ β) {f : α → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity f).map e = (μ.map e).withDensity (fun y => f (e.symm y)) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, ← lintegral_indicator (e.measurable hs), ← lintegral_indicator hs]
  have hm : Measurable (s.indicator (fun y => f (e.symm y))) :=
    (hf.comp e.symm.measurable).indicator hs
  rw [lintegral_map hm e.measurable]
  apply lintegral_congr
  intro x
  simp [Set.indicator, Set.mem_preimage]; rfl

private theorem stdGaussian_complex_eq_prod : stdGaussian ℂ =
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map Complex.measurableEquivRealProd.symm := by
  rw [← (measurePreserving_finTwoArrow (gaussianReal 0 1)).map_eq,
    Measure.map_map Complex.measurableEquivRealProd.symm.measurable
      MeasurableEquiv.finTwoArrow.measurable,
    stdGaussian_eq_map_pi_orthonormalBasis Complex.orthonormalBasisOneI]
  congr 1
  funext x
  simp [Complex.coe_orthonormalBasisOneI, Fin.sum_univ_two,
    Complex.measurableEquivRealProd, Complex.equivRealProdCLM_symm_apply]

private def complexGaussianPDF (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-(‖z‖ ^ 2) / 2))

private theorem complexGaussianPDF_eq (z : ℂ) :
    gaussianPDF 0 1 z.re * gaussianPDF 0 1 z.im = complexGaussianPDF z := by
  rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 z.re)]
  unfold complexGaussianPDF
  congr 1
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  have hnorm : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    simpa only [Complex.normSq_apply, pow_two] using (Complex.normSq_eq_norm_sq z).symm
  have hπ : 0 < 2 * Real.pi := by positivity
  have hs := Real.sq_sqrt hπ.le
  have hc : (Real.sqrt (2 * Real.pi))⁻¹ ^ 2 = (2 * Real.pi)⁻¹ := by
    rw [inv_pow, hs]
  calc
    _ = (Real.sqrt (2 * Real.pi))⁻¹ ^ 2 *
        (Real.exp (-(z.re ^ 2) / 2) * Real.exp (-(z.im ^ 2) / 2)) := by ring
    _ = _ := by
      rw [hc, ← Real.exp_add, hnorm]
      congr 2
      ring

private theorem stdGaussian_complex_density : stdGaussian ℂ = volume.withDensity complexGaussianPDF := by
  rw [stdGaussian_complex_eq_prod]
  simp only [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : NNReal) ≠ 0)]
  have hm : Measurable (fun z : ℝ × ℝ => gaussianPDF 0 1 z.1 * gaussianPDF 0 1 z.2) :=
    ((measurable_gaussianPDF 0 1).comp measurable_fst).mul
      ((measurable_gaussianPDF 0 1).comp measurable_snd)
  rw [prod_withDensity (measurable_gaussianPDF 0 1) (measurable_gaussianPDF 0 1),
    map_withDensity_equiv _ Complex.measurableEquivRealProd.symm hm]
  have he : (volume.prod volume : Measure (ℝ × ℝ)).map Complex.measurableEquivRealProd.symm =
      (volume : Measure ℂ) := by
    change (volume : Measure (ℝ × ℝ)).map Complex.measurableEquivRealProd.symm = _
    exact Complex.volume_preserving_equiv_real_prod.symm.map_eq
  rw [he]
  congr 1
  funext z
  exact complexGaussianPDF_eq z

private theorem halfSquare_image_Ioi : (fun r : ℝ => r ^ 2 / 2) '' Ioi 0 = Ioi 0 := by
  ext t
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact div_pos (sq_pos_of_pos hr) (by norm_num)
  · intro ht
    change 0 < t at ht
    refine ⟨Real.sqrt (2 * t), Real.sqrt_pos.mpr (by positivity), ?_⟩
    change Real.sqrt (2 * t) ^ 2 / 2 = t
    rw [Real.sq_sqrt (by positivity)]
    ring

private theorem lintegral_halfSquare (f : ℝ → ℝ≥0∞) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * f (r ^ 2 / 2) = ∫⁻ t in Ioi (0 : ℝ), f t := by
  have hd : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun u : ℝ => u ^ 2 / 2) r (Ioi 0) r := by
    intro r _
    convert (((hasDerivAt_id r).pow 2).div_const 2).hasDerivWithinAt using 1 <;> simp
  have hi : InjOn (fun r : ℝ => r ^ 2 / 2) (Ioi 0) := by
    intro r hr s hs he
    have hr0 : 0 < r := hr
    have hs0 : 0 < s := hs
    nlinarith
  have he := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd hi f
  rw [halfSquare_image_Ioi] at he
  calc
    _ = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal |r| * f (r ^ 2 / 2) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro r hr
      change ENNReal.ofReal r * f (r ^ 2 / 2) = ENNReal.ofReal |r| * f (r ^ 2 / 2)
      rw [abs_of_pos hr]
    _ = _ := he.symm

private theorem complex_halfSquare_lintegral {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z : ℂ, f (‖z‖ ^ 2 / 2) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ t in Ioi (0 : ℝ), f t := by
  have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * f (p.1 ^ 2 / 2)) := by
    fun_prop
  calc
    _ = ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal p.1 * f (p.1 ^ 2 / 2) := by
      rw [← Complex.lintegral_comp_polarCoord_symm]
      apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro p _
      change ENNReal.ofReal p.1 * f (‖Complex.polarCoord.symm p‖ ^ 2 / 2) = _
      rw [Complex.norm_polarCoord_symm, sq_abs]
    _ = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ _θ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal r * f (r ^ 2 / 2) := setLIntegral_prod _ hm.aemeasurable
    _ = ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * f (r ^ 2 / 2) := by
      simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo,
        sub_neg_eq_add, ← two_mul]
      rw [lintegral_mul_const]
      · exact mul_comm _ _
      · fun_prop
    _ = _ := by rw [lintegral_halfSquare]

private theorem gamma_one_apply {s : Set ℝ} (hs : MeasurableSet s) :
    gammaMeasure 1 1 s = ∫⁻ t in Ioi (0 : ℝ), s.indicator (fun t => ENNReal.ofReal (Real.exp (-t))) t := by
  have hpdf : gammaPDF 1 1 = (Ici (0 : ℝ)).indicator (fun t => ENNReal.ofReal (Real.exp (-t))) := by
    funext t
    by_cases ht : 0 ≤ t <;> simp [gammaPDF_eq, ht, Real.Gamma_one, Set.indicator, Set.mem_Ici]
  rw [gammaMeasure, withDensity_apply _ hs, ← lintegral_indicator hs, hpdf]
  have he : s.indicator ((Ici (0 : ℝ)).indicator (fun t => ENNReal.ofReal (Real.exp (-t)))) =
      (Ici (0 : ℝ)).indicator (s.indicator (fun t => ENNReal.ofReal (Real.exp (-t)))) := by
    funext t
    by_cases ht : t ∈ s <;> by_cases ht0 : t ∈ Ici (0 : ℝ) <;> simp [Set.indicator, ht, ht0]
  rw [he, lintegral_indicator measurableSet_Ici]
  exact setLIntegral_congr Ioi_ae_eq_Ici.symm

/-- A complex Gaussian with real/imaginary variances one has |Z|^2/2
distributed as Gamma(shape=1, rate=1). -/
theorem stdGaussian_complex_halfSquared_gamma :
    (stdGaussian ℂ).map (fun z : ℂ => ‖z‖ ^ 2 / 2) = gammaMeasure 1 1 := by
  ext s hs
  have hm : Measurable (fun z : ℂ => ‖z‖ ^ 2 / 2) := by fun_prop
  let g : ℝ → ℝ≥0∞ := s.indicator (fun t => ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-t)))
  have hg : Measurable g := by dsimp [g]; fun_prop
  rw [Measure.map_apply hm hs, stdGaussian_complex_density, withDensity_apply _ (hm hs),
    ← lintegral_indicator (hm hs), gamma_one_apply hs]
  calc
    _ = ∫⁻ z : ℂ, g (‖z‖ ^ 2 / 2) := by
      apply lintegral_congr
      intro z
      by_cases hz : ‖z‖ ^ 2 / 2 ∈ s <;>
        simp [g, complexGaussianPDF, Set.indicator, Set.preimage, hz, neg_div]
    _ = ENNReal.ofReal (2 * Real.pi) * ∫⁻ t in Ioi (0 : ℝ), g t :=
      complex_halfSquare_lintegral hg
    _ = _ := by
      rw [← lintegral_const_mul _ hg]
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro t _
      change ENNReal.ofReal (2 * Real.pi) * g t = s.indicator (fun t => ENNReal.ofReal (Real.exp (-t))) t
      by_cases ht : t ∈ s
      · simp only [g, Set.indicator_of_mem ht]
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.pi)]
        congr 1
        rw [← mul_assoc, mul_inv_cancel₀ (by positivity : 2 * Real.pi ≠ 0), one_mul]
      · simp [g, Set.indicator_of_notMem ht]

end HuaPickrell.BoundaryMatrix
