module

public import OrbitalBeta.Foundations.WeightedTraceRatio
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Quantitative comparison of the ACTUAL normalized Dirichlet trace and
the ACTUAL unnormalized Gamma trace on their common Gamma noise space.
Cauchy--Schwarz is used without any radius/weights independence assumption. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace OrbitalBeta.Foundations
open Draft

/-- The real characteristic exponential is |s|-Lipschitz in its argument. -/
theorem norm_characteristic_exponential_sub_le (s y z : ℝ) :
    ‖Complex.exp ((s : ℂ) * (y : ℂ) * Complex.I) -
      Complex.exp ((s : ℂ) * (z : ℂ) * Complex.I)‖ ≤ |s| * |y-z| := by
  have he : Complex.exp ((s : ℂ) * (y : ℂ) * Complex.I) -
      Complex.exp ((s : ℂ) * (z : ℂ) * Complex.I) =
      Complex.exp ((s : ℂ) * (z : ℂ) * Complex.I) *
        (Complex.exp (Complex.I * ((s * (y-z) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hn : ‖Complex.exp ((s : ℂ) * (z : ℂ) * Complex.I)‖ = 1 := by
    simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  rw [he, norm_mul, hn, one_mul]
  simpa only [Real.norm_eq_abs, abs_mul] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := s * (y-z)))

/-- Actual common-space characteristic functions differ by at most the
frequency times the expected absolute difference. -/
theorem norm_charFun_map_sub_le_integral_abs_sub {S : Type*} [MeasurableSpace S]
    (P : Measure S) [IsFiniteMeasure P] (Y Z : S → ℝ)
    (hY : Measurable Y) (hZ : Measurable Z)
    (hYZ : Integrable (fun w => |Y w-Z w|) P) (s : ℝ) :
    ‖charFun (P.map Y) s - charFun (P.map Z) s‖ ≤
      |s| * ∫ w, |Y w-Z w| ∂P := by
  have hE (W : S → ℝ) (hW : Measurable W) :
      Integrable (fun w => Complex.exp ((s : ℂ) * (W w : ℂ) * Complex.I)) P := by
    apply (integrable_const (1 : ℝ)).mono' (by fun_prop)
    exact Filter.Eventually.of_forall fun w => by
      simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  rw [charFun_apply_real, charFun_apply_real,
    integral_map hY.aemeasurable (by fun_prop), integral_map hZ.aemeasurable (by fun_prop),
    ← integral_sub (hE Y hY) (hE Z hZ)]
  calc
    _ ≤ ∫ w, ‖Complex.exp ((s : ℂ) * (Y w : ℂ) * Complex.I) -
        Complex.exp ((s : ℂ) * (Z w : ℂ) * Complex.I)‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ w, |s| * |Y w-Z w| ∂P :=
      integral_mono_ae ((hE Y hY).sub (hE Z hZ)).norm (hYZ.const_mul |s|)
        (Filter.Eventually.of_forall fun w => norm_characteristic_exponential_sub_le s (Y w) (Z w))
    _ = _ := integral_const_mul _ _

/-- Genuine L2 Cauchy--Schwarz for an absolute product. -/
theorem integral_abs_mul_le_sqrt_sq_moments {S : Type*} [MeasurableSpace S]
    {P : Measure S} {Y Z : S → ℝ} (hY : MemLp Y 2 P) (hZ : MemLp Z 2 P) :
    (∫ w, |Y w * Z w| ∂P) ≤
      Real.sqrt ((∫ w, (Y w)^2 ∂P) * (∫ w, (Z w)^2 ∂P)) := by
  have hp : Real.HolderConjugate (2 : ℝ) 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hY' : MemLp Y (ENNReal.ofReal (2 : ℝ)) P := by simpa using hY
  have hZ' : MemLp Z (ENNReal.ofReal (2 : ℝ)) P := by simpa using hZ
  have h := integral_mul_norm_le_Lp_mul_Lq hp hY' hZ'
  have hy : 0 ≤ ∫ w, (Y w)^2 ∂P := integral_nonneg fun _ => sq_nonneg _
  rw [Real.sqrt_mul hy]
  simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow, Real.norm_eq_abs, sq_abs, abs_mul] using h

/-- The actual normalized Gamma trace has its supplied Dirichlet second
moment and therefore belongs to L2 on the SAME Gamma noise space. -/
theorem memLp_two_normalizedGammaTrace (t : PositiveTheta) {N : ℕ}
    (hN : 0 < N) (b : Row N) :
    MemLp (normalizedGammaTrace t b) 2 (gammaTraceNoise t) := by
  have h : MemLp (id : ℝ → ℝ) 2
      ((dirichletWeights N t).map (weightedTrace b.val)) :=
    (memLp_map_measure_iff measurable_id.aestronglyMeasurable
      (measurable_weightedTrace b.val).aemeasurable).mpr
      (memLp_two_weightedTrace hN t b.val)
  rw [← normalizedGammaTrace_law t hN b] at h
  exact h.comp_of_map (measurable_normalizedGammaTrace t b).aemeasurable

theorem integral_normalizedGammaTrace_sq (t : PositiveTheta) {N : ℕ}
    (hN : 0 < N) (b : Row N) :
    (∫ g, (normalizedGammaTrace t b g)^2 ∂gammaTraceNoise t) =
      ∫ w, (weightedTrace b.val w)^2 ∂dirichletWeights N t := by
  rw [← integral_map (μ := gammaTraceNoise t) (φ := normalizedGammaTrace t b)
      (f := fun y : ℝ => y^2) (measurable_normalizedGammaTrace t b).aemeasurable (by fun_prop),
    normalizedGammaTrace_law t hN b,
    integral_map (measurable_weightedTrace b.val).aemeasurable (by fun_prop)]

/-- The actual Gamma normalization is positive almost surely. -/
theorem gammaAverage_ae_pos (t : PositiveTheta) {N : ℕ} (hN : 0 < N) :
    ∀ᵐ g ∂gammaTraceNoise t, 0 < gammaAverage t N g := by
  have h : ∀ᵐ y ∂(gammaTraceNoise t).map (gammaAverage t N), 0 < y := by
    rw [gammaAverage_law t hN]
    exact gammaMeasure_ae_pos _ _
  exact (ae_map_iff (measurable_gammaAverage t N).aemeasurable (by measurability)).mp h

/-- The normalization error is an actual product on the common sample space.
There is no independence assertion about these two factors. -/
theorem unnormalizedGammaTrace_sub_normalized_ae (t : PositiveTheta) {N : ℕ}
    (hN : 0 < N) (b : Row N) :
    ∀ᵐ g ∂gammaTraceNoise t,
      unnormalizedGammaTrace t b g - normalizedGammaTrace t b g =
        normalizedGammaTrace t b g * (gammaAverage t N g-1) := by
  filter_upwards [gammaAverage_ae_pos t hN] with g hg
  unfold normalizedGammaTrace
  field_simp [ne_of_gt hg]

/-- The expected absolute normalization error is bounded using the actual
Dirichlet second moment and Gamma-average variance. All integrability follows
from the supplied L2 laws, without radius/Dirichlet independence. -/
theorem integral_abs_normalizedGammaTrace_sub_unnormalized_le
    (t : PositiveTheta) {N : ℕ} (hN : 0 < N) (b : Row N) :
    (∫ g, |normalizedGammaTrace t b g-unnormalizedGammaTrace t b g| ∂gammaTraceNoise t) ≤
      Real.sqrt ((∫ w, (weightedTrace b.val w)^2 ∂dirichletWeights N t) /
        ((N : ℝ) * t.val)) := by
  have hD := memLp_two_normalizedGammaTrace t hN b
  have hR := memLp_two_gammaAverage_sub_one t hN
  have heq : (fun g => |normalizedGammaTrace t b g-unnormalizedGammaTrace t b g|) =ᵐ[gammaTraceNoise t]
      fun g => |normalizedGammaTrace t b g * (gammaAverage t N g-1)| := by
    filter_upwards [unnormalizedGammaTrace_sub_normalized_ae t hN b] with g hg
    rw [abs_sub_comm, hg]
  rw [integral_congr_ae heq]
  calc
    _ ≤ Real.sqrt ((∫ g, (normalizedGammaTrace t b g)^2 ∂gammaTraceNoise t) *
        (∫ g, (gammaAverage t N g-1)^2 ∂gammaTraceNoise t)) :=
      integral_abs_mul_le_sqrt_sq_moments hD hR
    _ = _ := by
      rw [integral_normalizedGammaTrace_sq t hN b, integral_gammaAverage_sub_one_sq t hN]
      congr 1
      ring

/-- Quantitative comparison of the ACTUAL Dirichlet weighted-trace
characteristic function and the ACTUAL unnormalized Gamma trace law. This
holds for arbitrary signed weak rows, with ties and N=1 included. -/
theorem norm_charFun_dirichlet_sub_gammaTrace_le (t : PositiveTheta) {N : ℕ}
    (hN : 0 < N) (b : Row N) (s : ℝ) :
    ‖charFun ((dirichletWeights N t).map (weightedTrace b.val)) s -
      charFun ((gammaTraceNoise t).map (unnormalizedGammaTrace t b)) s‖ ≤
        |s| * Real.sqrt ((∫ w, (weightedTrace b.val w)^2 ∂dirichletWeights N t) /
          ((N : ℝ) * t.val)) := by
  have hD := memLp_two_normalizedGammaTrace t hN b
  have hR := memLp_two_gammaAverage_sub_one t hN
  have heq : (fun g => |normalizedGammaTrace t b g-unnormalizedGammaTrace t b g|) =ᵐ[gammaTraceNoise t]
      fun g => |normalizedGammaTrace t b g * (gammaAverage t N g-1)| := by
    filter_upwards [unnormalizedGammaTrace_sub_normalized_ae t hN b] with g hg
    rw [abs_sub_comm, hg]
  have hi : Integrable (fun g => |normalizedGammaTrace t b g-unnormalizedGammaTrace t b g|)
      (gammaTraceNoise t) := by
    have hprod := (hD.integrable_mul hR).norm
    have hprod' : Integrable (fun g => |normalizedGammaTrace t b g * (gammaAverage t N g-1)|)
        (gammaTraceNoise t) := by simpa only [Real.norm_eq_abs, Pi.mul_apply] using hprod
    exact hprod'.congr heq.symm
  rw [← normalizedGammaTrace_law t hN b]
  exact (norm_charFun_map_sub_le_integral_abs_sub (gammaTraceNoise t)
    (normalizedGammaTrace t b) (unnormalizedGammaTrace t b)
    (measurable_normalizedGammaTrace t b) (measurable_unnormalizedGammaTrace t b) hi s).trans
      (mul_le_mul_of_nonneg_left (integral_abs_normalizedGammaTrace_sub_unnormalized_le t hN b)
        (abs_nonneg s))

end OrbitalBeta.Foundations
