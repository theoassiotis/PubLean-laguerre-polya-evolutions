import ISDE.Approximation.FourierPairing
import OrbitalBeta.Foundations.DirichletDuality
import OrbitalBeta.Foundations.DirichletTraceBranching
import OrbitalBeta.Foundations.WeightedTraceRatio
import Mathlib.MeasureTheory.Integral.Pi

/-! The gamma–Dirichlet identity (69) in the rank-one spline argument of
arXiv:2408.00717v2. All rows are unscaled and ties are allowed. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ContDiff BigOperators Topology FourierTransform

namespace ISDE.Approximation

open OrbitalBeta.Draft OrbitalBeta.Foundations

/-- The Dixon–Anderson parameter for complex unitary corners. -/
def thetaOne : PositiveTheta := ⟨1, zero_lt_one⟩

/-- The rank-one spline law with knots `b`, using Dirichlet(1,...,1) weights. -/
noncomputable def rankOneSpline {N : ℕ} (b : Fin N → ℝ) : Measure ℝ :=
  (dirichletWeights N thetaOne).map (weightedTrace b)

instance rankOneSpline_isProbabilityMeasure {N : ℕ} (b : Fin N → ℝ) :
    IsProbabilityMeasure (rankOneSpline b) := by
  unfold rankOneSpline
  infer_instance

private noncomputable def gammaRow (N : ℕ) : Measure (Fin N → ℝ) :=
  Measure.pi (fun _ : Fin N => gammaMeasure 1 1)

private instance gammaRow_isProbabilityMeasure (N : ℕ) :
    IsProbabilityMeasure (gammaRow N) := by
  unfold gammaRow
  letI (i : Fin N) : IsProbabilityMeasure (gammaMeasure (1 : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure zero_lt_one zero_lt_one
  infer_instance

/-- The independent exponential trace on the embedded finite row. Each
coordinate uses the paper's divisor `N` once. -/
noncomputable def rankOneEmbeddedBoundary {N : ℕ} (b : Fin N → ℝ) : Measure ℝ :=
  (gammaRow N).map (weightedTrace fun i => b i / (N : ℝ))

instance rankOneEmbeddedBoundary_isProbabilityMeasure {N : ℕ} (b : Fin N → ℝ) :
    IsProbabilityMeasure (rankOneEmbeddedBoundary b) := by
  unfold rankOneEmbeddedBoundary
  infer_instance

private theorem charFun_gamma_radius_map (N : ℕ) (hN : 0 < N) (z w : ℝ) :
    charFun ((gammaMeasure N 1).map (fun r : ℝ => w * r / (N : ℝ))) z =
      splineFourierFactor N z w := by
  have he : (fun r : ℝ => w * r / (N : ℝ)) = fun r => (w / (N : ℝ)) * r := by
    funext r
    ring
  rw [he, charFun_map_mul, charFun_gammaMeasure (by exact_mod_cast hN) zero_lt_one]
  simp only [Complex.ofReal_one, div_one, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_natCast]
  rw [Complex.cpow_neg, Complex.cpow_natCast]
  unfold splineFourierFactor
  push_cast
  congr 3
  ring

/-- The rank-one law on the enhanced finite embedding has the generalized
Stieltjes representation (69) of the paper. -/
theorem charFun_rankOneEmbeddedBoundary_eq_spline {N : ℕ}
    (hN : 0 < N) (b : Fin N → ℝ) (z : ℝ) :
    charFun (rankOneEmbeddedBoundary b) z =
      ∫ w, splineFourierFactor N z w ∂rankOneSpline b := by
  let T (p : (Fin N → ℝ) × ℝ) : ℝ := weightedTrace b p.1 * p.2 / (N : ℝ)
  let R (g : Fin N → ℝ) : (Fin N → ℝ) × ℝ := (normalizedWeights g, ∑ i, g i)
  have hT : Measurable T :=
    (((measurable_weightedTrace b).comp measurable_fst).mul measurable_snd).div_const _
  have hR : Measurable R := (measurable_normalizedWeights N).prodMk (by fun_prop)
  have hmap : (gammaRow N).map R = (dirichletWeights N thetaOne).prod (gammaMeasure N 1) := by
    have h := gammaPi_map_normalizedWeights_sum hN (fun _ => (1 : ℝ)) (fun _ => zero_lt_one)
    simpa [gammaRow, R, dirichletWeights_eq_map_normalizedWeights, thetaOne] using h
  have heq : (gammaRow N).map (weightedTrace fun i => b i / (N : ℝ)) =
      ((dirichletWeights N thetaOne).prod (gammaMeasure N 1)).map T := by
    rw [← hmap, Measure.map_map hT hR]
    apply Measure.map_congr
    filter_upwards [show ∀ᵐ g ∂gammaRow N, 0 < ∑ i, g i from
      independentGamma_sum_pos hN thetaOne] with g hg
    simp only [Function.comp_apply, weightedTrace, T, R, normalizedWeights]
    rw [Finset.sum_mul, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    have hne : (∑ j, g j) ≠ 0 := hg.ne'
    field_simp
  rw [rankOneEmbeddedBoundary, heq, charFun_apply_real,
    integral_map hT.aemeasurable (by fun_prop)]
  letI : IsProbabilityMeasure (gammaMeasure N 1) :=
    isProbabilityMeasure_gammaMeasure (by exact_mod_cast hN) zero_lt_one
  let F (p : (Fin N → ℝ) × ℝ) : ℂ := Complex.exp ((z : ℂ) * (T p : ℂ) * Complex.I)
  have hm : Measurable F := by
    unfold F
    fun_prop
  have hF : Integrable F ((dirichletWeights N thetaOne).prod (gammaMeasure N 1)) := by
    apply (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
    exact Eventually.of_forall fun p => by
      simpa only [F, splineFourierPhase, Complex.ofReal_mul] using
        (norm_splineFourierPhase z (T p)).le
  change (∫ p, F p ∂(dirichletWeights N thetaOne).prod (gammaMeasure N 1)) = _
  rw [integral_prod _ hF, rankOneSpline, integral_map (measurable_weightedTrace b).aemeasurable
    (by unfold splineFourierFactor; fun_prop)]
  apply integral_congr_ae
  filter_upwards with w
  rw [← charFun_gamma_radius_map N hN z (weightedTrace b w), charFun_apply_real,
    integral_map (by fun_prop) (by fun_prop)]

/-- The characteristic function of the finite embedded row is the product
of the transforms of its independent exponentials. -/
theorem charFun_rankOneEmbeddedBoundary_product {N : ℕ} (b : Fin N → ℝ) (z : ℝ) :
    charFun (rankOneEmbeddedBoundary b) z =
      ∏ i, (1 - ((z * (b i / N) : ℝ) : ℂ) * Complex.I)⁻¹ := by
  letI : IsProbabilityMeasure (gammaMeasure (1 : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure zero_lt_one zero_lt_one
  rw [rankOneEmbeddedBoundary, charFun_apply_real,
    integral_map (measurable_weightedTrace _).aemeasurable (by fun_prop)]
  have hc (i : Fin N) :
      (∫ r : ℝ, Complex.exp ((↑(z * (b i / (N : ℝ)) * r)) * Complex.I)
        ∂gammaMeasure 1 1) =
        (1 - ((z * (b i / (N : ℝ)) : ℝ) : ℂ) * Complex.I)⁻¹ := by
    have h := charFun_gammaMeasure (a := 1) (r := 1) zero_lt_one zero_lt_one
      (z * (b i / (N : ℝ)))
    rw [charFun_apply_real, Complex.ofReal_one, div_one, Complex.cpow_neg, Complex.cpow_one] at h
    simpa only [Complex.ofReal_mul, mul_comm Complex.I] using h
  have he (g : Fin N → ℝ) :
      Complex.exp ((z : ℂ) * (weightedTrace (fun i => b i / (N : ℝ)) g : ℂ) * Complex.I) =
        ∏ i, Complex.exp ((↑(z * (b i / (N : ℝ)) * g i)) * Complex.I) := by
    unfold weightedTrace
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [he, gammaRow]
  rw [integral_fintype_prod_eq_prod
    (fun (i : Fin N) (r : ℝ) => Complex.exp ((↑(z * (b i / (N : ℝ)) * r)) * Complex.I))]
  simp only [hc]

/-- The Laplace transform at a nonnegative parameter for a nonnegative
finite row. The factors use the same division by rank as the embedding. -/
theorem integral_exp_neg_rankOneEmbeddedBoundary {N : ℕ} (b : Fin N → ℝ)
    (hb : ∀ i, 0 ≤ b i) {s : ℝ} (hs : 0 ≤ s) :
    (∫ y, Real.exp (-(s * y)) ∂rankOneEmbeddedBoundary b) =
      ∏ i, (1 + s * (b i / (N : ℝ)))⁻¹ := by
  letI : IsProbabilityMeasure (gammaMeasure (1 : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure zero_lt_one zero_lt_one
  let a (i : Fin N) : ℝ := -(s * (b i / (N : ℝ)))
  have hfactor (i : Fin N) :
      (∫ r : ℝ, Real.exp (a i * r) ∂gammaMeasure 1 1) = (1 + s * (b i / (N : ℝ)))⁻¹ := by
    have h : a i < 1 := by
      exact (neg_nonpos.mpr (mul_nonneg hs (div_nonneg (hb i) (Nat.cast_nonneg N)))).trans_lt one_pos
    have hm := mgf_id_gammaMeasure (a := 1) (r := 1) zero_lt_one zero_lt_one h
    change (∫ r : ℝ, Real.exp (a i * r) ∂gammaMeasure 1 1) = (1 / (1 - a i)) ^ (1 : ℝ) at hm
    simpa only [Real.rpow_one, one_div, a, sub_neg_eq_add] using hm
  have he (r : Fin N → ℝ) :
      Real.exp (-(s * weightedTrace (fun i => b i / (N : ℝ)) r)) =
        ∏ i, Real.exp (a i * r i) := by
    rw [← Real.exp_sum]
    congr 1
    simp only [weightedTrace, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => by unfold a; ring
  have hm : Measurable (fun y : ℝ => Real.exp (-(s * y))) := by fun_prop
  rw [rankOneEmbeddedBoundary, integral_map (measurable_weightedTrace _).aemeasurable
    hm.aestronglyMeasurable]
  simp only [he, gammaRow]
  rw [integral_fintype_prod_eq_prod (fun i r => Real.exp (a i * r))]
  simp only [hfactor]



theorem eventually_uniform_rankOneSpline {g : ℝ → ℂ}
    (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ b : Fin N → ℝ,
      ‖(∫ w, g w ∂rankOneEmbeddedBoundary b) - (∫ w, g w ∂rankOneSpline b)‖ < ε := by
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    eventually_uniform_rankOne_spline_test (hg.continuous.integrable_of_hasCompactSupport hs)
      (integrable_fourier_of_contDiff_hasCompactSupport hg hs) hg.continuous hε]
    with N hN hlim
  intro b
  exact hlim (rankOneSpline b) (rankOneEmbeddedBoundary b) inferInstance inferInstance
    (charFun_rankOneEmbeddedBoundary_eq_spline hN b)

/-- The pinned Dixon–Anderson system at parameter one has the scalar spline
law as its bottom projection, including rows with repeated knots. -/
theorem finiteBottomKernel_one_eq_rankOneSpline (n : ℕ) (b : Row (n + 1)) :
    finiteBottomKernel (.finite thetaOne) n b = rankOneSpline b.val :=
  finiteBottomKernel_dirichlet thetaOne n b

/-- The exponential trace is the scalar boundary law of the embedded row
in the pinned Orbital Beta model. -/
theorem rankOneEmbeddedBoundary_eq_finiteDiagonalLaw (a : Array) (n : ℕ) :
    rankOneEmbeddedBoundary (a n).val = finiteDiagonalLaw thetaOne (rowBoundary a n) := by
  rw [← unnormalizedGammaTrace_law thetaOne a n]
  let π (g : ℕ → ℝ) : Fin (n + 1) → ℝ := fun j => g j.val
  let f := weightedTrace (fun j : Fin (n + 1) => (a n).val j / ((n + 1 : ℕ) : ℝ))
  have hπ : Measurable π := measurable_pi_iff.mpr fun j => measurable_pi_apply j.val
  have hf : Measurable f := measurable_weightedTrace _
  change (gammaRow (n + 1)).map f =
    (gammaTraceNoise thetaOne).map (unnormalizedGammaTrace thetaOne (a n))
  have hmap : (gammaTraceNoise thetaOne).map π = gammaRow (n + 1) :=
    gammaTraceNoise_map_fin thetaOne (n + 1)
  rw [← hmap, Measure.map_map hf hπ]
  congr 1
  funext g
  simp only [Function.comp_apply, f, π, weightedTrace, unnormalizedGammaTrace, thetaOne, div_one]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end ISDE.Approximation
