module

public import HuaPickrell.DoobCutoffExhaustion
public import HuaPickrell.KilledDoobLaw
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Tactic

/-! Removing compact history cutoffs from localized physical/product gauge tests. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology BigOperators BoundedContinuousFunction

namespace HuaPickrell.DoobCutoffLimitLaw

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

noncomputable def lampertiRow (z : Fin n → ℝ) : Fin n → ℝ := fun i => Real.arsinh (z i)

 theorem continuous_lampertiRow : Continuous (@lampertiRow n) :=
  continuous_pi fun i => Real.continuous_arsinh.comp (continuous_apply i)

noncomputable def pathCutoff (k : ℕ) (Y : Time → Ω → Fin n → ℝ) (T : Time) (ω : Ω) : ℝ :=
  DoobCutoffExhaustion.cutoff k (fun t => lampertiRow (Y t ω)) T

omit [MeasurableSpace Ω] in
theorem pathCutoff_mem_Icc (k : ℕ) (Y : Time → Ω → Fin n → ℝ) (T : Time) (ω : Ω) :
    pathCutoff k Y T ω ∈ Icc (0 : ℝ) 1 := DoobCutoffExhaustion.cutoff_mem_Icc _ _ _

/-- On a continuous strict physical prefix, its Lamperti history cutoff is eventually one. -/
theorem pathCutoff_eventually_one (Y : Time → Fin n → ℝ) (hY : Continuous Y) (T : Time)
    (hs : ∀ t ≤ T, StrictMono (Y t)) :
    ∀ᶠ k : ℕ in atTop, DoobCutoffExhaustion.cutoff k (fun t => lampertiRow (Y t)) T = 1 :=
  DoobCutoffExhaustion.cutoff_eventually_one _ (continuous_lampertiRow.comp hY) T
    (fun t ht => Real.arsinh_strictMono.comp (hs t ht))

omit [MeasurableSpace Ω] in
/-- A physical collision gives a Lamperti collision and makes every history cutoff zero. -/
theorem pathCutoff_eq_zero_of_collision (Z : Time → Ω → Fin n → ℝ) (T : Time) (ω : Ω)
    (hc : Continuous (fun t => Z t ω)) (hh : ω ∈ KilledAlternating.collisionBy n Z T) (k : ℕ) :
    pathCutoff k Z T ω = 0 := by
  apply DoobCutoffExhaustion.cutoff_eq_zero_of_collision _ (continuous_lampertiRow.comp hc) T _ k
  obtain ⟨t, ht, i, j, hij, he⟩ := hh
  exact ⟨t, ht, i, j, hij, congrArg Real.arsinh he⟩

omit [MeasurableSpace Ω] in
/-- The cutoff terminal factor is eventually exactly the killed weight on
every continuous path from the prescribed strict row. -/
theorem product_cutoff_eventually_weight (s : ℂ) (x : Fin n → ℝ) (hx : StrictMono x)
    (Z : Time → Ω → Fin n → ℝ) (T : Time) (ω : Ω)
    (hc : Continuous (fun t => Z t ω)) (h0 : Z 0 ω = x) :
    ∀ᶠ k : ℕ in atTop,
      pathCutoff k Z T ω * KilledDoobLaw.terminalFactor s x T (Z T ω) =
        KilledVandermonde.weight (eigenvalue s n) x Z T ω := by
  classical
  by_cases hh : ω ∈ KilledAlternating.collisionBy n Z T
  · exact Eventually.of_forall fun k => by
      rw [pathCutoff_eq_zero_of_collision Z T ω hc hh k, zero_mul]
      simp [KilledVandermonde.weight, hh]
  · have hs : ∀ t ≤ T, StrictMono (Z t ω) := by
      intro t ht
      apply KilledVandermonde.strictMono_of_no_collision Z t ω hc (h0 ▸ hx)
      rintro ⟨r, hr, i, j, hij, he⟩
      exact hh ⟨r, hr.trans ht, i, j, hij, he⟩
    filter_upwards [pathCutoff_eventually_one (fun t => Z t ω) hc T hs] with k hk
    change pathCutoff k Z T ω = 1 at hk
    simp only [hk, one_mul, KilledVandermonde.weight, Set.indicator_of_mem (show ω ∈ (KilledAlternating.collisionBy n Z T)ᶜ from hh),
      KilledDoobLaw.terminalFactor, mul_div_assoc]

omit [MeasurableSpace Ω] in
/-- The precise integrable domination on product paths uses the killed
weight, since a colliding continuous path has identically zero cutoff. -/
theorem product_cutoff_bound (s : ℂ) (x : Fin n → ℝ) (hx : StrictMono x)
    (Z : Time → Ω → Fin n → ℝ) (T : Time) (ω : Ω)
    (hc : Continuous (fun t => Z t ω)) (h0 : Z 0 ω = x)
    (f : (Fin n → ℝ) →ᵇ ℝ) (k : ℕ) :
    ‖pathCutoff k Z T ω * KilledDoobLaw.terminalFactor s x T (Z T ω) * f (Z T ω)‖ ≤
      KilledVandermonde.weight (eigenvalue s n) x Z T ω * ‖f‖ := by
  classical
  by_cases hh : ω ∈ KilledAlternating.collisionBy n Z T
  · simp [pathCutoff_eq_zero_of_collision Z T ω hc hh k, KilledVandermonde.weight, hh]
  · have hweight : KilledVandermonde.weight (eigenvalue s n) x Z T ω =
        KilledDoobLaw.terminalFactor s x T (Z T ω) := by
      simp [KilledVandermonde.weight, hh, KilledDoobLaw.terminalFactor, mul_div_assoc]
    have hnon : 0 ≤ KilledDoobLaw.terminalFactor s x T (Z T ω) := by
      rw [← hweight]
      exact KilledVandermonde.weight_nonneg _ x hx Z T ω hc h0
    have hχ := pathCutoff_mem_Icc k Z T ω
    rw [hweight, norm_mul, norm_mul, Real.norm_eq_abs, abs_of_nonneg hχ.1,
      Real.norm_eq_abs, abs_of_nonneg hnon]
    calc
      _ ≤ (1 * KilledDoobLaw.terminalFactor s x T (Z T ω)) * ‖f‖ := by
        gcongr
        · exact hχ.2
        · exact f.norm_coe_le_norm _
      _ = _ := by rw [one_mul]

/-- Physical cutoff tests converge to their actual terminal expectations. -/
theorem physical_test_limit (Y : Time → Ω → Fin n → ℝ) (T : Time)
    (hYc : ∀ᵐ ω ∂μ, Continuous (fun t => Y t ω))
    (hYs : ∀ᵐ ω ∂μ, ∀ t ≤ T, StrictMono (Y t ω)) (hYm : Measurable (Y T))
    (hχ : ∀ k, AEStronglyMeasurable (pathCutoff k Y T) μ) (f : (Fin n → ℝ) →ᵇ ℝ) :
    Tendsto (fun k => ∫ ω, pathCutoff k Y T ω * f (Y T ω) ∂μ) atTop
      (𝓝 (∫ ω, f (Y T ω) ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
  · exact fun k => (hχ k).mul (f.continuous.measurable.comp hYm).aestronglyMeasurable
  · exact integrable_const _
  · intro k
    exact Eventually.of_forall fun ω => by
      have hb := pathCutoff_mem_Icc k Y T ω
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hb.1]
      exact (mul_le_mul_of_nonneg_right hb.2 (norm_nonneg _)).trans
        (by simpa only [one_mul] using f.norm_coe_le_norm (Y T ω))
  · filter_upwards [hYc, hYs] with ω hc hs
    apply tendsto_const_nhds.congr'
    filter_upwards [pathCutoff_eventually_one (fun t => Y t ω) hc T hs] with k hk
    change DoobCutoffExhaustion.cutoff k (fun t => lampertiRow (Y t ω)) T = 1 at hk
    simp only [pathCutoff, hk, one_mul]

/-- Product cutoff tests converge to the actual killed Vandermonde weighted expectation. -/
theorem product_test_limit (D : BrownianBasis n Ω μ) (s : ℂ) {x : Fin n → ℝ}
    (hx : StrictMono x) {Z : Time → Ω → Fin n → ℝ}
    (hZ : ProductScalar.IsProductSolution D (2 - 2 * (n : ℝ) - 2 * s.re) (2 * s.im) x Z)
    (T : Time) (hχ : ∀ k, AEStronglyMeasurable (pathCutoff k Z T) μ)
    (f : (Fin n → ℝ) →ᵇ ℝ) :
    Tendsto (fun k => ∫ ω, pathCutoff k Z T ω * KilledDoobLaw.terminalFactor s x T (Z T ω) *
      f (Z T ω) ∂μ) atTop
      (𝓝 (∫ ω, KilledVandermonde.weight (eigenvalue s n) x Z T ω * f (Z T ω) ∂μ)) := by
  have hZm : Measurable (Z T) :=
    ((ProductScalar.productSolution_adapted D _ _ hZ T).mono (D.filtration.le T)).measurable
  have hm := (KilledDoobLaw.continuous_terminalFactor s x T).measurable.comp hZm
  have hI := (KilledVandermonde.mean_one D s hx hZ T).1
  apply tendsto_integral_of_dominated_convergence
    (fun ω => KilledVandermonde.weight (eigenvalue s n) x Z T ω * ‖f‖)
  · exact fun k => ((hχ k).mul hm.aestronglyMeasurable).mul
      (f.continuous.measurable.comp hZm).aestronglyMeasurable
  · exact hI.mul_const _
  · intro k
    filter_upwards [ProductScalar.productSolution_continuous D _ _ hZ,
      ProductScalar.productSolution_initial D _ _ hZ] with ω hc h0
    exact product_cutoff_bound s x hx Z T ω hc h0 f k
  · filter_upwards [ProductScalar.productSolution_continuous D _ _ hZ,
      ProductScalar.productSolution_initial D _ _ hZ] with ω hc h0
    apply tendsto_const_nhds.congr'
    filter_upwards [product_cutoff_eventually_weight s x hx Z T ω hc h0] with k hk
    rw [hk]

/-- The localized integral identity to be supplied by the common-reference
gauge calculation. History-cutoff measurability is kept separate and explicit. -/
def LocalizedTests (s : ℂ) (x : Fin n → ℝ)
    (Y Z : Time → Ω → Fin n → ℝ) (T : Time) : Prop :=
  ∀ (k : ℕ) (f : (Fin n → ℝ) →ᵇ ℝ),
    (∫ ω, pathCutoff k Y T ω * f (Y T ω) ∂μ) =
      ∫ ω, pathCutoff k Z T ω * KilledDoobLaw.terminalFactor s x T (Z T ω) * f (Z T ω) ∂μ

/-- Dominated convergence removes every compact history cutoff in the
localized test identity. -/
theorem terminal_test_eq (D : BrownianBasis n Ω μ) (s : ℂ) {x : Fin n → ℝ}
    (hx : StrictMono x) (Y : Time → Ω → Fin n → ℝ)
    (hYc : ∀ᵐ ω ∂μ, Continuous (fun t => Y t ω))
    (T : Time) (hYs : ∀ᵐ ω ∂μ, ∀ t ≤ T, StrictMono (Y t ω)) (hYm : Measurable (Y T))
    {Z : Time → Ω → Fin n → ℝ}
    (hZ : ProductScalar.IsProductSolution D (2 - 2 * (n : ℝ) - 2 * s.re) (2 * s.im) x Z)
    (hχY : ∀ k, AEStronglyMeasurable (pathCutoff k Y T) μ)
    (hχZ : ∀ k, AEStronglyMeasurable (pathCutoff k Z T) μ)
    (hLocal : LocalizedTests (μ := μ) s x Y Z T) (f : (Fin n → ℝ) →ᵇ ℝ) :
    (∫ ω, f (Y T ω) ∂μ) =
      ∫ ω, KilledVandermonde.weight (eigenvalue s n) x Z T ω * f (Z T ω) ∂μ := by
  have hYL := physical_test_limit Y T hYc hYs hYm hχY f
  have hZL := product_test_limit D s hx hZ T hχZ f
  have he : (fun k => ∫ ω, pathCutoff k Y T ω * f (Y T ω) ∂μ) =
      (fun k => ∫ ω, pathCutoff k Z T ω * KilledDoobLaw.terminalFactor s x T (Z T ω) * f (Z T ω) ∂μ) :=
    funext fun k => hLocal k f
  rw [← he] at hZL
  exact tendsto_nhds_unique hYL hZL

/-- Integration under the actual original-space horizon reweighting. -/
theorem integral_horizonMeasure (D : BrownianBasis n Ω μ) (s : ℂ) {x : Fin n → ℝ}
    (hx : StrictMono x) {Z : Time → Ω → Fin n → ℝ}
    (hZ : ProductScalar.IsProductSolution D (2 - 2 * (n : ℝ) - 2 * s.re) (2 * s.im) x Z)
    (T : Time) (g : Ω → ℝ) :
    (∫ ω, g ω ∂KilledDoobLaw.horizonMeasure (μ := μ) s x Z T) =
      ∫ ω, KilledVandermonde.weight (eigenvalue s n) x Z T ω * g ω ∂μ := by
  have hI := (KilledVandermonde.mean_one D s hx hZ T).1
  have hN := KilledVandermonde.weight_nonneg_of_productSolution D s hx hZ T
  rw [KilledDoobLaw.horizonMeasure, integral_withDensity_eq_integral_toReal_smul₀
    hI.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hN] with ω hn
  rw [ENNReal.toReal_ofReal hn, smul_eq_mul]

/-- C_c tests identify the physical terminal distribution with the actual
horizon-reweighted independent product endpoint distribution. -/
theorem map_eq_of_localized_tests (D : BrownianBasis n Ω μ) (s : ℂ) {x : Fin n → ℝ}
    (hx : StrictMono x) (Y : Time → Ω → Fin n → ℝ)
    (hYc : ∀ᵐ ω ∂μ, Continuous (fun t => Y t ω))
    (T : Time) (hYs : ∀ᵐ ω ∂μ, ∀ t ≤ T, StrictMono (Y t ω)) (hYm : Measurable (Y T))
    {Z : Time → Ω → Fin n → ℝ}
    (hZ : ProductScalar.IsProductSolution D (2 - 2 * (n : ℝ) - 2 * s.re) (2 * s.im) x Z)
    (hχY : ∀ k, AEStronglyMeasurable (pathCutoff k Y T) μ)
    (hχZ : ∀ k, AEStronglyMeasurable (pathCutoff k Z T) μ)
    (hLocal : LocalizedTests (μ := μ) s x Y Z T) :
    μ.map (Y T) = (KilledDoobLaw.horizonMeasure (μ := μ) s x Z T).map (Z T) := by
  let _ : IsProbabilityMeasure (KilledDoobLaw.horizonMeasure (μ := μ) s x Z T) :=
    KilledDoobLaw.horizonMeasure_probability D s hx hZ T
  have hZm : Measurable (Z T) :=
    ((ProductScalar.productSolution_adapted D _ _ hZ T).mono (D.filtration.le T)).measurable
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro g
  let f := g.toBoundedContinuousFunction
  calc
    _ = ∫ ω, f (Y T ω) ∂μ := integral_map hYm.aemeasurable g.continuous.aestronglyMeasurable
    _ = ∫ ω, KilledVandermonde.weight (eigenvalue s n) x Z T ω * f (Z T ω) ∂μ :=
      terminal_test_eq D s hx Y hYc T hYs hYm hZ hχY hχZ hLocal f
    _ = ∫ ω, f (Z T ω) ∂KilledDoobLaw.horizonMeasure (μ := μ) s x Z T :=
      (integral_horizonMeasure D s hx hZ T (fun ω => f (Z T ω))).symm
    _ = _ := (integral_map hZm.aemeasurable g.continuous.aestronglyMeasurable).symm

/-- Actual strong physical HP paths from a strict start satisfy the exact
terminal law once their localized common-reference cutoff tests agree. -/
theorem strongHP_terminalLaw_eq (D : BrownianBasis n Ω μ) (s : ℂ) {x : Chamber n}
    (hx : Strict x) (X : Time → Ω → Chamber n) (hX : IsStrongHPPath s D x X)
    {Z : Time → Ω → Fin n → ℝ}
    (hZ : ProductScalar.IsProductSolution D (2 - 2 * (n : ℝ) - 2 * s.re) (2 * s.im) x.val Z)
    (T : Time)
    (hχX : ∀ k, AEStronglyMeasurable (pathCutoff k (fun t ω => (X t ω).val) T) μ)
    (hχZ : ∀ k, AEStronglyMeasurable (pathCutoff k Z T) μ)
    (hLocal : LocalizedTests (μ := μ) s x.val (fun t ω => (X t ω).val) Z T) :
    μ.map (fun ω => (X T ω).val) =
      (KilledDoobLaw.horizonMeasure (μ := μ) s x.val Z T).map (Z T) := by
  have hYc : ∀ᵐ ω ∂μ, Continuous (fun t => (X t ω).val) :=
    hX.1.1.continuous.mono fun ω hc => continuous_subtype_val.comp hc
  have hYs : ∀ᵐ ω ∂μ, ∀ t ≤ T, StrictMono (X t ω).val := by
    filter_upwards [hX.1.1.initial, hX.2.1] with ω h0 hs
    intro t _
    by_cases ht : t = 0
    · subst t
      simpa only [Strict, h0] using hx
    · exact hs t (pos_of_ne_zero ht)
  have hYm : Measurable (fun ω => (X T ω).val) :=
    ((continuous_subtype_val.comp_stronglyMeasurable (hX.1.1.adapted T)).mono (D.filtration.le T)).measurable
  exact map_eq_of_localized_tests D s hx (fun t ω => (X t ω).val) hYc T hYs hYm hZ hχX hχZ hLocal

end HuaPickrell.DoobCutoffLimitLaw
