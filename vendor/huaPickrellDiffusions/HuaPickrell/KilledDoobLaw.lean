module

public import HuaPickrell.KilledVandermonde
public import HuaPickrell.KilledProductLaw
public import HuaPickrell.ScalarGaugeLaw
import Mathlib.Tactic

/-! The actual horizon-reweighted independent product law has the normalized
Hua–Pickrell determinant density. No interacting-SDE identification is asserted. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology BigOperators

namespace HuaPickrell.KilledDoobLaw

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The deterministic terminal Vandermonde factor. -/
noncomputable def terminalFactor (s : ℂ) (x : Fin n → ℝ) (T : Time) (y : Fin n → ℝ) : ℝ :=
  Real.exp (-eigenvalue s n * (T : ℝ)) * (vandermonde y / vandermonde x)

/-- The source determinant density, written on ambient ordered rows. -/
noncomputable def rowDensity (s : ℂ) (p : TransitionDensity) (T : Time)
    (x y : Fin n → ℝ) : ℝ :=
  terminalFactor s x T y * (Matrix.of (fun i j : Fin n => p T (x i) (y j))).det

 theorem rowDensity_eq_hpDensity (s : ℂ) (p : TransitionDensity) (T : Time)
    (x y : Chamber n) : rowDensity s p T x.val y.val = hpDensity s p T x y := rfl

 theorem continuous_terminalFactor (s : ℂ) (x : Fin n → ℝ) (T : Time) :
    Continuous (terminalFactor s x T) :=
  continuous_const.mul ((KilledVandermonde.continuous_delta n).div_const _)

 theorem terminalFactor_nonneg (s : ℂ) (x : Fin n → ℝ) (hx : StrictMono x)
    (T : Time) (y : Fin n → ℝ) (hy : StrictMono y) : 0 ≤ terminalFactor s x T y :=
  mul_nonneg (Real.exp_pos _).le
    (div_nonneg (vandermonde_pos_of_strictMono hy).le (vandermonde_pos_of_strictMono hx).le)

/-- Reweighting is performed on the original supplied sample space. -/
noncomputable def horizonMeasure (s : ℂ) (x : Fin n → ℝ)
    (Z : Time → Ω → Fin n → ℝ) (T : Time) : Measure Ω :=
  μ.withDensity (fun ω => ENNReal.ofReal (KilledVandermonde.weight (eigenvalue s n) x Z T ω))

 theorem horizonMeasure_probability (D : BrownianBasis n Ω μ) (s : ℂ)
    {x : Fin n → ℝ} (hx : StrictMono x) {Z : Time → Ω → Fin n → ℝ}
    (hZ : ProductScalar.IsProductSolution D (2 - 2 * (n : ℝ) - 2 * s.re) (2 * s.im) x Z)
    (T : Time) : IsProbabilityMeasure (horizonMeasure (μ := μ) s x Z T) := by
  have hI := KilledVandermonde.mean_one D s hx hZ T
  have hN := KilledVandermonde.weight_nonneg_of_productSolution D s hx hZ T
  constructor
  rw [horizonMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hI.1 hN, hI.2]
  norm_num

noncomputable def horizonProbability (D : BrownianBasis n Ω μ) (s : ℂ)
    {x : Fin n → ℝ} (hx : StrictMono x) {Z : Time → Ω → Fin n → ℝ}
    (hZ : ProductScalar.IsProductSolution D (2 - 2 * (n : ℝ) - 2 * s.re) (2 * s.im) x Z)
    (T : Time) : ProbabilityMeasure Ω :=
  ⟨horizonMeasure s x Z T, horizonMeasure_probability D s hx hZ T⟩

/-- Collision by the horizon is null under the actual reweighted measure. -/
theorem ae_survival (D : BrownianBasis n Ω μ) (s : ℂ)
    {x : Fin n → ℝ} (hx : StrictMono x) {Z : Time → Ω → Fin n → ℝ}
    (hZ : ProductScalar.IsProductSolution D (2 - 2 * (n : ℝ) - 2 * s.re) (2 * s.im) x Z)
    (T : Time) : ∀ᵐ ω ∂horizonMeasure (μ := μ) s x Z T,
      ω ∉ KilledAlternating.collisionBy n Z T := by
  have hI := (KilledVandermonde.mean_one D s hx hZ T).1
  apply (ae_withDensity_iff' hI.aestronglyMeasurable.aemeasurable.ennreal_ofReal).mpr
  exact Eventually.of_forall fun ω hne hh => hne (by simp [KilledVandermonde.weight, hh])

/-- Every coordinate remains strictly ordered throughout the whole working
prefix almost surely under the original-space reweighted probability. -/
theorem ae_strict_prefix (D : BrownianBasis n Ω μ) (s : ℂ)
    {x : Fin n → ℝ} (hx : StrictMono x) {Z : Time → Ω → Fin n → ℝ}
    (hZ : ProductScalar.IsProductSolution D (2 - 2 * (n : ℝ) - 2 * s.re) (2 * s.im) x Z)
    (T : Time) : ∀ᵐ ω ∂horizonMeasure (μ := μ) s x Z T,
      ∀ t : Time, t ≤ T → StrictMono (Z t ω) := by
  have hI := (KilledVandermonde.mean_one D s hx hZ T).1
  apply (ae_withDensity_iff' hI.aestronglyMeasurable.aemeasurable.ennreal_ofReal).mpr
  filter_upwards [ProductScalar.productSolution_continuous D _ _ hZ,
    ProductScalar.productSolution_initial D _ _ hZ] with ω hc h0
  intro hne t ht
  have hs : ω ∉ KilledAlternating.collisionBy n Z T :=
    fun hh => hne (by simp [KilledVandermonde.weight, hh])
  apply KilledVandermonde.strictMono_of_no_collision Z t ω hc (h0 ▸ hx)
  rintro ⟨r, hr, i, j, hij, he⟩
  exact hs ⟨r, hr.trans ht, i, j, hij, he⟩

/-- Pushforward commutes with a measurable terminal reweighting. -/
theorem map_withDensity_comp {S : Type*} [MeasurableSpace S]
    (ν : Measure Ω) (X : Ω → S) (hX : Measurable X) (g : S → ℝ≥0∞) (hg : Measurable g) :
    (ν.withDensity (fun ω => g (X ω))).map X = (ν.map X).withDensity g := by
  ext A hA
  rw [Measure.map_apply hX hA, withDensity_apply _ (hX hA),
    withDensity_apply _ hA, ← lintegral_indicator (hX hA), ← lintegral_indicator hA]
  exact (lintegral_map (hg.indicator hA) hX).symm

/-- The indicator identity remains valid for the actual null-measurable
collision event; no completion of the supplied sample space is imposed. -/
theorem withDensity_indicator_nullMeasurable (ν : Measure Ω) (A : Set Ω)
    (hA : NullMeasurableSet A ν) (g : Ω → ℝ≥0∞) :
    ν.withDensity (A.indicator g) = (ν.restrict A).withDensity g := by
  calc
    _ = ν.withDensity ((toMeasurable ν A).indicator g) :=
      withDensity_congr_ae (indicator_ae_eq_of_ae_eq_set hA.toMeasurable_ae_eq).symm
    _ = (ν.restrict (toMeasurable ν A)).withDensity g :=
      withDensity_indicator (measurableSet_toMeasurable _ _) g
    _ = _ := congrArg (fun ρ : Measure Ω => ρ.withDensity g)
      (Measure.restrict_congr_set hA.toMeasurable_ae_eq)

/-- The endpoint pushforward is the actual killed terminal law reweighted by
the terminal Vandermonde factor. -/
theorem map_horizonMeasure (D : BrownianBasis n Ω μ) (s : ℂ)
    {x : Fin n → ℝ} {Z : Time → Ω → Fin n → ℝ}
    (hZ : ProductScalar.IsProductSolution D (2 - 2 * (n : ℝ) - 2 * s.re) (2 * s.im) x Z)
    (T : Time) :
    (horizonMeasure (μ := μ) s x Z T).map (Z T) =
      (KilledProductLaw.killedTerminalLaw (μ := μ) Z T).withDensity
        (fun y => ENNReal.ofReal (terminalFactor s x T y)) := by
  have hZa := ProductScalar.productSolution_adapted D _ _ hZ
  have hZc := ProductScalar.productSolution_continuous D _ _ hZ
  have hZm : Measurable (Z T) := ((hZa T).mono (D.filtration.le _)).measurable
  have hS := (KilledAlternating.collisionBy_nullMeasurableSet D.filtration n Z hZa hZc T).compl
  have he : (fun ω => ENNReal.ofReal (KilledVandermonde.weight (eigenvalue s n) x Z T ω)) =
      (KilledAlternating.collisionBy n Z T)ᶜ.indicator
        (fun ω => ENNReal.ofReal (terminalFactor s x T (Z T ω))) := by
    classical
    funext ω
    by_cases h : ω ∈ KilledAlternating.collisionBy n Z T <;>
      simp [KilledVandermonde.weight, h, terminalFactor, mul_div_assoc]
  rw [horizonMeasure, he, withDensity_indicator_nullMeasurable μ _ hS]
  have hm := map_withDensity_comp (μ.restrict (KilledAlternating.collisionBy n Z T)ᶜ)
    (Z T) hZm (fun y => ENNReal.ofReal (terminalFactor s x T y))
    (continuous_terminalFactor s x T).measurable.ennreal_ofReal
  exact hm

/-- Exact determinant density of the actual horizon-reweighted independent
scalar product endpoint, with the source exponential and Vandermonde ratio. -/
theorem terminal_density_law (D : BrownianBasis n Ω μ) (s : ℂ)
    {x : Fin n → ℝ} (hx : StrictMono x) {Z : Time → Ω → Fin n → ℝ}
    (hZ : ProductScalar.IsProductSolution D (2 - 2 * (n : ℝ) - 2 * s.re) (2 * s.im) x Z)
    {T : Time} (hT : 0 < T) :
    (∀ y, StrictMono y → 0 ≤ rowDensity s (ScalarGauge.primalDensity s n) T x y) ∧
      (horizonMeasure (μ := μ) s x Z T).map (Z T) =
        (volume.restrict {y : Fin n → ℝ | StrictMono y}).withDensity
          (fun y => ENNReal.ofReal (rowDensity s (ScalarGauge.primalDensity s n) T x y)) := by
  let p := fun i (y : ℝ) => ScalarGauge.primalDensity s n T (x i) y
  have hScalar := ScalarGauge.isScalarDiffusion_primal.{0} s n
  have hp : ∀ i, Integrable (p i) volume := fun i =>
    ScalarGauge.integrable_density _ _ hT (x i)
  have hpC : ∀ i, Continuous (p i) := by
    intro i
    have hc := (hScalar.2.1 T hT).comp
      ((continuous_const : Continuous (fun _ : ℝ => x i)).prodMk continuous_id)
    exact hc
  have hp0 : ∀ i y, 0 ≤ p i y := fun i => (hScalar.2.2 T hT (x i)).1
  have hpLaw : ∀ i, (ScalarEndpoint.semigroup (2 - 2 * (n : ℝ) - 2 * s.re) (2 * s.im)).kernel T (x i) =
      volume.withDensity (fun y => ENNReal.ofReal (p i y)) :=
    fun i => (hScalar.2.2 T hT (x i)).2
  obtain ⟨hdet, hKM⟩ := KilledProductLaw.killedTerminalLaw_eq_withDensity D _ _ x hx Z hZ T p hp hpC hp0 hpLaw
  have hdetC : Continuous (KilledDeterminant.determinantDensity p) := by
    unfold KilledDeterminant.determinantDensity
    apply Continuous.matrix_det
    exact continuous_pi fun i => continuous_pi fun j => (hpC i).comp (continuous_apply j)
  constructor
  · intro y hy
    exact mul_nonneg (terminalFactor_nonneg s x hx T y hy) (hdet y hy)
  · rw [map_horizonMeasure D s hZ T, hKM,
      ← withDensity_mul _ hdetC.measurable.ennreal_ofReal
        (continuous_terminalFactor s x T).measurable.ennreal_ofReal]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure (Fin n → ℝ)))
      (isOpen_strictRows n).measurableSet] with y hy
    change ENNReal.ofReal (KilledDeterminant.determinantDensity p y) *
      ENNReal.ofReal (terminalFactor s x T y) = ENNReal.ofReal (rowDensity s (ScalarGauge.primalDensity s n) T x y)
    rw [← ENNReal.ofReal_mul (hdet y hy)]
    congr 1
    unfold rowDensity
    dsimp [p, KilledDeterminant.determinantDensity]
    ring

/-- The original Hua–Pickrell density is pointwise nonnegative on strict
chamber rows for this actual horizon-reweighted law. -/
theorem hpDensity_nonneg (D : BrownianBasis n Ω μ) (s : ℂ)
    {x : Chamber n} (hx : Strict x) {Z : Time → Ω → Fin n → ℝ}
    (hZ : ProductScalar.IsProductSolution D (2 - 2 * (n : ℝ) - 2 * s.re) (2 * s.im) x.val Z)
    {T : Time} (hT : 0 < T) (y : Chamber n) (hy : Strict y) :
    0 ≤ hpDensity s (ScalarGauge.primalDensity s n) T x y :=
  (terminal_density_law D s hx hZ hT).1 y.val hy

end HuaPickrell.KilledDoobLaw
