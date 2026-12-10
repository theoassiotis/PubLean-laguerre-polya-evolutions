module

public import GLNSpde.Finite.LogConvolution
public import InterlacingDiffusions.Kernel.BrownianDensity

/-! Analytic transition and corner kernels on strictly increasing logarithmic
rows. Includes normalization and the adjacent-level kernel identity. -/

@[expose] public section

noncomputable section

open Set MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped BigOperators ENNReal NNReal

namespace GLNSpde

private theorem glLogVandermonde_pos {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x) :
    0 < glLogVandermonde x := vandermonde_pos (Real.exp_strictMono.comp hx)

private theorem glLogVandermonde_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : Monotone x) :
    0 ≤ glLogVandermonde x := vandermonde_nonneg (Real.exp_monotone.comp hx)

theorem continuous_glLogVandermonde {n : ℕ} :
    Continuous (glLogVandermonde : (Fin n → ℝ) → ℝ) :=
  continuous_vandermonde.comp (continuous_pi fun i => Real.continuous_exp.comp (continuous_apply i))

theorem continuous_glLogGaussian_det (θ : ℝ) (n : ℕ) (t : ℝ≥0) :
    Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      determinantKernel (glLogGaussian θ n t) p.1 p.2) := by
  have h : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      ((fun i => p.1 i + glLogDrift θ n * t), p.2)) :=
    (continuous_pi fun i => ((continuous_apply i).comp continuous_fst).add continuous_const).prodMk
      continuous_snd
  simpa only [glLogGaussian, determinantKernel, Function.comp_def, Function.uncurry]
    using (continuous_gaussian_determinant n t).comp h

private theorem measurable_glLogDoobDensity (θ : ℝ) (n : ℕ) (t : ℝ≥0) :
    Measurable (Function.uncurry (glLogDoobDensity θ (n := n) t)) := by
  unfold Function.uncurry glLogDoobDensity glLogDoobNumerator
  exact ((measurable_const.mul (continuous_glLogVandermonde.measurable.comp
    measurable_fst)).inv).mul
    ((continuous_glLogGaussian_det θ n t).measurable.mul
      (continuous_glLogVandermonde.measurable.comp measurable_snd))

private theorem glLIntegral_chamber_indicator {n : ℕ} (S : Set (Fin n → ℝ))
    (hS : MeasurableSet S) (hmon : ∀ y ∈ S, Monotone y)
    {f : (Fin n → ℝ) → ℝ} (hi : IntegrableOn f S) (hn : ∀ y ∈ S, 0 ≤ f y) :
    (∫⁻ y : StrictY n, S.indicator (fun y => ENNReal.ofReal (f y)) y.val
      ∂chamberVolume n) = ENNReal.ofReal (∫ y in S, f y) := by
  have hae : ∀ᵐ y : Fin n → ℝ ∂volume.restrict S, y ∈ strictChamber n := by
    filter_upwards [ae_restrict_of_ae (ae_injective_tuple volume n), ae_restrict_mem hS]
      with y hinj hy
    exact (hmon y hy).strictMono_of_injective hinj
  rw [lintegral_chamberVolume n, lintegral_indicator hS, Measure.restrict_comm hS,
    Measure.restrict_eq_self_of_ae_mem hae, ofReal_integral_eq_lintegral_ofReal hi]
  filter_upwards [ae_restrict_mem hS] with y hy using hn y hy

/-- The strict positive-time density (25) as an actual Markov kernel on
strict log rows. At time zero it is the identity kernel. -/
def glLogDoobKernel (θ : ℝ) (n : ℕ) (t : ℝ≥0) : Kernel (StrictY n) (StrictY n) :=
  if t = 0 then Kernel.id else densityKernel (chamberVolume n)
    (fun x y => ENNReal.ofReal (glLogDoobDensity θ t x.val y.val))

private theorem measurable_glLogDoobDensity_strict (θ : ℝ) (n : ℕ) (t : ℝ≥0) :
    Measurable (Function.uncurry (fun (x y : StrictY n) =>
      ENNReal.ofReal (glLogDoobDensity θ t x.val y.val))) :=
  ((measurable_glLogDoobDensity θ n t).comp
    ((measurable_subtype_coe.comp measurable_fst).prodMk
      (measurable_subtype_coe.comp measurable_snd))).ennreal_ofReal

/-- The strict positive-time kernel is the indicated measure with density
against chamber Lebesgue measure. -/
theorem glLogDoobKernel_apply_of_ne_zero (θ : ℝ) {n : ℕ} {t : ℝ≥0}
    (ht : t ≠ 0) (x : StrictY n) :
    glLogDoobKernel θ n t x = (chamberVolume n).withDensity
      (fun y : StrictY n => ENNReal.ofReal (glLogDoobDensity θ t x.val y.val)) := by
  rw [glLogDoobKernel, ite_eq_right ht, densityKernel_apply _
    (measurable_glLogDoobDensity_strict θ n t)]

instance glLogDoobKernel_isMarkov (θ : ℝ) (n : ℕ) (t : ℝ≥0) :
    IsMarkovKernel (glLogDoobKernel θ n t) := by
  by_cases ht : t = 0
  · rw [glLogDoobKernel, ite_eq_left ht]
    infer_instance
  rw [glLogDoobKernel, ite_eq_right ht]
  constructor
  intro x
  constructor
  rw [densityKernel_apply_set _ (measurable_glLogDoobDensity_strict θ n t), Measure.restrict_univ,
    lintegral_chamberVolume n (fun y => ENNReal.ofReal (glLogDoobDensity θ t x.val y))]
  have hi := (integrableOn_glLogDoobNumerator θ x.val ht).const_mul
    (Real.exp (glVandermondeRate θ n * t) * glLogVandermonde x.val)⁻¹
  change IntegrableOn (glLogDoobDensity θ t x.val) (strictChamber n) at hi
  rw [← ofReal_integral_eq_lintegral_ofReal hi, integral_glLogDoobDensity_eq_one θ x.val ht x.property,
    ENNReal.ofReal_one]
  filter_upwards [ae_restrict_mem (measurableSet_strictChamber n)] with y hy using
    (glLogDoobDensity_pos θ x.val y ht x.property hy).le

/-- The logarithmic corner density on its interlacing fibre. -/
def glLogLinkCore {n : ℕ} (x : Fin (n + 1) → ℝ) (y : Fin n → ℝ) : ℝ :=
  n.factorial * Real.exp (∑ i, y i) * glLogVandermonde y / glLogVandermonde x

private theorem integrableOn_glLogLinkCore {n : ℕ} (x : Fin (n + 1) → ℝ) :
    IntegrableOn (glLogLinkCore x) (fibre x) := by
  apply ContinuousOn.integrableOn_compact isCompact_Icc
  exact (((continuous_const.mul (Real.continuous_exp.comp (continuous_finsetSum _
    (fun i _ => continuous_apply i)))).mul continuous_glLogVandermonde).div_const _).continuousOn

private theorem integral_exp_power_Icc {a b : ℝ} (hab : a ≤ b) (j : ℕ) :
    (∫ u in Icc a b, Real.exp u * Real.exp u ^ j) =
      (Real.exp b ^ (j + 1) - Real.exp a ^ (j + 1)) / (j + 1 : ℕ) := by
  simp_rw [← pow_succ']
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  simp_rw [← Real.exp_nat_mul]
  have hj : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hd (u : ℝ) : HasDerivAt (fun v => Real.exp (((j + 1 : ℕ) : ℝ) * v) / (j + 1 : ℕ))
      (Real.exp (((j + 1 : ℕ) : ℝ) * u)) u := by
    have h := (((hasDerivAt_id u).const_mul ((j + 1 : ℕ) : ℝ)).exp.div_const ((j + 1 : ℕ) : ℝ))
    simpa only [id_eq, mul_one, mul_comm (Real.exp _), mul_div_cancel_left₀ _ hj] using h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)]
  · ring
  · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _

private theorem integral_glLogLinkCore {n : ℕ} (x : Fin (n + 1) → ℝ) (hx : StrictMono x) :
    (∫ y in fibre x, glLogLinkCore x y) = 1 := by
  have hdet (y : Fin n → ℝ) : Real.exp (∑ i, y i) * glLogVandermonde y =
      (Matrix.of (fun i j : Fin n => Real.exp (y i) * Real.exp (y i) ^ j.val)).det := by
    rw [Real.exp_sum]
    exact (Matrix.det_mul_column (fun i => Real.exp (y i))
      (Matrix.vandermonde (fun i => Real.exp (y i)))).symm
  have hmain : (∫ y in fibre x, Real.exp (∑ i, y i) * glLogVandermonde y) =
      glLogVandermonde x / (n.factorial : ℝ) := by
    simp only [hdet]
    unfold fibre
    rw [← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
    rw [integral_det_rows_pi (fun i : Fin n => volume.restrict (Icc (lower x i) (upper x i)))
      (fun _ (j : Fin n) u => Real.exp u * Real.exp u ^ j.val)]
    · simp_rw [integral_exp_power_Icc (lower_le_upper hx.monotone _)]
      have he : (Matrix.of (fun i j : Fin n =>
          (Real.exp (upper x i) ^ (j.val + 1) - Real.exp (lower x i) ^ (j.val + 1)) /
            (j.val + 1 : ℕ))) = integratedPowers (fun i => Real.exp (x i)) := by
        ext i j
        simp [integratedPowers, lower, upper]
      rw [he]
      exact det_integratedPowers (fun i => Real.exp (x i))
    · intro i j
      exact ((Real.continuous_exp.mul (Real.continuous_exp.pow j.val)).continuousOn.integrableOn_compact
        isCompact_Icc)
  simp only [glLogLinkCore, mul_assoc, integral_div, integral_const_mul, hmain]
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp [(glLogVandermonde_pos hx).ne']

/-- The interlacing density (26) in logarithmic coordinates, including the
Jacobian for the smaller row. -/
def glLogLinkDensity (n : ℕ) (x : StrictY (n + 1)) (y : StrictY n) : ℝ≥0∞ :=
  (fibre x.val).indicator (fun y => ENNReal.ofReal (glLogLinkCore x.val y)) y.val

private theorem measurable_glLogLinkDensity (n : ℕ) :
    Measurable (Function.uncurry (glLogLinkDensity n)) := by
  have hx (i : Fin (n + 1)) : Measurable (fun p : StrictY (n + 1) × StrictY n => p.1.val i) :=
    (measurable_pi_apply i).comp (measurable_subtype_coe.comp measurable_fst)
  have hy (i : Fin n) : Measurable (fun p : StrictY (n + 1) × StrictY n => p.2.val i) :=
    (measurable_pi_apply i).comp (measurable_subtype_coe.comp measurable_snd)
  have hset : MeasurableSet {p : StrictY (n + 1) × StrictY n | p.2.val ∈ fibre p.1.val} := by
    have heq : {p : StrictY (n + 1) × StrictY n | p.2.val ∈ fibre p.1.val} =
        ⋂ i : Fin n, {p | p.1.val i.castSucc ≤ p.2.val i} ∩
          {p | p.2.val i ≤ p.1.val i.succ} := by
      ext p
      simp [mem_fibre_iff, unequalInterlaces, lower, upper]
    rw [heq]
    exact MeasurableSet.iInter fun i =>
      (measurableSet_le (hx _) (hy _)).inter (measurableSet_le (hy _) (hx _))
  change Measurable (fun p : StrictY (n + 1) × StrictY n =>
    {p : StrictY (n + 1) × StrictY n | p.2.val ∈ fibre p.1.val}.indicator
      (fun p => ENNReal.ofReal (glLogLinkCore p.1.val p.2.val)) p)
  apply Measurable.indicator _ hset
  unfold glLogLinkCore
  exact (((measurable_const.mul ((Finset.measurable_sum _ (fun i _ => hy i)).exp)).mul
    (continuous_glLogVandermonde.measurable.comp (measurable_subtype_coe.comp measurable_snd))).div
    (continuous_glLogVandermonde.measurable.comp (measurable_subtype_coe.comp measurable_fst))).ennreal_ofReal

/-- The probability kernel on strict logarithmic corners. -/
def glLogLink (n : ℕ) : Kernel (StrictY (n + 1)) (StrictY n) :=
  densityKernel (chamberVolume n) (glLogLinkDensity n)

/-- Density of the actual logarithmic link against chamber volume. -/
theorem glLogLink_apply (n : ℕ) (x : StrictY (n + 1)) :
    glLogLink n x = (chamberVolume n).withDensity (glLogLinkDensity n x) :=
  densityKernel_apply _ (measurable_glLogLinkDensity n) x

instance glLogLink_isMarkov (n : ℕ) : IsMarkovKernel (glLogLink n) := by
  constructor
  intro x
  constructor
  rw [glLogLink, densityKernel_apply_set _ (measurable_glLogLinkDensity n), Measure.restrict_univ]
  unfold glLogLinkDensity
  rw [glLIntegral_chamber_indicator (fibre x.val) (measurableSet_fibre x.val)
    (fun y hy => monotone_of_mem_fibre x.property.monotone hy) (integrableOn_glLogLinkCore x.val),
    integral_glLogLinkCore x.val x.property, ENNReal.ofReal_one]
  intro y hy
  exact div_nonneg (mul_nonneg (by positivity)
    (glLogVandermonde_nonneg (monotone_of_mem_fibre x.property.monotone hy)))
    (glLogVandermonde_pos x.property).le

theorem glLogDoobDensity_eq (θ : ℝ) {n : ℕ} (t : ℝ≥0) (x y : Fin n → ℝ) :
    glLogDoobDensity θ t x y =
      Real.exp (-glVandermondeRate θ n * t) * determinantKernel (glLogGaussian θ n t) x y *
        glLogVandermonde y / glLogVandermonde x := by
  unfold glLogDoobDensity glLogDoobNumerator glLogGaussian
  rw [mul_inv, ← Real.exp_neg, neg_mul]
  simp only [div_eq_mul_inv]
  ring

private theorem glLogGaussian_det_nonneg (θ : ℝ) {n : ℕ} (t : ℝ≥0) (x y : Fin n → ℝ)
    (hx : Monotone x) (hy : Monotone y) :
    0 ≤ determinantKernel (glLogGaussian θ n t) x y :=
  gaussian_determinant_nonneg (fun i => x i + glLogDrift θ n * t) y t
    (fun _ _ hij => add_le_add_left (hx hij) _) hy

private theorem lower_glLog_convolution (θ : ℝ) {n : ℕ} (t : ℝ≥0)
    (x : StrictY (n + 1)) (z : StrictY n) :
    (∫⁻ y : StrictY n, glLogLinkDensity n x y *
      ENNReal.ofReal (glLogDoobDensity θ t y.val z.val) ∂chamberVolume n) =
    ENNReal.ofReal (n.factorial * glLogVandermonde z.val / glLogVandermonde x.val *
      Real.exp (-glVandermondeRate θ n * t)) *
      ENNReal.ofReal (∫ y : Fin n → ℝ in fibre x.val,
        Real.exp (∑ i, y i) * determinantKernel (glLogGaussian θ n t) y z.val) := by
  let C := n.factorial * glLogVandermonde z.val / glLogVandermonde x.val *
    Real.exp (-glVandermondeRate θ n * t)
  have hC : 0 ≤ C := by
    have hx := glLogVandermonde_pos x.property
    have hz := glLogVandermonde_pos z.property
    unfold C
    positivity
  let f (y : Fin n → ℝ) := Real.exp (∑ i, y i) * determinantKernel (glLogGaussian θ n t) y z.val
  have hpoint (y : StrictY n) : glLogLinkDensity n x y *
      ENNReal.ofReal (glLogDoobDensity θ t y.val z.val) =
      ENNReal.ofReal C * (fibre x.val).indicator (fun y => ENNReal.ofReal (f y)) y.val := by
    by_cases hy : y.val ∈ fibre x.val
    · simp only [glLogLinkDensity, Set.indicator_of_mem hy]
      rw [← ENNReal.ofReal_mul, ← ENNReal.ofReal_mul hC, glLogDoobDensity_eq]
      · congr 1
        unfold glLogLinkCore C f
        field_simp [(glLogVandermonde_pos y.property).ne']
      · unfold glLogLinkCore
        have hx := glLogVandermonde_pos x.property
        have hy' := glLogVandermonde_pos y.property
        positivity
    · simp [glLogLinkDensity, hy]
  simp_rw [hpoint]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    glLIntegral_chamber_indicator (fibre x.val) (measurableSet_fibre x.val)
      (fun y hy => monotone_of_mem_fibre x.property.monotone hy)]
  · apply ContinuousOn.integrableOn_compact isCompact_Icc
    exact ((Real.continuous_exp.comp (continuous_finsetSum _ (fun i _ => continuous_apply i))).mul
      ((continuous_glLogGaussian_det θ n t).comp (continuous_id.prodMk continuous_const))).continuousOn
  · intro y hy
    exact mul_nonneg (Real.exp_nonneg _)
      (glLogGaussian_det_nonneg θ t y z.val
        (monotone_of_mem_fibre x.property.monotone hy) z.property.monotone)

private theorem upper_glLog_convolution (θ : ℝ) {n : ℕ} (t : ℝ≥0)
    (x : StrictY (n + 1)) (z : StrictY n) :
    (∫⁻ y : StrictY (n + 1), ENNReal.ofReal (glLogDoobDensity θ t x.val y.val) *
      glLogLinkDensity n y z ∂chamberVolume (n + 1)) =
    ENNReal.ofReal (n.factorial * glLogVandermonde z.val / glLogVandermonde x.val *
      Real.exp (-glVandermondeRate θ (n + 1) * t + ∑ j, z.val j)) *
      ENNReal.ofReal (∫ y : Fin (n + 1) → ℝ in inverseFibre z.val,
        determinantKernel (glLogGaussian θ (n + 1) t) x.val y) := by
  let C := n.factorial * glLogVandermonde z.val / glLogVandermonde x.val *
    Real.exp (-glVandermondeRate θ (n + 1) * t + ∑ j, z.val j)
  have hC : 0 ≤ C := by
    have hx := glLogVandermonde_pos x.property
    have hz := glLogVandermonde_pos z.property
    unfold C
    positivity
  let f (y : Fin (n + 1) → ℝ) := determinantKernel (glLogGaussian θ (n + 1) t) x.val y
  have hpoint (y : StrictY (n + 1)) :
      ENNReal.ofReal (glLogDoobDensity θ t x.val y.val) * glLogLinkDensity n y z =
      ENNReal.ofReal C * (inverseFibre z.val).indicator (fun y => ENNReal.ofReal (f y)) y.val := by
    have heq : z.val ∈ fibre y.val ↔ y.val ∈ inverseFibre z.val := mem_fibre_iff
    by_cases hz : z.val ∈ fibre y.val
    · simp only [glLogLinkDensity, Set.indicator_of_mem hz, Set.indicator_of_mem (heq.mp hz)]
      rw [← ENNReal.ofReal_mul, ← ENNReal.ofReal_mul hC, glLogDoobDensity_eq]
      · congr 1
        unfold glLogLinkCore C f
        rw [Real.exp_add]
        field_simp [(glLogVandermonde_pos y.property).ne']
      · rw [glLogDoobDensity_eq]
        have hx := glLogVandermonde_pos x.property
        have hy := glLogVandermonde_pos y.property
        have hd := glLogGaussian_det_nonneg θ t x.val y.val x.property.monotone y.property.monotone
        positivity
    · simp [glLogLinkDensity, hz, mt heq.mpr hz]
  have hmon (y : Fin (n + 1) → ℝ) (hy : y ∈ inverseFibre z.val) : Monotone y :=
    Fin.monotone_iff_le_succ.mpr (fun i => (hy i).1.trans (hy i).2)
  simp_rw [hpoint]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    glLIntegral_chamber_indicator (inverseFibre z.val) (measurableSet_inverseFibre z.val) hmon]
  · exact integrableOn_gaussian_inverseFibre (fun i => x.val i + glLogDrift θ (n + 1) * t) z.val t
  · intro y hy
    exact glLogGaussian_det_nonneg θ t x.val y x.property.monotone (hmon y hy)

/-- Proposition 2.3 for the analytic kernels (25) and (26) on strictly
ordered positive rows, represented in log coordinates. -/
theorem glLogKernel_intertwining (θ : ℝ) (n : ℕ) (t : ℝ≥0) :
    glLogLink n ∘ₖ glLogDoobKernel θ (n + 1) t =
      glLogDoobKernel θ n t ∘ₖ glLogLink n := by
  by_cases ht : t = 0
  · simp [glLogDoobKernel, ht]
  simp only [glLogDoobKernel, ite_eq_right ht, glLogLink]
  rw [densityKernel_comp (chamberVolume (n + 1)) (chamberVolume n)
    (measurable_glLogDoobDensity_strict θ (n + 1) t) (measurable_glLogLinkDensity n),
    densityKernel_comp (chamberVolume n) (chamberVolume n)
      (measurable_glLogLinkDensity n) (measurable_glLogDoobDensity_strict θ n t)]
  congr 1
  funext x z
  rw [upper_glLog_convolution, lower_glLog_convolution]
  have hC : 0 ≤ (n.factorial * glLogVandermonde z.val / glLogVandermonde x.val : ℝ) :=
    div_nonneg (mul_nonneg (by positivity) (glLogVandermonde_pos z.property).le)
      (glLogVandermonde_pos x.property).le
  rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_mul hC, mul_assoc, mul_assoc,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (Real.exp_nonneg _),
    glLogGaussian_intertwining_integrals θ ht x.val z.val x.property z.property]

/-- The probability kernels given by (25) form a semigroup on the strict
log chamber. The proof uses actual ordered determinant convolution. -/
theorem glLogDoobKernel_comp (θ : ℝ) (n : ℕ) (s t : ℝ≥0) :
    glLogDoobKernel θ n t ∘ₖ glLogDoobKernel θ n s = glLogDoobKernel θ n (s + t) := by
  by_cases hs : s = 0
  · subst s
    simp [glLogDoobKernel]
  by_cases ht : t = 0
  · subst t
    simp [glLogDoobKernel]
  have hst : s + t ≠ 0 := by positivity
  simp only [glLogDoobKernel, ite_eq_right hs, ite_eq_right ht, ite_eq_right hst]
  rw [densityKernel_comp (chamberVolume n) (chamberVolume n)
    (measurable_glLogDoobDensity_strict θ n s) (measurable_glLogDoobDensity_strict θ n t)]
  congr 1
  funext x z
  let C := Real.exp (-glVandermondeRate θ n * ((s + t : ℝ≥0) : ℝ)) *
    glLogVandermonde z.val / glLogVandermonde x.val
  let f (y : Fin n → ℝ) := determinantKernel (glLogGaussian θ n s) x.val y *
    determinantKernel (glLogGaussian θ n t) y z.val
  have hE : Real.exp (-glVandermondeRate θ n * ((s + t : ℝ≥0) : ℝ)) =
      Real.exp (-glVandermondeRate θ n * (s : ℝ)) *
        Real.exp (-glVandermondeRate θ n * (t : ℝ)) := by
    rw [← Real.exp_add, NNReal.coe_add]
    congr 1
    ring
  have hpoint (y : StrictY n) : ENNReal.ofReal (glLogDoobDensity θ s x.val y.val) *
      ENNReal.ofReal (glLogDoobDensity θ t y.val z.val) = ENNReal.ofReal (C * f y.val) := by
    rw [← ENNReal.ofReal_mul (glLogDoobDensity_pos θ x.val y.val hs x.property y.property).le,
      glLogDoobDensity_eq, glLogDoobDensity_eq]
    congr 1
    unfold C f
    rw [hE]
    field_simp [(glLogVandermonde_pos y.property).ne']
  simp_rw [hpoint]
  rw [lintegral_chamberVolume n (fun y => ENNReal.ofReal (C * f y))]
  have hi : IntegrableOn f (strictChamber n) :=
    integrableOn_glLogGaussian_det_comp θ x.val z.val hs ht
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul C), integral_const_mul,
    show (∫ y in strictChamber n, f y) = determinantKernel (glLogGaussian θ n (s + t)) x.val z.val
      from integral_glLogGaussian_det_comp θ x.val z.val hs ht, glLogDoobDensity_eq]
  · congr 1
    unfold C
    ring
  · filter_upwards [ae_restrict_mem (measurableSet_strictChamber n)] with y hy
    have hC : 0 ≤ C := div_nonneg (mul_nonneg (Real.exp_nonneg _)
      (glLogVandermonde_pos z.property).le) (glLogVandermonde_pos x.property).le
    exact mul_nonneg hC (mul_nonneg
      (glLogGaussian_det_nonneg θ s x.val y x.property.monotone hy.monotone)
      (glLogGaussian_det_nonneg θ t y z.val hy.monotone z.property.monotone))

/-- The determinant density in log coordinates is the physical lognormal
density times the final exponentiation Jacobian. -/
theorem glLogDoobDensity_eq_lognormal (θ : ℝ) (n : ℕ) (t : ℝ≥0) (x y : Fin n → ℝ) :
    glLogDoobDensity θ t x y =
      Real.exp (-glVandermondeRate θ n * t) *
        determinantKernel (glLognormalDensity θ n t) (fun i => Real.exp (x i))
          (fun i => Real.exp (y i)) * glLogVandermonde y / glLogVandermonde x *
            Real.exp (∑ j, y j) := by
  rw [glLogDoobDensity_eq]
  have he : determinantKernel (glLogGaussian θ n t) x y =
      (∏ j, Real.exp (y j)) *
        determinantKernel (glLognormalDensity θ n t) (fun i => Real.exp (x i))
          (fun i => Real.exp (y i)) := by
    unfold determinantKernel
    simp only [glLogGaussian, ← glLognormalDensity_exp]
    exact Matrix.det_mul_row (fun j => Real.exp (y j)) _
  rw [he, Real.exp_sum]
  ring

end GLNSpde
