import GLNSpde.Entire.PositiveGLLogDerivative
import GLNSpde.Finite.GLFiniteLogarithmicCoefficients
import Mathlib.Analysis.Calculus.SmoothSeries

/-! The bilinear logarithmic bracket of Proposition 2.19, including
coincident nonreal arguments. The canonical product gives a summable
series of particle brackets which can be differentiated in both variables. -/

noncomputable section
open Filter Set
open scoped NNReal Topology

namespace GLNSpde
open Draft

/-- A single Brownian coefficient after division by the entire function
and before spectral differentiation. -/
def glLogNormalizedParticle (x : ℝ) (z : ℂ) : ℂ :=
  -z * (x : ℂ) / (1 - z * (x : ℂ))

private theorem hasDerivAt_glLogNormalizedParticle (x : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    HasDerivAt (glLogNormalizedParticle x) (glLogParticleNoise x z) z := by
  have hn := (hasDerivAt_id z).neg.mul_const (x : ℂ)
  have hd := ((hasDerivAt_id z).mul_const (x : ℂ)).const_sub (1 : ℂ)
  convert hn.fun_div hd (one_sub_mul_ofReal_ne_zero x hz) using 1
  · rfl
  · simp only [glLogParticleNoise, Pi.neg_apply, id_eq, one_mul]
    field_simp [one_sub_mul_ofReal_ne_zero x hz]
    ring

private theorem norm_inv_one_sub_mul_ofReal_le (x : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    ‖(1 - z * (x : ℂ))⁻¹‖ ≤ ‖z‖ / |z.im| := by
  let q : ℂ := 1 - z * (x : ℂ)
  have him : (q * star z).im = -z.im := by
    dsimp [q]
    simp [Complex.mul_im, Complex.mul_re]
    ring
  have h : |z.im| ≤ ‖q‖ * ‖z‖ := calc
    |z.im| = |(q * star z).im| := by rw [him, abs_neg]
    _ ≤ ‖q * star z‖ := Complex.abs_im_le_norm _
    _ = ‖q‖ * ‖z‖ := by rw [norm_mul, norm_star]
  have hq : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr (one_sub_mul_ofReal_ne_zero x hz)
  change ‖q⁻¹‖ ≤ _
  rw [norm_inv, le_div_iff₀ (abs_pos.mpr hz)]
  calc
    ‖q‖⁻¹ * |z.im| ≤ ‖q‖⁻¹ * (‖q‖ * ‖z‖) :=
      mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (norm_nonneg _))
    _ = ‖z‖ := by rw [← mul_assoc, inv_mul_cancel₀ hq, one_mul]

private theorem norm_glLogNormalizedParticle (x : ℝ) (hx : 0 ≤ x) (z : ℂ) :
    ‖glLogNormalizedParticle x z‖ = ‖z‖ * x * ‖(1 - z * (x : ℂ))⁻¹‖ := by
  rw [glLogNormalizedParticle, div_eq_mul_inv, norm_mul, norm_mul, norm_neg,
    Complex.norm_real, Real.norm_of_nonneg hx]

private theorem norm_glLogParticleNoise (x : ℝ) (hx : 0 ≤ x) (z : ℂ) :
    ‖glLogParticleNoise x z‖ = x * ‖(1 - z * (x : ℂ))⁻¹‖ ^ 2 := by
  rw [glLogParticleNoise, norm_div, norm_neg, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hx, div_eq_mul_inv, ← inv_pow, ← norm_inv]

/-- The logarithmic Brownian coefficient is bounded over the entire
real particle axis, for each fixed nonreal spectral argument. -/
theorem exists_glLogParticleNoise_bound (z : ℂ) (hz : z.im ≠ 0) :
    ∃ C : ℝ≥0, ∀ a : ℝ, ‖glLogParticleNoise a z‖ ≤ C := by
  let C : ℝ := (1 / |z.im|) * (‖z‖ / |z.im|)
  refine ⟨⟨C, by dsimp [C]; positivity⟩, fun a => ?_⟩
  let q : ℂ := 1 - z * (a : ℂ)
  have hq : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr (one_sub_mul_ofReal_ne_zero a hz)
  have hi : |a| * |z.im| ≤ ‖q‖ := by
    have h := Complex.abs_im_le_norm q
    simpa [q, Complex.mul_im, abs_mul, mul_comm] using h
  have habs : 0 < |z.im| := abs_pos.mpr hz
  have hfirst : |a| * ‖q⁻¹‖ ≤ 1 / |z.im| := by
    apply (le_div_iff₀ habs).mpr
    calc
      _ = ‖q⁻¹‖ * (|a| * |z.im|) := by ring
      _ ≤ ‖q⁻¹‖ * ‖q‖ := mul_le_mul_of_nonneg_left hi (norm_nonneg _)
      _ = 1 := by rw [norm_inv, inv_mul_cancel₀ hq]
  have hnorm : ‖glLogParticleNoise a z‖ = (|a| * ‖q⁻¹‖) * ‖q⁻¹‖ := by
    change ‖-(a : ℂ) / q ^ 2‖ = _
    rw [norm_div, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      div_eq_mul_inv, ← inv_pow, ← norm_inv]
    ring
  rw [hnorm]
  exact mul_le_mul hfirst (norm_inv_one_sub_mul_ofReal_le a hz) (norm_nonneg _)
    (div_nonneg zero_le_one habs.le)

/-- Both amplitudes are locally dominated by a common constant times the
particle coordinate throughout a nonreal spectral ball. -/
private theorem exists_ball_glLogParticle_bounds (z : ℂ) (hz : z.im ≠ 0) :
    ∃ r > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ u ∈ Metric.ball z r,
      u.im ≠ 0 ∧ ∀ x : ℝ, 0 ≤ x →
        ‖glLogNormalizedParticle x u‖ ≤ C * x ∧ ‖glLogParticleNoise x u‖ ≤ C * x := by
  let A := ‖z‖ + 1
  let b := |z.im| / 2
  let B := A / b
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hb : 0 < b := half_pos (abs_pos.mpr hz)
  have hB : 0 ≤ B := div_nonneg hA hb.le
  have hN : {u : ℂ | ‖u‖ < A} ∈ 𝓝 z :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (show ‖z‖ < A from lt_add_one _)
  have hI : {u : ℂ | b < |u.im|} ∈ 𝓝 z :=
    (isOpen_lt continuous_const (continuous_abs.comp Complex.continuous_im)).mem_nhds
      (show b < |z.im| from half_lt_self (abs_pos.mpr hz))
  rcases Metric.mem_nhds_iff.mp (inter_mem hN hI) with ⟨r, hr, hu⟩
  refine ⟨r, hr, A * B + B ^ 2, add_nonneg (mul_nonneg hA hB) (sq_nonneg _), ?_⟩
  intro u hm
  have hu₁ : ‖u‖ < A := (hu hm).1
  have hu₂ : b < |u.im| := (hu hm).2
  have hu₀ : u.im ≠ 0 := abs_pos.mp (hb.trans hu₂)
  refine ⟨hu₀, fun x hx => ?_⟩
  have hden : ‖(1 - u * (x : ℂ))⁻¹‖ ≤ B :=
    (norm_inv_one_sub_mul_ofReal_le x hu₀).trans
      (div_le_div₀ hA hu₁.le hb hu₂.le)
  constructor
  · rw [norm_glLogNormalizedParticle x hx]
    calc
      _ ≤ A * x * B :=
        mul_le_mul (mul_le_mul_of_nonneg_right hu₁.le hx) hden (norm_nonneg _) (mul_nonneg hA hx)
      _ = A * B * x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) hx
  · rw [norm_glLogParticleNoise x hx]
    calc
      _ ≤ x * B ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hden 2) hx
      _ = B ^ 2 * x := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (mul_nonneg hA hB)) hx

private theorem exists_glLogParticle_bounds (z : ℂ) (hz : z.im ≠ 0) :
    ∃ C ≥ (0 : ℝ), ∀ x : ℝ, 0 ≤ x →
      ‖glLogNormalizedParticle x z‖ ≤ C * x ∧ ‖glLogParticleNoise x z‖ ≤ C * x := by
  obtain ⟨r, hr, C, hC, h⟩ := exists_ball_glLogParticle_bounds z hz
  exact ⟨C, hC, (h z (Metric.mem_ball_self hr)).2⟩

private theorem summable_glLogParticleProducts (v : UpsilonPlus) (c d : ℕ → ℂ)
    {B C : ℝ} (hB : 0 ≤ B)
    (hc : ∀ i, ‖c i‖ ≤ B * v.val.1 i) (hd : ∀ i, ‖d i‖ ≤ C * v.val.1 i) :
    Summable (fun i => c i * d i) := by
  apply ((positiveState_square_summable v).mul_left (B * C)).of_norm_bounded
  intro i
  rw [norm_mul]
  exact (mul_le_mul (hc i) (hd i) (norm_nonneg _) (mul_nonneg hB (v.property.1.2 i))).trans_eq
    (by ring)

private theorem hasDerivAt_glLogNormalizedParticle_tsum (v : UpsilonPlus) (c : ℕ → ℂ)
    {B : ℝ} (hB : 0 ≤ B) (hc : ∀ i, ‖c i‖ ≤ B * v.val.1 i)
    {z : ℂ} (hz : z.im ≠ 0) :
    HasDerivAt (fun u => ∑' i, c i * glLogNormalizedParticle (v.val.1 i) u)
      (∑' i, c i * glLogParticleNoise (v.val.1 i) z) z := by
  obtain ⟨r, hr, C, _, hBall⟩ := exists_ball_glLogParticle_bounds z hz
  have hzB : z ∈ Metric.ball z r := Metric.mem_ball_self hr
  have hS := (positiveState_square_summable v).mul_left (B * C)
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun i u => c i * glLogNormalizedParticle (v.val.1 i) u)
    (g' := fun i u => c i * glLogParticleNoise (v.val.1 i) u)
    hS Metric.isOpen_ball
    (convex_ball z r).isPreconnected
    (fun i u hu => (hasDerivAt_glLogNormalizedParticle _ (hBall u hu).1).const_mul (c i))
    ?_ hzB (summable_glLogParticleProducts v c _ hB hc
      (fun i => ((hBall z hzB).2 _ (v.property.1.2 i)).1)) hzB
  intro i u hu
  rw [norm_mul]
  exact (mul_le_mul (hc i) (((hBall u hu).2 _ (v.property.1.2 i)).2)
    (norm_nonneg _) (mul_nonneg hB (v.property.1.2 i))).trans_eq (by ring)

private def glLogParticleFraction (x : ℝ) (z : ℂ) : ℂ := -(x : ℂ) / (1 - z * (x : ℂ))

private theorem summable_glLogParticleFraction (v : UpsilonPlus) {z : ℂ} (hz : z.im ≠ 0) :
    Summable (fun i => glLogParticleFraction (v.val.1 i) z) := by
  apply (v.property.2.1.mul_right (‖z‖ / |z.im|)).of_norm_bounded
  intro i
  rw [glLogParticleFraction, div_eq_mul_inv, norm_mul, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (v.property.1.2 i)]
  exact mul_le_mul_of_nonneg_left (norm_inv_one_sub_mul_ofReal_le _ hz) (v.property.1.2 i)

private theorem logarithmicCovariationKernel_positive_offDiagonal (v : UpsilonPlus)
    {z w : ℂ} (hz : z.im ≠ 0) (hw : w.im ≠ 0) (hzw : z ≠ w) :
    logarithmicCovariationKernel (positiveCanonicalHomeomorph v).val z w =
      ∑' i, glLogNormalizedParticle (v.val.1 i) z * glLogNormalizedParticle (v.val.1 i) w := by
  let f := positiveCanonicalHomeomorph v
  have hf : (f.val.val : ℂ → ℂ) = positiveProduct v := funext (positiveCanonicalHomeomorph_apply v)
  let b : ℂ := ((∑' i, v.val.1 i : ℝ) - v.val.2 : ℝ)
  have hψ (a : ℂ) (ha : a.im ≠ 0) : entireLogDerivative f.val a =
      (∑' i, glLogParticleFraction (v.val.1 i) a) + b := by
    unfold entireLogDerivative
    rw [hf]
    exact positiveProduct_logDerivative v a (positiveProduct_ne_zero_of_im_ne_zero v a ha)
  change logarithmicCovariationKernel f.val z w = _
  rw [logarithmicCovariationKernel_offDiagonal f.val
    (positiveLogDerivative_ne_pole f z hz) (positiveLogDerivative_ne_pole f w hw) hzw,
    hψ z hz, hψ w hw]
  rw [add_sub_add_right_eq_sub, ← (summable_glLogParticleFraction v hz).tsum_sub
    (summable_glLogParticleFraction v hw), ← tsum_mul_left, ← tsum_div_const]
  apply tsum_congr
  intro i
  unfold glLogParticleFraction glLogNormalizedParticle
  field_simp [one_sub_mul_ofReal_ne_zero (v.val.1 i) hz,
    one_sub_mul_ofReal_ne_zero (v.val.1 i) hw, sub_ne_zero.mpr hzw]
  ring

private theorem eventually_nonreal (z : ℂ) (hz : z.im ≠ 0) :
    ∀ᶠ u in 𝓝 z, u.im ≠ 0 :=
  (isOpen_ne_fun Complex.continuous_im continuous_const).mem_nhds hz

/-- The normalized kernel has the positive particle series at every pair
of nonreal points. The diagonal is its continuous extension. -/
theorem logarithmicCovariationKernel_positive (v : UpsilonPlus)
    {z w : ℂ} (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    logarithmicCovariationKernel (positiveCanonicalHomeomorph v).val z w =
      ∑' i, glLogNormalizedParticle (v.val.1 i) z * glLogNormalizedParticle (v.val.1 i) w := by
  by_cases hzw : z = w
  · subst w
    let f := positiveCanonicalHomeomorph v
    let x (i : ℕ) := v.val.1 i
    let K (u : ℂ) := logarithmicCovariationKernel f.val z u
    let S (u : ℂ) := ∑' i, glLogNormalizedParticle (x i) z * glLogNormalizedParticle (x i) u
    have hK : ContinuousAt K z := by
      have hOp : IsOpen {q : ℂ × ℂ | f.val.val q.1 ≠ 0 ∧ f.val.val q.2 ≠ 0} :=
        (isOpen_ne_fun (f.val.val.continuous.comp continuous_fst) continuous_const).inter
          (isOpen_ne_fun (f.val.val.continuous.comp continuous_snd) continuous_const)
      have hz₀ : f.val.val z ≠ 0 := positiveLogDerivative_ne_pole f z hz
      have h := (continuousOn_logarithmicCovariationKernel f.val).continuousAt
        (hOp.mem_nhds (show (z, z) ∈ {q : ℂ × ℂ | f.val.val q.1 ≠ 0 ∧ f.val.val q.2 ≠ 0}
          from ⟨hz₀, hz₀⟩))
      exact h.comp (continuous_const.prodMk continuous_id).continuousAt
    obtain ⟨B, hB, h⟩ := exists_glLogParticle_bounds z hz
    have hS : ContinuousAt S z :=
      (hasDerivAt_glLogNormalizedParticle_tsum v (fun i => glLogNormalizedParticle (x i) z)
        hB (fun i => (h _ (v.property.1.2 i)).1) hz).continuousAt
    have hEq : K =ᶠ[𝓝[≠] z] S := by
      filter_upwards [self_mem_nhdsWithin,
        (eventually_nonreal z hz).filter_mono nhdsWithin_le_nhds] with u hne hu
      exact logarithmicCovariationKernel_positive_offDiagonal v hz hu (Ne.symm hne)
    exact tendsto_nhds_unique_of_eventuallyEq hK.continuousWithinAt hS.continuousWithinAt hEq
  · exact logarithmicCovariationKernel_positive_offDiagonal v hz hw hzw

private theorem deriv_logarithmicCovariationKernel_positive_right (v : UpsilonPlus)
    {z w : ℂ} (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    deriv (logarithmicCovariationKernel (positiveCanonicalHomeomorph v).val z) w =
      ∑' i, glLogNormalizedParticle (v.val.1 i) z * glLogParticleNoise (v.val.1 i) w := by
  obtain ⟨B, hB, hzB⟩ := exists_glLogParticle_bounds z hz
  have h := (hasDerivAt_glLogNormalizedParticle_tsum v
    (fun i => glLogNormalizedParticle (v.val.1 i) z) hB
    (fun i => (hzB _ (v.property.1.2 i)).1) hw).deriv
  have he : logarithmicCovariationKernel (positiveCanonicalHomeomorph v).val z =ᶠ[𝓝 w]
      fun b => ∑' i, glLogNormalizedParticle (v.val.1 i) z * glLogNormalizedParticle (v.val.1 i) b := by
    filter_upwards [eventually_nonreal w hw] with b hb
    exact logarithmicCovariationKernel_positive v hz hb
  exact he.deriv_eq.trans h

/-- The mixed derivative of the normalized kernel equals the sum of the
actual logarithmic particle amplitudes, with no exception on the diagonal. -/
theorem mixed_deriv_logarithmicCovariationKernel_positive (v : UpsilonPlus)
    {z w : ℂ} (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    deriv (fun a => deriv (logarithmicCovariationKernel (positiveCanonicalHomeomorph v).val a) w) z =
      ∑' i, glLogParticleNoise (v.val.1 i) z * glLogParticleNoise (v.val.1 i) w := by
  obtain ⟨B, hB, hwB⟩ := exists_glLogParticle_bounds w hw
  have he : (fun a => deriv (logarithmicCovariationKernel (positiveCanonicalHomeomorph v).val a) w)
      =ᶠ[𝓝 z] fun a => ∑' i, glLogParticleNoise (v.val.1 i) w * glLogNormalizedParticle (v.val.1 i) a := by
    filter_upwards [eventually_nonreal z hz] with a ha
    rw [deriv_logarithmicCovariationKernel_positive_right v ha hw]
    exact tsum_congr fun _ => mul_comm _ _
  rw [he.deriv_eq, (hasDerivAt_glLogNormalizedParticle_tsum v
    (fun i => glLogParticleNoise (v.val.1 i) w) hB
    (fun i => (hwB _ (v.property.1.2 i)).2) hz).deriv]
  exact tsum_congr fun _ => mul_comm _ _

private theorem summable_glLogSquareRankBound (C : ℝ) :
    Summable (fun i : ℕ => (C / ((i : ℝ) + 1)) ^ 2) := by
  have h : Summable (fun i : ℕ => (((i : ℝ) + 1) ^ 2)⁻¹) := by
    have h₀ := (Real.summable_nat_pow_inv (p := 2)).mpr (by decide)
    have h₁ := (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) 1).mpr h₀
    simpa only [Nat.cast_add, Nat.cast_one] using h₁
  simp_rw [div_pow, div_eq_mul_inv]
  exact h.mul_left _

private theorem continuousOn_glLogParticleNoise_product_tsum :
    ContinuousOn (fun q : UpsilonPlus × (ℂ × ℂ) => ∑' i,
      glLogParticleNoise (q.1.val.1 i) q.2.1 * glLogParticleNoise (q.1.val.1 i) q.2.2)
      {q | q.2.1.im ≠ 0 ∧ q.2.2.im ≠ 0} := by
  intro q hq
  obtain ⟨r, hr, B, hB, hzB⟩ := exists_ball_glLogParticle_bounds q.2.1 hq.1
  obtain ⟨s, hs, C, hC, hwC⟩ := exists_ball_glLogParticle_bounds q.2.2 hq.2
  apply ContinuousAt.continuousWithinAt
  let A := q.1.val.2 + 1
  have hZ : Continuous (fun u : UpsilonPlus × (ℂ × ℂ) => u.2.1) :=
    continuous_fst.comp continuous_snd
  have hW : Continuous (fun u : UpsilonPlus × (ℂ × ℂ) => u.2.2) :=
    continuous_snd.comp continuous_snd
  apply tendsto_tsum_of_dominated_convergence ((summable_glLogSquareRankBound A).mul_left (B * C))
  · intro i
    have hc : Continuous (fun u : UpsilonPlus × (ℂ × ℂ) => (u.1.val.1 i : ℂ)) :=
      Complex.continuous_ofReal.comp ((continuous_apply i).comp
        ((continuous_fst.comp continuous_subtype_val).comp continuous_fst))
    have hPart (g : UpsilonPlus × (ℂ × ℂ) → ℂ) (hg : Continuous g) (him : (g q).im ≠ 0) :
        ContinuousAt (fun u => glLogParticleNoise (u.1.val.1 i) (g u)) q :=
      hc.neg.continuousAt.div ((continuous_const.sub (hg.mul hc)).pow 2).continuousAt
        (pow_ne_zero 2 (one_sub_mul_ofReal_ne_zero _ him))
    exact ((hPart _ hZ hq.1).mul (hPart _ hW hq.2)).tendsto
  · have hMass : Continuous (fun u : UpsilonPlus × (ℂ × ℂ) => u.1.val.2) :=
      (continuous_snd.comp continuous_subtype_val).comp continuous_fst
    have hA : ∀ᶠ u : UpsilonPlus × (ℂ × ℂ) in 𝓝 q, u.1.val.2 < A :=
      (hMass.tendsto q).eventually (Iio_mem_nhds (show q.1.val.2 < A from lt_add_one _))
    have hZ' := (hZ.tendsto q).eventually (Metric.ball_mem_nhds q.2.1 hr)
    have hW' := (hW.tendsto q).eventually (Metric.ball_mem_nhds q.2.2 hs)
    filter_upwards [hA, hZ', hW'] with u hu huZ huW i
    have hn := u.1.property.1.2 i
    have hi : u.1.val.1 i ≤ A / ((i : ℝ) + 1) :=
      (positiveState_coordinate_le u.1 i).trans (div_le_div_of_nonneg_right hu.le (by positivity))
    rw [norm_mul]
    calc
      _ ≤ (B * u.1.val.1 i) * (C * u.1.val.1 i) :=
        mul_le_mul (((hzB u.2.1 huZ).2 _ hn).2) (((hwC u.2.2 huW).2 _ hn).2)
          (norm_nonneg _) (mul_nonneg hB hn)
      _ = (B * C) * u.1.val.1 i ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hi 2) (mul_nonneg hB hC)

/-- The exact mixed complex derivative in Proposition 2.19 varies
jointly continuously with the positive entire function and both
nonreal spectral arguments, including coincident arguments. -/
theorem continuousOn_glLogarithmicBracketDensity :
    ContinuousOn (fun q : LPPlus × (ℂ × ℂ) =>
      deriv (fun a => deriv (logarithmicCovariationKernel q.1.val a) q.2.2) q.2.1)
      {q | q.2.1.im ≠ 0 ∧ q.2.2.im ≠ 0} := by
  let p (q : LPPlus × (ℂ × ℂ)) : UpsilonPlus × (ℂ × ℂ) :=
    (positiveCanonicalHomeomorph.symm q.1, q.2)
  have hp : Continuous p :=
    (positiveCanonicalHomeomorph.symm.continuous.comp continuous_fst).prodMk continuous_snd
  have H := continuousOn_glLogParticleNoise_product_tsum.comp hp.continuousOn
    (fun q hq => hq : MapsTo p {q : LPPlus × (ℂ × ℂ) | q.2.1.im ≠ 0 ∧ q.2.2.im ≠ 0}
      {q | q.2.1.im ≠ 0 ∧ q.2.2.im ≠ 0})
  apply H.congr
  intro q hq
  simpa only [p, Function.comp_apply, Homeomorph.apply_symm_apply] using
    mixed_deriv_logarithmicCovariationKernel_positive (positiveCanonicalHomeomorph.symm q.1) hq.1 hq.2

set_option maxHeartbeats 500000 in
theorem continuous_glLogarithmicBracketDensity (z w : ℂ) (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    Continuous (fun f : LPPlus => deriv (fun a => deriv (logarithmicCovariationKernel f.val a) w) z) := by
  let F (f : LPPlus) : LPPlus × (ℂ × ℂ) := (f, z, w)
  have hF : Continuous F := (continuous_id : Continuous (id : LPPlus → LPPlus)).prodMk
    (continuous_const (y := (z, w)))
  have hMap : MapsTo F univ {q : LPPlus × (ℂ × ℂ) | q.2.1.im ≠ 0 ∧ q.2.2.im ≠ 0} :=
    fun _ _ => ⟨hz, hw⟩
  have h := continuousOn_glLogarithmicBracketDensity.comp hF.continuousOn hMap
  apply continuousOn_univ.mp
  simpa only [Function.comp_def, F] using h

end GLNSpde
