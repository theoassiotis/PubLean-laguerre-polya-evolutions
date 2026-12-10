module

public import LaguerreEvolution.Internal.GaussianFourthMoment
public import Mathlib.Probability.Process.Kolmogorov

/-! Scalar Brownian construction prerequisites.  A projective limit supplies the exact
pre-Brownian laws; fourth Gaussian moments supply the Kolmogorov estimate.
The extension and continuous-modification existence obligations remain separate. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace LaguerreGeneral.Internal.ScalarBrownianConstruction

/-- Canonical coordinate process on a Brownian Gaussian projective limit. -/
theorem isPreBrownianReal_eval {P : Measure (ℝ≥0 → ℝ)}
    (hP : IsProjectiveLimit P BrownianReal.projectiveFamily) :
    IsPreBrownianReal (fun t ω => ω t) P where
  hasLaw I := ⟨(Finset.measurable_restrict I).aemeasurable, hP I⟩

/-- Every coordinate on the canonical product space is globally measurable. -/
theorem measurable_eval (t : ℝ≥0) : Measurable (fun ω : ℝ≥0 → ℝ => ω t) :=
  measurable_pi_apply t

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The exact fourth increment moment, requiring finite-dimensional Brownian laws only. -/
theorem increment_fourth_moment (hB : IsPreBrownianReal B P) (s t : ℝ≥0) :
    (∫ ω, (B t ω - B s ω) ^ 4 ∂P) = 3 * ((t : ℝ) - s) ^ 2 :=
  brownian_increment_fourth_moment hB s t

/-- The fourth increment power is genuinely Bochner integrable. -/
theorem integrable_increment_fourth (hB : IsPreBrownianReal B P) (s t : ℝ≥0) :
    Integrable (fun ω => (B t ω - B s ω) ^ 4) P := by
  have h4 : MemLp (B t - B s) 4 P :=
    ((hB.isGaussianProcess.hasGaussianLaw_eval t).memLp (by norm_num)).sub
      ((hB.isGaussianProcess.hasGaussianLaw_eval s).memLp (by norm_num))
  exact (h4.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)).congr (by
    filter_upwards [] with ω
    simp only [Pi.sub_apply, Real.norm_eq_abs]
    exact (show Even 4 from ⟨2, rfl⟩).pow_abs (B t ω - B s ω))

/-- The fourth increment moment in the extended nonnegative form used by Kolmogorov. -/
theorem lintegral_edist_fourth (hB : IsPreBrownianReal B P) (s t : ℝ≥0) :
    (∫⁻ ω, edist (B s ω) (B t ω) ^ (4 : ℝ) ∂P) =
      3 * edist s t ^ (2 : ℝ) := by
  have hi := integrable_increment_fourth hB t s
  have heq := ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall (fun ω => by positivity))
  simp only [increment_fourth_moment hB t s] at heq
  have hpoint (ω : Ω) : edist (B s ω) (B t ω) ^ (4 : ℝ) =
      ENNReal.ofReal ((B s ω - B t ω) ^ 4) := by
    rw [edist_dist, Real.dist_eq, show (4 : ℝ) = (4 : ℕ) by norm_num,
      ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (abs_nonneg _) 4,
      (show Even 4 from ⟨2, rfl⟩).pow_abs]
  simp_rw [hpoint]
  rw [← heq, edist_dist, NNReal.dist_eq,
    show (2 : ℝ) = (2 : ℕ) by norm_num, ENNReal.rpow_natCast,
    ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_ofNat]

/-- Globally measurable pre-Brownian coordinates satisfy the exact fourth-moment
Kolmogorov estimate, with time exponent two and constant three. -/
theorem isKolmogorovProcess (hB : IsPreBrownianReal B P)
    (hm : ∀ t, Measurable (B t)) : IsKolmogorovProcess B P 4 2 3 := by
  refine IsKolmogorovProcess.mk_of_secondCountableTopology hm ?_ (by norm_num) (by norm_num)
  intro s t
  exact (lintegral_edist_fourth hB s t).le

/-- Choose measurable versions one coordinate at a time.  This construction makes
no continuity assertion. -/
noncomputable def measurableVersion (hB : IsPreBrownianReal B P) : ℝ≥0 → Ω → ℝ :=
  fun t => (hB.aemeasurable t).mk (B t)

theorem measurable_measurableVersion (hB : IsPreBrownianReal B P) (t : ℝ≥0) :
    Measurable (measurableVersion hB t) := (hB.aemeasurable t).measurable_mk

theorem ae_eq_measurableVersion (hB : IsPreBrownianReal B P) (t : ℝ≥0) :
    B t =ᵐ[P] measurableVersion hB t := (hB.aemeasurable t).ae_eq_mk

theorem isPreBrownianReal_measurableVersion (hB : IsPreBrownianReal B P) :
    IsPreBrownianReal (measurableVersion hB) P :=
  hB.congr (ae_eq_measurableVersion hB)

/-- The moment bound is available even before globally measurable coordinates are chosen. -/
theorem isAEKolmogorovProcess (hB : IsPreBrownianReal B P) :
    IsAEKolmogorovProcess B P 4 2 3 :=
  ⟨measurableVersion hB,
    isKolmogorovProcess (isPreBrownianReal_measurableVersion hB)
      (measurable_measurableVersion hB), ae_eq_measurableVersion hB⟩

end LaguerreGeneral.Internal.ScalarBrownianConstruction
