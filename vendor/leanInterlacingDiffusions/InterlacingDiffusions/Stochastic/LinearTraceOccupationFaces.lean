module

public import InterlacingDiffusions.Stochastic.LinearTraceOccupationFubini
public import InterlacingDiffusions.Analysis.DiffusionNoise
import Mathlib.Tactic

/-! Actual affine coefficients for reflection-contact and physical-endpoint
faces. Their quadratic density is computed, including sqrt(2a) normalization. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal BigOperators Topology
namespace InterlacingDiffusions.Stochastic
namespace LinearTraceOccupation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def coordinateCoefficients (i : ι) : ι → ℝ := Pi.single i 1

def differenceCoefficients (i j : ι) : ι → ℝ := Pi.single i 1 - Pi.single j 1

lemma coordinate_trace (i : ι) (d : ℝ) (x : ι → ℝ) :
    trace (coordinateCoefficients i) d x = x i - d := by
  simp [trace, traceCLM_apply, coordinateCoefficients, Pi.single_apply]

lemma coordinate_quadratic (i : ι) (K : ι → ℝ) :
    quadratic (coordinateCoefficients i) K = K i^2 := by
  simp [quadratic, coordinateCoefficients, Pi.single_apply]

lemma difference_trace (i j : ι) (x : ι → ℝ) :
    trace (differenceCoefficients i j) 0 x = x i - x j := by
  simp only [trace, traceCLM_apply, differenceCoefficients, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  simp [Pi.single_apply]

lemma difference_quadratic (i j : ι) (hij : i ≠ j) (K : ι → ℝ) :
    quadratic (differenceCoefficients i j) K = K i^2 + K j^2 := by
  have he : ∀ k, differenceCoefficients i j k ^ 2 * K k ^ 2 =
      (if k = i then K i^2 else 0) + (if k = j then K j^2 else 0) := by
    intro k
    by_cases hki : k = i
    · subst k
      simp [differenceCoefficients, hij]
    · by_cases hkj : k = j
      · subst k
        simp [differenceCoefficients, hij.symm]
      · simp [differenceCoefficients, hki,hkj]
  simp only [quadratic, he, Finset.sum_add_distrib]
  simp

lemma coordinate_sqrt_quadratic (i : ι) (a : ι → ℝ) (ha : 0 ≤ a i) :
    quadratic (coordinateCoefficients i) (fun k => Real.sqrt (2*a k)) = 2*a i := by
  rw [coordinate_quadratic, Real.sq_sqrt (by positivity)]

lemma difference_sqrt_quadratic (i j : ι) (hij : i ≠ j) (a : ι → ℝ)
    (hai : 0 ≤ a i) (haj : 0 ≤ a j) :
    quadratic (differenceCoefficients i j) (fun k => Real.sqrt (2*a k)) = 2*a i + 2*a j := by
  rw [difference_quadratic i j hij, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]

/-- Strict ellipticity of either coordinate suffices at an X_i=Y_j contact. -/
lemma difference_quadratic_pos (i j : ι) (hij : i ≠ j) (K : ι → ℝ)
    (hK : K i ≠ 0 ∨ K j ≠ 0) : 0 < quadratic (differenceCoefficients i j) K := by
  rw [difference_quadratic i j hij]
  rcases hK with hi | hj
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hi) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hj)

/-- Nondegenerate regular physical endpoint trace. -/
lemma coordinate_quadratic_pos (i : ι) (K : ι → ℝ) (hK : K i ≠ 0) :
    0 < quadratic (coordinateCoefficients i) K := by
  rw [coordinate_quadratic]
  exact sq_pos_of_ne_zero hK

lemma coordinate_weighted_sum (i : ι) (g : ι → ℝ) :
    (∑ k, |coordinateCoefficients i k| * g k) = g i := by
  have he (k : ι) : |coordinateCoefficients i k| * g k = if k = i then g i else 0 := by
    by_cases hk : k = i <;> simp [coordinateCoefficients,hk]
  simp only [he]
  simp

lemma difference_weighted_sum (i j : ι) (hij : i ≠ j) (g : ι → ℝ) :
    (∑ k, |differenceCoefficients i j k| * g k) = g i + g j := by
  have he (k : ι) : |differenceCoefficients i j k| * g k =
      (if k = i then g i else 0) + (if k = j then g j else 0) := by
    by_cases hki : k = i
    · subst k; simp [differenceCoefficients,hij]
    · by_cases hkj : k = j
      · subst k; simp [differenceCoefficients,hij.symm]
      · simp [differenceCoefficients,hki,hkj]
  simp only [he,Finset.sum_add_distrib]
  simp

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Physical endpoint specialization of the actual stopped occupation theorem. -/
theorem coordinate_ae_time_face_probability_zero (S : Data (ι := ι) mΩ P)
    (i : ι) (endpoint : ℝ) (ρ : Ω → ℝ≥0)
    (hρ : IsStoppingTime S.filtration (fun ω => (ρ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hT : ∀ ω, ρ ω ≤ T) (C : ι → ℝ≥0) (R D V : ℝ≥0)
    (hK : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, ∀ k, ‖S.K t ω k‖ ≤ (C k : ℝ))
    (hR : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, |S.X t ω i - endpoint| ≤ (R : ℝ))
    (hD : ∀ᵐ ω ∂P, (∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), |S.a r.toNNReal ω i|) ≤ (D : ℝ))
    (hV : ∀ᵐ ω ∂P, (S.kL i ω (ρ ω) - S.kL i ω 0) +
      (S.kU i ω (ρ ω) - S.kU i ω 0) ≤ (V : ℝ))
    (hpos : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, S.X t ω i = endpoint → S.K t ω i ≠ 0) :
    ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)),
      P {ω | r ≤ (ρ ω : ℝ) ∧ S.X r.toNNReal ω i = endpoint} = 0 := by
  have hd : ∀ᵐ ω ∂P, (∑ k, ∫ r in Ioc (0 : ℝ) (ρ ω : ℝ),
      |coordinateCoefficients i k * S.a r.toNNReal ω k|) ≤ (D : ℝ) := by
    filter_upwards [hD] with ω hω
    simpa only [abs_mul, integral_const_mul, coordinate_weighted_sum] using hω
  have hv : ∀ᵐ ω ∂P, (∑ k, |coordinateCoefficients i k| *
      ((S.kL k ω (ρ ω) - S.kL k ω 0) + (S.kU k ω (ρ ω) - S.kU k ω 0))) ≤ (V : ℝ) := by
    simpa only [coordinate_weighted_sum] using hV
  have hr : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, |trace (coordinateCoefficients i) endpoint (S.X t ω)| ≤ (R : ℝ) := by
    simpa only [coordinate_trace] using hR
  have hp : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, trace (coordinateCoefficients i) endpoint (S.X t ω) = 0 →
      0 < quadratic (coordinateCoefficients i) (S.K t ω) := by
    filter_upwards [hpos] with ω hω t ht he
    rw [coordinate_trace,sub_eq_zero] at he
    exact coordinate_quadratic_pos i _ (hω t ht he)
  simpa only [coordinate_trace, sub_eq_zero] using
    ae_time_face_probability_zero S (coordinateCoefficients i) endpoint ρ hρ T hT C R D V hK hr hd hv hp

/-- Reflection-contact specialization, including independent coordinates on
opposite levels; their quadratic density is the sum of their squared noises. -/
theorem difference_ae_time_face_probability_zero (S : Data (ι := ι) mΩ P)
    (i j : ι) (hij : i ≠ j) (ρ : Ω → ℝ≥0)
    (hρ : IsStoppingTime S.filtration (fun ω => (ρ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hT : ∀ ω, ρ ω ≤ T) (C : ι → ℝ≥0) (R D V : ℝ≥0)
    (hK : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, ∀ k, ‖S.K t ω k‖ ≤ (C k : ℝ))
    (hR : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, |S.X t ω i - S.X t ω j| ≤ (R : ℝ))
    (hD : ∀ᵐ ω ∂P, (∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), |S.a r.toNNReal ω i|) +
      (∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), |S.a r.toNNReal ω j|) ≤ (D : ℝ))
    (hV : ∀ᵐ ω ∂P, ((S.kL i ω (ρ ω) - S.kL i ω 0) + (S.kU i ω (ρ ω) - S.kU i ω 0)) +
      ((S.kL j ω (ρ ω) - S.kL j ω 0) + (S.kU j ω (ρ ω) - S.kU j ω 0)) ≤ (V : ℝ))
    (hpos : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, S.X t ω i = S.X t ω j → S.K t ω i ≠ 0 ∨ S.K t ω j ≠ 0) :
    ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)),
      P {ω | r ≤ (ρ ω : ℝ) ∧ S.X r.toNNReal ω i = S.X r.toNNReal ω j} = 0 := by
  have hd : ∀ᵐ ω ∂P, (∑ k, ∫ r in Ioc (0 : ℝ) (ρ ω : ℝ),
      |differenceCoefficients i j k * S.a r.toNNReal ω k|) ≤ (D : ℝ) := by
    filter_upwards [hD] with ω hω
    simpa only [abs_mul, integral_const_mul, difference_weighted_sum i j hij] using hω
  have hv : ∀ᵐ ω ∂P, (∑ k, |differenceCoefficients i j k| *
      ((S.kL k ω (ρ ω) - S.kL k ω 0) + (S.kU k ω (ρ ω) - S.kU k ω 0))) ≤ (V : ℝ) := by
    simpa only [difference_weighted_sum i j hij] using hV
  have hr : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, |trace (differenceCoefficients i j) 0 (S.X t ω)| ≤ (R : ℝ) := by
    simpa only [difference_trace] using hR
  have hp : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, trace (differenceCoefficients i j) 0 (S.X t ω) = 0 →
      0 < quadratic (differenceCoefficients i j) (S.K t ω) := by
    filter_upwards [hpos] with ω hω t ht he
    rw [difference_trace,sub_eq_zero] at he
    exact difference_quadratic_pos i j hij _ (hω t ht he)
  simpa only [difference_trace, sub_eq_zero] using
    ae_time_face_probability_zero S (differenceCoefficients i j) 0 ρ hρ T hT C R D V hK hr hd hv hp

end LinearTraceOccupation
end InterlacingDiffusions.Stochastic
