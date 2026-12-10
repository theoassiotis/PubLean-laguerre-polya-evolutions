import ISDE.Intertwiners.PositiveGenerator

/-! Iterating the positive semigroup limit on products of observation tests.
The results are at the level of semigroup expectations. -/

open Filter MeasureTheory Set
open scoped Topology ZeroAtInfty ProbabilityTheory

namespace ISDE

/-- The iterated Markov expectation of a product of tests, starting at the
first observation. Each listed pair gives a test and the time until the
next observation; the last test is the terminal observation. -/
noncomputable def observationTest {E : Type*} [TopologicalSpace E] (S : Time → C₀(E, ℝ) →L[ℝ] C₀(E, ℝ))
    (steps : List (C₀(E, ℝ) × Time)) (terminal : C₀(E, ℝ)) : C₀(E, ℝ) :=
  steps.foldr (fun (f,t) g => f * S t g) terminal

open Approximation

variable (P : ∀ n, MarkovSemigroup (WFin (n+1)))
variable (hP : ∀ n t, positiveDALink n ∘ₖ (P (n+1)).kernel t =
    (P n).kernel t ∘ₖ positiveDALink n)
variable (hF : ∀ n, IsFeller (P n))
variable (hfinite : FiniteOrderedWindowSplineIdentity) (hboundary : GaussianBoundaryOrderedSplineIdentity)
variable (C : ∀ n, Submodule ℝ C₀(WFin (n+1), ℝ))
variable (hC : ∀ n, IsGeneratorCore (hF n).operator (C n))

local notation "H" => positiveBoundarySemigroup_isFeller P hP hF
local notation "π" => fun n => pullbackUnscaledCLM (Nat.succ_pos n)

private theorem pullbackUnscaledCLM_mul (n : ℕ) (f g : C₀(OmegaPlus, ℝ)) :
    π n (f*g) = π n f * π n g := by ext x; rfl

include hP hfinite hboundary hC in
private theorem positive_observation_step_tendsto
    {u : ∀ n, C₀(WFin (n+1), ℝ)} {v : C₀(OmegaPlus, ℝ)}
    (hu : Tendsto (fun n => ‖u n - π n v‖) atTop (𝓝 0)) (t : Time) :
    Tendsto (fun n => ‖(hF n).operator t (u n) - π n ((H).operator t v)‖) atTop (𝓝 0) := by
  have ht := positive_semigroup_tendsto P hP hF hfinite hboundary C hC v t
  have hbound (n : ℕ) :
      ‖(hF n).operator t (u n) - π n ((H).operator t v)‖ ≤
        ‖u n - π n v‖ + ‖(hF n).operator t (π n v) - π n ((H).operator t v)‖ := by
    have hh := dist_triangle ((hF n).operator t (u n)) ((hF n).operator t (π n v))
      (π n ((H).operator t v))
    simp only [dist_eq_norm, ← map_sub ((hF n).operator t)] at hh
    exact hh.trans (add_le_add ((hF n).norm_operator_apply_le _ _) le_rfl)
  exact squeeze_zero (fun _ => norm_nonneg _) hbound (by simpa only [zero_add] using hu.add ht)

include hP hfinite hboundary hC in
/-- The semigroup expectation of any finite product of (C_0) observation
tests converges uniformly over the initial unscaled finite rows. -/
theorem positive_observationTest_tendsto
    (steps : List (C₀(OmegaPlus, ℝ) × Time)) (terminal : C₀(OmegaPlus, ℝ)) :
    Tendsto (fun n => ‖observationTest (hF n).operator
      (steps.map (fun (f,t) => (π n f, t))) (π n terminal) -
      π n (observationTest (H).operator steps terminal)‖) atTop (𝓝 0) := by
  induction steps with
  | nil => simpa only [observationTest, List.map_nil, List.foldr_nil, sub_self, norm_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  | cons p steps ih =>
    obtain ⟨f,t⟩ := p
    let u (n : ℕ) := observationTest (hF n).operator
      (steps.map (fun (f,t) => (π n f,t))) (π n terminal)
    let v := observationTest (H).operator steps terminal
    have hu := positive_observation_step_tendsto P hP hF hfinite hboundary C hC ih t
    simp only [List.map_cons, observationTest, List.foldr_cons, pullbackUnscaledCLM_mul, ← mul_sub]
    refine squeeze_zero (g := fun n => ‖f‖ * ‖(hF n).operator t (u n) - π n ((H).operator t v)‖)
      (fun _ => norm_nonneg _) (fun n => ?_) ?_
    · change ‖π n f * ((hF n).operator t (u n) - π n ((H).operator t v))‖ ≤
        ‖f‖ * ‖(hF n).operator t (u n) - π n ((H).operator t v)‖
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        (norm_pullbackUnscaled_le (Nat.succ_pos n) f) (norm_nonneg _))
    · simpa only [mul_zero] using hu.const_mul ‖f‖

private theorem tendsto_integral_of_pullback {μn : ∀ n, ProbabilityMeasure (WFin (n+1))}
    {μ : ProbabilityMeasure OmegaPlus}
    (hμ : Tendsto (fun n => (μn n).map embedUnscaled) atTop (𝓝 μ))
    {u : ∀ n, C₀(WFin (n+1), ℝ)} {v : C₀(OmegaPlus, ℝ)}
    (hu : Tendsto (fun n => ‖u n - π n v‖) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, u n x ∂(μn n : Measure (WFin (n+1))))
      atTop (𝓝 (∫ x, v x ∂(μ : Measure OmegaPlus))) := by
  have hm := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ v.toBCF
  have he (n : ℕ) : (∫ x, π n v x ∂(μn n : Measure (WFin (n+1)))) =
      ∫ x, v.toBCF x ∂((μn n).map embedUnscaled : Measure OmegaPlus) := by
    change (∫ x, v (embedUnscaled x) ∂(μn n : Measure (WFin (n+1)))) =
      ∫ x, v x ∂Measure.map embedUnscaled (μn n : Measure (WFin (n+1)))
    exact (integral_map continuous_embedUnscaled.measurable.aemeasurable
      v.continuous.aestronglyMeasurable).symm
  simp_rw [← he] at hm
  change Tendsto _ atTop (𝓝 (∫ x, v x ∂(μ : Measure OmegaPlus))) at hm
  let e (n : ℕ) := (∫ x, u n x ∂(μn n : Measure (WFin (n+1)))) -
    ∫ x, π n v x ∂(μn n : Measure (WFin (n+1)))
  have herr (n : ℕ) : ‖e n‖ ≤ ‖u n - π n v‖ := by
    unfold e
    have h₁ : Integrable (u n) (μn n : Measure (WFin (n+1))) := (u n).toBCF.integrable _
    have h₂ : Integrable (π n v) (μn n : Measure (WFin (n+1))) := (π n v).toBCF.integrable _
    rw [← integral_sub h₁ h₂]
    have hbound (x : WFin (n+1)) : ‖u n x - π n v x‖ ≤ ‖u n - π n v‖ :=
      BoundedContinuousFunction.norm_coe_le_norm ((u n - π n v).toBCF) x
    simpa using norm_integral_le_of_norm_le_const (μ := (μn n : Measure (WFin (n+1))))
      (Eventually.of_forall hbound)
  have hE : Tendsto e atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) herr hu)
  simpa only [e, sub_add_cancel, zero_add] using hE.add hm

include hP hfinite hboundary hC in
/-- Convergence of iterated semigroup expectations against varying initial
laws. The first observation follows an arbitrary initial waiting time. -/
theorem positive_integral_observationTest_tendsto
    (μn : ∀ n, ProbabilityMeasure (WFin (n+1))) (μ : ProbabilityMeasure OmegaPlus)
    (hμ : Tendsto (fun n => (μn n).map embedUnscaled) atTop (𝓝 μ))
    (t₀ : Time) (steps : List (C₀(OmegaPlus, ℝ) × Time)) (terminal : C₀(OmegaPlus, ℝ)) :
    Tendsto (fun n => ∫ x, (hF n).operator t₀
      (observationTest (hF n).operator (steps.map (fun (f,t) => (π n f,t))) (π n terminal)) x
      ∂(μn n : Measure (WFin (n+1))))
      atTop (𝓝 (∫ x, (H).operator t₀ (observationTest (H).operator steps terminal) x
        ∂(μ : Measure OmegaPlus))) := by
  apply tendsto_integral_of_pullback hμ
  exact positive_observation_step_tendsto P hP hF hfinite hboundary C hC
    (positive_observationTest_tendsto P hP hF hfinite hboundary C hC steps terminal) t₀

end ISDE
