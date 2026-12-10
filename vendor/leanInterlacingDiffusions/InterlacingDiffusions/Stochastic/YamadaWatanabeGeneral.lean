module

public import InterlacingDiffusions.Stochastic.YamadaWatanabeLocalization
public import InterlacingDiffusions.Analysis.YWModulusConstruction
import Mathlib.Tactic

/-! General source-modulus uniqueness for GIVEN actual classical reflected
solutions. Source: arXiv:1607.07182v3, Appendix5.1, Proposition5.2. Both analytic
YW tests and stochastic localization are produced by checked prerequisites.
This does not construct solutions or identify their law. Before-collapse
random-lifetime solutions still require the separate live-prefix adapter. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {lower upper : Ω → C(ℝ≥0, ℝ)}

/-- General nondecreasing-modulus pathwise uniqueness. The actual analytic
family is constructed from the divergent reciprocal; all stochastic stopping,
expectation and Gronwall estimates are proved rather than assumed. -/
theorem reflected_pathwise_unique_of_modulus
    (S R : ReflectedSolution P B hB ℱ hBa hind σ b lower upper)
    {D₀ : Set ℝ} {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (c : ℝ≥0)
    (hnoise : ∀ x ∈ D₀, ∀ y ∈ D₀, x ≠ y → (σ x - σ y)^2 ≤ (c : ℝ) * ρ |x-y|)
    (hSD : ∀ᵐ ω ∂P, ∀ t, S.path t ω ∈ D₀)
    (hRD : ∀ᵐ ω ∂P, ∀ t, R.path t ω ∈ D₀)
    (L : ℝ≥0) (hb : LipschitzOnWith L b D₀) (h0 : S.path 0 =ᵐ[P] R.path 0) :
    ∀ᵐ ω ∂P, ∀ T, S.path T ω = R.path T ω :=
  reflected_pathwise_unique S R (hρ.testFamilyOn σ D₀ c hnoise) hSD hRD L hb h0

/-- Exact factor2 transfer from the paper's printed modulus on √a to the
actual SDE coefficient √(2a). No regularity of the modulus is used. -/
theorem sqrt_two_noise_bound {a ρ : ℝ → ℝ} {D₀ : Set ℝ}
    (hnoise : ∀ x ∈ D₀, ∀ y ∈ D₀, x ≠ y →
      (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|) :
    ∀ x ∈ D₀, ∀ y ∈ D₀, x ≠ y →
      (Real.sqrt (2*a x) - Real.sqrt (2*a y))^2 ≤ (2 : ℝ≥0) * ρ |x-y| := by
  intro x hx y hy hxy
  calc
    _ = (Real.sqrt 2 * (Real.sqrt (a x) - Real.sqrt (a y))) ^ 2 := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    _ = 2 * (Real.sqrt (a x) - Real.sqrt (a y))^2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hnoise x hx y hy hxy) (by norm_num)

/-- Source normalization σ=√(2a) with the printed √a modulus, explicit
nonnegative a on the actual state domain, and domain-restricted Lipschitz b.
This is genuine unbounded actual-solution uniqueness, not an existence result. -/
theorem reflected_sqrt_two_pathwise_unique {a ρ : ℝ → ℝ} {D₀ : Set ℝ}
    (S R : ReflectedSolution P B hB ℱ hBa hind (fun x => Real.sqrt (2*a x)) b lower upper)
    (_ha : ∀ x ∈ D₀, 0 ≤ a x) (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ x ∈ D₀, ∀ y ∈ D₀, x ≠ y →
      (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)
    (hSD : ∀ᵐ ω ∂P, ∀ t, S.path t ω ∈ D₀)
    (hRD : ∀ᵐ ω ∂P, ∀ t, R.path t ω ∈ D₀)
    (L : ℝ≥0) (hb : LipschitzOnWith L b D₀) (h0 : S.path 0 =ᵐ[P] R.path 0) :
    ∀ᵐ ω ∂P, ∀ T, S.path T ω = R.path T ω :=
  reflected_pathwise_unique_of_modulus S R hρ 2 (sqrt_two_noise_bound hnoise) hSD hRD L hb h0

/-- General-modulus uniqueness of the actual path and signed regulator net.
This does not identify the two individual pushing functions at touching walls. -/
theorem reflected_solution_pathwise_unique_of_modulus
    (S R : ReflectedSolution P B hB ℱ hBa hind σ b lower upper)
    {D₀ : Set ℝ} {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (c : ℝ≥0)
    (hnoise : ∀ x ∈ D₀, ∀ y ∈ D₀, x ≠ y → (σ x - σ y)^2 ≤ (c : ℝ) * ρ |x-y|)
    (hSD : ∀ᵐ ω ∂P, ∀ t, S.path t ω ∈ D₀)
    (hRD : ∀ᵐ ω ∂P, ∀ t, R.path t ω ∈ D₀)
    (L : ℝ≥0) (hb : LipschitzOnWith L b D₀) (h0 : S.path 0 =ᵐ[P] R.path 0) :
    ∀ᵐ ω ∂P, ∀ T, S.path T ω = R.path T ω ∧
      S.lowerPush ω T - S.upperPush ω T = R.lowerPush ω T - R.upperPush ω T := by
  have hp := reflected_pathwise_unique_of_modulus S R hρ c hnoise hSD hRD L hb h0
  have hn := S.regulator_net_unique R hp
  filter_upwards [hp, hn] with ω hpω hnω T
  exact ⟨hpω T, hnω T⟩

end InterlacingDiffusions.Stochastic
