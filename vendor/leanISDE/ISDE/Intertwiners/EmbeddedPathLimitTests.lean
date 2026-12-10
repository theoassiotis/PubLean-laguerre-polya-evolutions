import ISDE.Intertwiners.ApproximatePathContainment
import ISDE.Intertwiners.FinitePastObservations
import ISDE.Intertwiners.MarkovFromFiniteObservations

/-! Finite Markov tests pass to any compact-open path limit under
uniform finite Feller semigroup approximation. -/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped BigOperators BoundedContinuousFunction NNReal ProbabilityTheory Topology ZeroAtInfty

namespace ISDE

section DeterministicMarkov

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [LocallyCompactSpace X] [PolishSpace X]
  {P : MarkovSemigroup X} {μ : ProbabilityMeasure (Path X)}

/-- The declared strong Markov law implies its deterministic-time
transition identities on every canonical past event. -/
theorem StrongMarkovLaw.markovOnPathPast (F : IsFeller P) (h : StrongMarkovLaw P μ) :
    MarkovOnPathPast P μ.toMeasure := by
  intro s t A hA
  let _ := P.markov t
  apply measure_ext_of_integral_c0
  intro f
  let c := 1 + ‖f‖
  have hc : 0 < c := by dsimp [c]; positivity
  let g : C₀(X, ℝ) := c⁻¹ • f
  have hNorm (x : X) : |g x| ≤ 1 := by
    change |c⁻¹ * f x| ≤ 1
    rw [abs_mul, abs_of_pos (inv_pos.mpr hc), ← div_eq_inv_mul, div_le_one hc]
    exact (f.toBCF.norm_coe_le_norm x).trans (by dsimp [c]; linarith)
  let τ : Path X → WithTop Time := fun _ => (s : Time)
  have hτ : IsStoppingTime pathFiltration τ := isStoppingTime_const _ s
  have hfin : ∀ᵐ p ∂μ.toMeasure, τ p ≠ ⊤ := Eventually.of_forall fun _ => WithTop.coe_ne_top
  have hAs : MeasurableSet[hτ.measurableSpace] A := by
    change MeasurableSet[(isStoppingTime_const pathFiltration s).measurableSpace] A
    rwa [IsStoppingTime.measurableSpace_const]
  have hM := h τ hτ hfin t A hAs g g.continuous.measurable hNorm
  have hObs : (∫ p in A, g (p (s+t)) ∂μ.toMeasure) =
      ∫ p in A, F.operator t g (p s) ∂μ.toMeasure := by
    simpa only [τ, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe, F.operator_apply] using hM
  let R := μ.toMeasure.restrict A
  have hTest : (∫ y, g y ∂R.map (fun p => p (s+t))) =
      ∫ y, g y ∂(P.kernel t ∘ₘ R.map (fun p => p s)) := by
    calc
      _ = ∫ p, g (p (s+t)) ∂R :=
        integral_map (ContinuousMap.measurable_eval (s+t)).aemeasurable g.continuous.measurable.aestronglyMeasurable
      _ = ∫ p, F.operator t g (p s) ∂R := hObs
      _ = ∫ y, F.operator t g y ∂R.map (fun p => p s) :=
        (integral_map (ContinuousMap.measurable_eval s).aemeasurable
          (F.operator t g).continuous.measurable.aestronglyMeasurable).symm
      _ = _ := integral_c0Kernel_measure_comp (P.kernel t) (F.1 t) _ g
  change (∫ y, c⁻¹ * f y ∂R.map (fun p => p (s+t))) =
      ∫ y, c⁻¹ * f y ∂(P.kernel t ∘ₘ R.map (fun p => p s)) at hTest
  rw [integral_const_mul, integral_const_mul] at hTest
  exact mul_left_cancel₀ (inv_ne_zero hc.ne') hTest

end DeterministicMarkov

variable {S : Type*} {E : ℕ → Type*}
  [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S] [LocallyCompactSpace S]
  [PolishSpace S]
  [∀ n, TopologicalSpace (E n)] [∀ n, MeasurableSpace (E n)] [∀ n, BorelSpace (E n)]
  [∀ n, LocallyCompactSpace (E n)] [∀ n, PolishSpace (E n)]
  {P : MarkovSemigroup S} {Pₙ : ∀ n, MarkovSemigroup (E n)}
  (F : IsFeller P) (Fn : ∀ n, IsFeller (Pₙ n)) (Q : ∀ n, PathFamily (Pₙ n))
  (e : ∀ n, C(E n, S)) (π : ∀ n, C₀(S, ℝ) →L[ℝ] C₀(E n, ℝ))
  (hπ : ∀ n f x, π n f x = f (e n x)) (hApprox : UniformSemigroupApproximation F Fn π)

set_option maxHeartbeats 1200000 in
include hπ hApprox in
/-- All limit points satisfy the boundary Markov identities for
bounded tests of finitely many past observations. -/
theorem embeddedFinitePathLaw_clusterPoint_markov_test
    (ν : ∀ n, ProbabilityMeasure (E n)) {μ : ProbabilityMeasure (Path S)}
    (hμ : MapClusterPt μ atTop (fun n => embeddedFinitePathLaw Q e ν n))
    (s t : Time) (I : Finset (Iic s)) (g : I → C₀(S, ℝ)) (f : C₀(S, ℝ)) :
    (∫ p, (∏ i, g i (p i.val.val)) * f (p (s+t)) ∂μ.toMeasure) =
      ∫ p, (∏ i, g i (p i.val.val)) * F.operator t f (p s) ∂μ.toMeasure := by
  let A := finitePastProduct I g
  let Δ := A * pathEvaluationTest f (s+t) - A * pathEvaluationTest (F.operator t f) s
  let J (ρ : ProbabilityMeasure (Path S)) := ∫ p, Δ p ∂ρ.toMeasure
  have hJ : Continuous J := ProbabilityMeasure.continuous_integral_boundedContinuousFunction Δ
  let v (n : ℕ) := (Fn n).operator t (π n f) - π n (F.operator t f)
  let μn (n : ℕ) := embeddedFinitePathLaw Q e ν n
  have hv : Tendsto (fun n => ‖v n‖) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hApprox f t ε hε] with n hn
    simpa only [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] using hn t le_rfl
  have he (n : ℕ) : ‖J (μn n)‖ ≤ ‖A‖ * ‖v n‖ := by
    let ρ := (pathLaw (Q n) (ν n)).toMeasure
    let a := finitePastProduct I (fun i => π n (g i))
    have hA (p : Path (E n)) : A (embeddedPath (e n) p) = a p := by
      simp only [A, a, finitePastProduct_apply, hπ]
      rfl
    have hΔ (p : Path (E n)) : Δ (embeddedPath (e n) p) =
        a p * (π n f) (p (s+t)) - a p * (π n (F.operator t f)) (p s) := by
      change A (embeddedPath (e n) p) * f (e n (p (s+t))) -
        A (embeddedPath (e n) p) * F.operator t f (e n (p s)) = _
      rw [hA, hπ, hπ]
    have hLeft : Integrable (fun p : Path (E n) => a p * (π n f) (p (s+t))) ρ :=
      (a * pathEvaluationTest (π n f) (s+t)).integrable ρ
    have hRight : Integrable (fun p : Path (E n) => a p * (π n (F.operator t f)) (p s)) ρ :=
      (a * pathEvaluationTest (π n (F.operator t f)) s).integrable ρ
    have hRight' : Integrable (fun p : Path (E n) => a p * (Fn n).operator t (π n f) (p s)) ρ :=
      (a * pathEvaluationTest ((Fn n).operator t (π n f)) s).integrable ρ
    have hMarkov := (((Q n).strongMarkov (ν n)).markovOnPathPast (Fn n)).integral_mul_evaluation (Fn n) s t
      (π n f) a (stronglyMeasurable_finitePastProduct I (fun i => π n (g i)))
    change (∫ p, a p * (π n f) (p (s+t)) ∂ρ) =
      ∫ p, a p * (Fn n).operator t (π n f) (p s) ∂ρ at hMarkov
    have hTest : J (μn n) = ∫ p, a p * v n (p s) ∂ρ := by
      change (∫ p, Δ p ∂ρ.map (embeddedPath (e n))) = _
      rw [integral_map (continuous_embeddedPath (e n)).measurable.aemeasurable Δ.continuous.measurable.aestronglyMeasurable]
      simp_rw [hΔ]
      rw [integral_sub hLeft hRight, hMarkov, ← integral_sub hRight' hRight]
      apply integral_congr_ae
      exact Eventually.of_forall fun p => by
        change a p * (Fn n).operator t (π n f) (p s) - a p * (π n (F.operator t f)) (p s) =
          a p * ((Fn n).operator t (π n f) (p s) - (π n (F.operator t f)) (p s))
        ring
    rw [hTest]
    have hBound : ∀ᵐ p ∂ρ, ‖a p * v n (p s)‖ ≤ ‖A‖ * ‖v n‖ := by
      filter_upwards with p
      rw [norm_mul]
      have h₁ : ‖a p‖ ≤ ‖A‖ := by rw [← hA]; exact A.norm_coe_le_norm _
      have h₂ : ‖v n (p s)‖ ≤ ‖v n‖ := (v n).toBCF.norm_coe_le_norm _
      exact mul_le_mul h₁ h₂ (norm_nonneg _) (norm_nonneg _)
    simpa using norm_integral_le_of_norm_le_const hBound
  have hZero : Tendsto (fun n => J (μn n)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) he (by simpa using hv.const_mul ‖A‖))
  have hEq : J μ = 0 := eq_of_nhds_neBot ((hμ.continuousAt_comp hJ.continuousAt).clusterPt.mono hZero)
  change (∫ p, (A * pathEvaluationTest f (s+t)) p - (A * pathEvaluationTest (F.operator t f) s) p ∂μ.toMeasure) = 0 at hEq
  rw [integral_sub ((A * pathEvaluationTest f (s+t)).integrable μ.toMeasure)
    ((A * pathEvaluationTest (F.operator t f) s).integrable μ.toMeasure)] at hEq
  have h := sub_eq_zero.mp hEq
  change (∫ p, A p * f (p (s+t)) ∂μ.toMeasure) =
    ∫ p, A p * F.operator t f (p s) ∂μ.toMeasure at h
  simpa only [A, finitePastProduct_apply] using h

end ISDE
