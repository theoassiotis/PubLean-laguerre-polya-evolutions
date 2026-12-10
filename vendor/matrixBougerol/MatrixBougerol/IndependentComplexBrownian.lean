module

public import MatrixBougerol.ComplexQuadraticVariation
public import MatrixBougerol.JointBrownianFiltration

/-!
The paper's complex Brownian quadratic-variation normalization, proved from
independent real Brownian component laws. Measurable evaluations specify the
versions used to form the joint natural filtration. All adaptation and
individual/joint increment-past independence conditions are produced, rather
than assumed. These statements concern given drivers and actual finite-mesh
process sums; they do not construct a Brownian probability-space model.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
open MatrixBougerol.ComplexQuadraticVariation
open MatrixBougerol.JointBrownianFiltration

namespace MatrixBougerol.IndependentComplexBrownian

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {B C : ℝ≥0 → Ω → ℝ}
  (hB : IsPreBrownianReal B P) (hC : IsPreBrownianReal C P)
  (mB : ∀ t, Measurable (B t)) (mC : ∀ t, Measurable (C t))
  (hBC : IndepFun (fun ω t => B t ω) (fun ω t => C t ω) P)

include hB hC mB mC hBC in
/-- Quantitative mean-square cancellation of the unconjugated complex quadratic sum. -/
lemma quadratic_energy_le (T : ℝ≥0) (n : ℕ) :
    (∫ ω, ‖complexQuadraticSum B C (uniformItoTime T n) (n + 1) ω‖ ^ 2 ∂P) ≤
      12 * (T : ℝ) ^ 2 / (n + 1) := by
  exact complex_uniform_quadratic_energy_le hB hC (jointFiltration mB mC)
    (stronglyAdapted_left mB mC) (stronglyAdapted_right mB mC)
    (fun _ _ hst => left_increment_indep_past hB hC mB mC hBC hst)
    (fun _ _ hst => right_increment_indep_past hB hC mB mC hBC hst)
    (fun s t _ => indepFun_increments hBC s t)
    (fun _ _ hst => joint_increment_indep_past hB hC mB mC hBC hst) T n

include hB hC mB mC hBC in
/-- Quantitative mean-square approximation of the conjugate quadratic sum by 2T. -/
lemma conjugate_quadratic_energy_le (T : ℝ≥0) (n : ℕ) :
    (∫ ω, ‖complexConjugateQuadraticSum B C (uniformItoTime T n) (n + 1) ω -
      (2 * (T : ℝ) : ℂ)‖ ^ 2 ∂P) ≤ 8 * (T : ℝ) ^ 2 / (n + 1) := by
  exact complex_uniform_conjugate_quadratic_energy_le hB hC (jointFiltration mB mC)
    (stronglyAdapted_left mB mC) (stronglyAdapted_right mB mC)
    (fun _ _ hst => left_increment_indep_past hB hC mB mC hBC hst)
    (fun _ _ hst => right_increment_indep_past hB hC mB mC hBC hst) T n

include hB hC mB mC hBC in
/-- For independent real Brownian components, sums of (ΔZ)² tend to zero in mean square. -/
lemma quadratic_mean_square_tendsto (T : ℝ≥0) :
    Tendsto (fun n => ∫ ω,
      ‖complexQuadraticSum B C (uniformItoTime T n) (n + 1) ω‖ ^ 2 ∂P)
      atTop (nhds 0) := by
  exact complex_uniform_quadratic_mean_square_tendsto hB hC (jointFiltration mB mC)
    (stronglyAdapted_left mB mC) (stronglyAdapted_right mB mC)
    (fun _ _ hst => left_increment_indep_past hB hC mB mC hBC hst)
    (fun _ _ hst => right_increment_indep_past hB hC mB mC hBC hst)
    (fun s t _ => indepFun_increments hBC s t)
    (fun _ _ hst => joint_increment_indep_past hB hC mB mC hBC hst) T

include hB hC mB mC hBC in
/-- For independent real Brownian components, sums of ΔZ·conj(ΔZ) tend to 2T in mean square. -/
lemma conjugate_quadratic_mean_square_tendsto (T : ℝ≥0) :
    Tendsto (fun n => ∫ ω,
      ‖complexConjugateQuadraticSum B C (uniformItoTime T n) (n + 1) ω -
        (2 * (T : ℝ) : ℂ)‖ ^ 2 ∂P) atTop (nhds 0) := by
  exact complex_uniform_conjugate_quadratic_mean_square_tendsto
    hB hC (jointFiltration mB mC)
    (stronglyAdapted_left mB mC) (stronglyAdapted_right mB mC)
    (fun _ _ hst => left_increment_indep_past hB hC mB mC hBC hst)
    (fun _ _ hst => right_increment_indep_past hB hC mB mC hBC hst) T

end MatrixBougerol.IndependentComplexBrownian
