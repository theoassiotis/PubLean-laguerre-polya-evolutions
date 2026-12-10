module

public import InterlacingDiffusions.Stochastic.CountableGaussianSupply
public import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! Exact Gaussian law identification for actual limits in probability.
The convergence premise is used as a proved approximation edge, not as an
assertion that a Brownian or continuous limit already exists. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace InterlacingDiffusions.Stochastic

/-- Limits in probability of actual real Gaussian variables have the limiting
Gaussian law whenever the actual Gaussian parameters converge. The proof uses
characteristic-function convergence and uniqueness, and requires no moment
convergence assumption. -/
theorem hasLaw_gaussianReal_of_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (Y : Ω → ℝ)
    (m : ℕ → ℝ) (v : ℕ → ℝ≥0) (m₀ : ℝ) (v₀ : ℝ≥0)
    (hLaw : ∀ n, HasLaw (X n) (gaussianReal (m n) (v n)) P)
    (hconv : TendstoInMeasure P X atTop Y)
    (hm : Tendsto m atTop (𝓝 m₀)) (hv : Tendsto v atTop (𝓝 v₀)) :
    HasLaw Y (gaussianReal m₀ v₀) P := by
  have hXm (n) := (hLaw n).aemeasurable
  have hYm := hconv.aemeasurable hXm
  have hdist := hconv.tendstoInDistribution hXm
  refine ⟨hYm, ?_⟩
  apply Measure.ext_of_charFun
  ext t
  have hc : Continuous (fun p : ℝ × ℝ≥0 => charFun (gaussianReal p.1 p.2) t) := by
    simp_rw [charFun_gaussianReal]
    fun_prop
  have ht : Tendsto (fun n => charFun (gaussianReal (m n) (v n)) t) atTop
      (𝓝 (charFun (gaussianReal m₀ v₀) t)) :=
    hc.continuousAt.tendsto.comp (hm.prodMk_nhds hv)
  have ht' : Tendsto (fun n => charFun (P.map (X n)) t) atTop
      (𝓝 (charFun (gaussianReal m₀ v₀) t)) := by
    convert ht using 1
    ext n
    rw [(hLaw n).map_eq]
  exact tendsto_nhds_unique (hdist.tendsto_charFun t) ht'

/-- A literal sequence of finite coefficient sums on the actual Gaussian
supply has the predicted centered Gaussian limit law once its convergence in
probability and actual finite variance limit have been proved. -/
theorem gaussianFiniteSum_limit_hasLaw (s : ℕ → Finset ℕ) (a : ℕ → ℕ → ℝ)
    (Y : GaussianSequenceSample → ℝ) (v : ℝ≥0)
    (hconv : TendstoInMeasure gaussianSequenceMeasure
      (fun n => gaussianFiniteSum (s n) (a n)) atTop Y)
    (hv : Tendsto (fun n => (∑ i : s n, (a n i) ^ 2).toNNReal) atTop (𝓝 v)) :
    HasLaw Y (gaussianReal 0 v) gaussianSequenceMeasure := by
  have : IsProbabilityMeasure gaussianSequenceMeasure := gaussianSequenceMeasure_probability
  exact hasLaw_gaussianReal_of_tendstoInMeasure gaussianSequenceMeasure _ Y
    (fun _ => 0) _ 0 v (fun n => gaussianFiniteSum_hasLaw (s n) (a n)) hconv
    tendsto_const_nhds hv

end InterlacingDiffusions.Stochastic
