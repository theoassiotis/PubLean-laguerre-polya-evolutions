import ISDE.Characteristic.DoubleStoppedResidualSums
import ISDE.Probability.L2BoundedMartingaleLimit

/-! A single trace stop applies to sums of arbitrarily many labels.
The amplitude exits are removed in L¹ with a uniform second-moment bound. -/

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Topology

namespace ISDE

open LaguerreGeneral.Internal

/-- The adapted trace-stopped version of the sum over a given finite set. -/
noncomputable def traceStoppedResidualSum (η : ℝ) (R : ℝ) (T : Time) (J : Finset ℕ) :
    Time → Path OmegaPlus → ℝ :=
  Finite.closedExitStopped (traceExitSensor R) T (finiteResidualSum η J)

theorem ae_traceStoppedResidualSum_eq {η : ℝ} {μ : Measure (Path OmegaPlus)} [IsProbabilityMeasure μ]
    (hStrict : ∀ᵐ p ∂μ, ∀ t, IsStrict (particles (p t)))
    (R : ℝ) (T : Time) (J : Finset ℕ) :
    ∀ᵐ p ∂μ, ∀ t, traceStoppedResidualSum η R T J t p =
      finiteResidualSum η J (min t (boundedClosedExitTime (traceExitSensor R) T p)) p :=
  Finite.ae_closedExitStopped_eq (traceExitSensor R) T
    (Eventually.of_forall (continuous_traceExitSensor R)) (finiteResidualSum η J)
    (hStrict.mono fun p hp => continuous_finiteResidualSum η J p hp)

/-- Orthogonality of the compensated cross-products proves a uniform
terminal L² tail estimate after a common trace localization. -/
theorem traceStoppedResidualSum_martingale {η : ℝ} {μ : Measure (Path OmegaPlus)} [IsProbabilityMeasure μ]
    (hLocal : ∀ K, HasLocalResidualMartingales η K μ)
    (hStrict : ∀ᵐ p ∂μ, ∀ t, IsStrict (particles (p t)))
    (R : ℝ) (T : Time) (hR : ∀ᵐ p ∂μ, (gamma (p 0) : ℝ) ≤ R)
    (J : Finset ℕ) (k : ℕ) (hk : ∀ i ∈ J, k ≤ i) :
    let M := traceStoppedResidualSum η R T J
    Martingale M pathFiltration μ ∧ ∀ t, Integrable (fun p => M t p ^ 2) μ ∧
      (∫ p, M t p ^ 2 ∂μ) ≤ (T:ℝ) * (R^2/((k:ℝ)+1)) := by
  let M := traceStoppedResidualSum η R T J
  let σ := boundedClosedExitTime (traceExitSensor R) T
  obtain ⟨K,hK⟩ := Finset.exists_nat_subset_range J
  obtain ⟨L,_,_,hExhaust,hM,hV⟩ := hLocal K
  have hStep (m : ℕ) := exists_doubleStoppedResidualSum hStrict K J hK k hk (L m) R (m:Time) T
    (hExhaust.mono fun _ he => he.1 m) hR (hM m) (hV m)
  choose Mₙ hMn hMe hSecond using hStep
  have hAll := ae_all_iff.mpr hMe
  have hEq := ae_traceStoppedResidualSum_eq (η := η) hStrict R T J
  have hConv (t : Time) : ∀ᵐ p ∂μ, Tendsto (fun m => Mₙ m t p) atTop (𝓝 (M t p)) := by
    filter_upwards [hAll,hEq,hExhaust] with p hp he hext
    apply tendsto_const_nhds.congr'
    have hge := (tendsto_atTop.mp hext.2 (σ p))
    filter_upwards [hge] with m hm
    change traceStoppedResidualSum η R T J t p = Mₙ m t p
    rw [hp m t, he t, min_eq_left ((min_le_right t (σ p)).trans hm)]
  exact martingale_of_ae_tendsto_of_uniform_secondMoment pathFiltration Mₙ M hMn
    (Finite.stronglyAdapted_closedExitStopped pathFiltration (traceExitSensor R)
      (stronglyAdapted_traceExitSensor R) T (finiteResidualSum η J) (stronglyAdapted_finiteResidualSum η J))
    hConv (fun _ => (T:ℝ) * (R^2/((k:ℝ)+1))) hSecond

end ISDE
