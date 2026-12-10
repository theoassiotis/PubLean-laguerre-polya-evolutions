import ISDE.Intertwiners.HuaPickrellBoundary
import ISDE.Intertwiners.HuaPickrellFactorialLimits
import ISDE.Probability.FactorialMomentConvergence

/-! The normalized finite Hua–Pickrell corners recover their coherent
boundary law, as in Qiu (14). The same coherent array gives convergence of
local factorial statistics when their second moments are uniformly bounded. -/

open Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory Topology

namespace ISDE

open OrbitalBeta OrbitalBeta.Draft OrbitalBeta.Foundations

theorem huaPickrellBoundaryEquilibrium_mix_marginal
    (s : ℂ) (hs : (-1 / 2 : ℝ) < s.re) (n : ℕ) :
    (unitaryOrbitalBoundary.mix (huaPickrellBoundaryEquilibrium s hs) : Measure Array).map
        (fun a => a n) = (huaPickrellSignedRow s hs n : Measure (Row (n + 1))) := by
  let μ := huaPickrellBoundaryEquilibrium s hs
  rw [← huaPickrellBoundaryEquilibrium_marginal s hs n]
  ext U hU
  rw [Measure.map_apply (measurable_pi_apply n) hU, Measure.bind_apply hU (Kernel.aemeasurable _),
    (unitaryOrbitalBoundary.mixture.2.1 μ).2 _ ((measurable_pi_apply n) hU)]
  apply lintegral_congr
  intro w
  rw [boundaryDACorner_apply, Measure.map_apply (measurable_pi_apply n) hU]

/-- The embedded finite corner probabilities converge weakly in the
enhanced state space, with the rank normalization of (40). -/
theorem tendsto_huaPickrellSignedRow_embedOrbitalRow
    (s : ℂ) (hs : (-1 / 2 : ℝ) < s.re) :
    Tendsto (fun n => (huaPickrellSignedRow s hs n).map (embedOrbitalRow n)) atTop
      (𝓝 (huaPickrellBoundaryEquilibrium s hs)) := by
  let μ := huaPickrellBoundaryEquilibrium s hs
  let M : Measure Array := unitaryOrbitalBoundary.mix μ
  obtain ⟨recover, hRecover, _, hRecovery⟩ := unitaryOrbitalBoundary.recovery
  obtain ⟨hOV, hLaw⟩ := hRecovery μ
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have he (n : ℕ) : (∫ ω, f ω ∂((huaPickrellSignedRow s hs n).map (embedOrbitalRow n)).toMeasure) =
      ∫ a, f (embedOrbitalRow n (a n)) ∂M := by
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map (continuous_embedOrbitalRow n).measurable.aemeasurable
        f.continuous.measurable.aestronglyMeasurable,
      ← huaPickrellBoundaryEquilibrium_mix_marginal s hs n,
      integral_map (measurable_pi_apply n).aemeasurable
        (f.continuous.comp (continuous_embedOrbitalRow n)).measurable.aestronglyMeasurable]
  simp_rw [he]
  change Tendsto _ _ (𝓝 (∫ ω, f ω ∂(μ : Measure Omega)))
  rw [← hLaw, integral_map hRecover.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    (fun n => (f.continuous.measurable.comp
      ((continuous_embedOrbitalRow n).measurable.comp (measurable_pi_apply n))).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun a => f.norm_coe_le_norm _) ?_
  exact hOV.mono fun a ha => (f.continuous.tendsto _).comp
    ((tendsto_rowBoundary_of_ovLimit ha).congr (rowBoundary_eq_embedOrbitalRow a))

/-- The finite normalized factorial test expectations converge to those
of the actual equilibrium under a uniform second moment bound. -/
theorem tendsto_huaPickrellBoundaryEquilibrium_factorial
    (s : ℂ) (hs : (-1 / 2 : ℝ) < s.re) {k : ℕ}
    (f : (Fin k → ℝ) → ℝ≥0∞) (hf : Continuous f)
    (hzero : ∃ ε > 0, ∀ y, (∃ j, |y j| < ε) → f y = 0)
    {B : ℝ≥0∞} (hB : B ≠ ∞)
    (hbound : ∀ n, (∫⁻ b, (huaPickrellFactorialStatistic f (embedOrbitalRow n b))^2
        ∂(huaPickrellSignedRow s hs n : Measure (Row (n + 1)))) ≤ B) :
    Tendsto (fun n => ∫⁻ b, huaPickrellFactorialStatistic f (embedOrbitalRow n b)
      ∂(huaPickrellSignedRow s hs n : Measure (Row (n + 1)))) atTop
      (𝓝 (∫⁻ ω, huaPickrellFactorialStatistic f ω
        ∂(huaPickrellBoundaryEquilibrium s hs : Measure Omega))) := by
  let μ := huaPickrellBoundaryEquilibrium s hs
  let M : Measure Array := unitaryOrbitalBoundary.mix μ
  obtain ⟨recover, hRecover, _, hRecovery⟩ := unitaryOrbitalBoundary.recovery
  obtain ⟨hOV, hLaw⟩ := hRecovery μ
  have hmeas := measurable_huaPickrellFactorialStatistic hf.measurable
  have hmeasRow (n : ℕ) :
      Measurable (fun b : Row (n + 1) => huaPickrellFactorialStatistic f (embedOrbitalRow n b)) :=
    hmeas.comp (continuous_embedOrbitalRow n).measurable
  have he (n : ℕ) : (∫⁻ b, huaPickrellFactorialStatistic f (embedOrbitalRow n b)
      ∂(huaPickrellSignedRow s hs n : Measure (Row (n + 1)))) =
      ∫⁻ a, huaPickrellFactorialStatistic f (embedOrbitalRow n (a n)) ∂M := by
    rw [← huaPickrellBoundaryEquilibrium_mix_marginal s hs n,
      lintegral_map (hmeasRow n) (measurable_pi_apply n)]
  simp_rw [he]
  change Tendsto _ _ (𝓝 (∫⁻ ω, huaPickrellFactorialStatistic f ω ∂(μ : Measure Omega)))
  rw [← hLaw, lintegral_map hmeas hRecover]
  refine tendsto_lintegral_of_ae_tendsto_of_square_bound (B := B)
    (fun n => hmeas.comp ((continuous_embedOrbitalRow n).measurable.comp (measurable_pi_apply n)))
    ?_ hB ?_
  · exact hOV.mono fun a ha => tendsto_huaPickrellFactorialStatistic
      ((tendsto_rowBoundary_of_ovLimit ha).congr (rowBoundary_eq_embedOrbitalRow a)) f hf hzero
  · intro n
    rw [← lintegral_map ((hmeasRow n).pow_const 2)
      (measurable_pi_apply n), huaPickrellBoundaryEquilibrium_mix_marginal s hs n]
    exact hbound n

end ISDE
