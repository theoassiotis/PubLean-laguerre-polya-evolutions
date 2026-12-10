module

public import InterlacingDiffusions.Analysis.ScalarDiffusionStopped

/-! Actual scalar equations on a bounded compact-interior prefix. Original
coefficients are identified on that prefix; the adapted continuous integrands
outside it are explicitly retained as auxiliary continuations. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- An actual scalar diffusion up to its literal bounded interior exit.
The original coefficients need not satisfy an equation after this exit. -/
structure ScalarStoppedPrefixSDE {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (σ b : ℝ → ℝ) (l u x : ℝ) (T : ℝ≥0) where
  path : ℝ≥0 → Ω → ℝ
  noise : ℝ≥0 → Ω → ℝ
  drift : ℝ≥0 → Ω → ℝ
  integral : ℝ≥0 → Ω → ℝ
  adapted : StronglyAdapted ℱ path
  continuous_path : ∀ ω, Continuous (fun t => path t ω)
  initial : ∀ ω, path 0 ω = x
  noise_adapted : StronglyAdapted ℱ noise
  noise_continuous : ∀ᵐ ω ∂P, Continuous (fun t => noise t ω)
  drift_adapted : StronglyAdapted ℱ drift
  drift_continuous : ∀ᵐ ω ∂P, Continuous (fun t => drift t ω)
  noise_prefix : ∀ᵐ ω ∂P, ∀ t, t ≤ scalarInteriorExit path l u T ω →
    noise t ω = σ (path t ω)
  drift_prefix : ∀ᵐ ω ∂P, ∀ t, t ≤ scalarInteriorExit path l u T ω →
    drift t ω = b (path t ω)
  integral_adapted : StronglyAdapted ℱ integral
  integral_martingale : Martingale integral ℱ P
  integral_continuous : ∀ᵐ ω ∂P, Continuous (fun t => integral t ω)
  integral_memLp : ∀ t, MemLp (integral t) 2 P
  integral_terminal : ∀ t, ∃ H : predictableL2Closure ℱ P,
    (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand noise t ∧
      integral t =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H
  equation : ∀ᵐ ω ∂P, ∀ t, t ≤ scalarInteriorExit path l u T ω →
    path t ω = x + (∫ r in Ioc (0 : ℝ) (t : ℝ), drift r.toNNReal ω) + integral t ω

namespace ScalarStoppedPrefixSDE
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {l u x : ℝ} {T : ℝ≥0}

theorem original_equation (S : ScalarStoppedPrefixSDE P B hB ℱ hBa hind σ b l u x T) :
    ∀ᵐ ω ∂P, ∀ t, t ≤ scalarInteriorExit S.path l u T ω →
      S.path t ω = x + (∫ r in Ioc (0 : ℝ) (t : ℝ), b (S.path r.toNNReal ω)) + S.integral t ω := by
  filter_upwards [S.equation, S.drift_prefix] with ω he hd t ht
  rw [he t ht]
  congr 2
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  exact hd r.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht)

theorem exit_isStoppingTime (S : ScalarStoppedPrefixSDE P B hB ℱ hBa hind σ b l u x T) :
    IsStoppingTime ℱ (fun ω => (scalarInteriorExit S.path l u T ω : WithTop ℝ≥0)) :=
  scalarInteriorExit_isStoppingTime ℱ S.path l u T S.adapted S.continuous_path

theorem exit_pos (S : ScalarStoppedPrefixSDE P B hB ℱ hBa hind σ b l u x T)
    (hT : 0 < T) (hlx : l < x) (hxu : x < u) (ω : Ω) :
    0 < scalarInteriorExit S.path l u T ω :=
  scalarInteriorExit_pos S.path l u T ω (S.continuous_path ω) hT
    (by rw [S.initial]; exact hlx) (by rw [S.initial]; exact hxu)

theorem prefix_bounds (S : ScalarStoppedPrefixSDE P B hB ℱ hBa hind σ b l u x T)
    (hT : 0 < T) (hlx : l < x) (hxu : x < u) (ω : Ω) {t : ℝ≥0}
    (ht : t ≤ scalarInteriorExit S.path l u T ω) : S.path t ω ∈ Icc l u :=
  scalarInteriorExit_bounds S.path l u T ω (S.continuous_path ω) hT
    (by rw [S.initial]; exact hlx) (by rw [S.initial]; exact hxu) ht

/-- Actual killed marginal, observed strictly before the artificial cap T. -/
def killedLaw (S : ScalarStoppedPrefixSDE P B hB ℱ hBa hind σ b l u x T)
    (t : ℝ≥0) : Measure ℝ :=
  Measure.map (S.path t) (P.restrict {ω | t < scalarInteriorExit S.path l u T ω})

theorem killedLaw_mass (S : ScalarStoppedPrefixSDE P B hB ℱ hBa hind σ b l u x T)
    (t : ℝ≥0) :
    S.killedLaw t univ = P {ω | t < scalarInteriorExit S.path l u T ω} := by
  rw [killedLaw, Measure.map_apply ((S.adapted t).mono (ℱ.le t)).measurable MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ]

theorem killedLaw_mass_le_one (S : ScalarStoppedPrefixSDE P B hB ℱ hBa hind σ b l u x T)
    (t : ℝ≥0) : S.killedLaw t univ ≤ 1 := by
  rw [S.killedLaw_mass t]
  exact prob_le_one

end ScalarStoppedPrefixSDE
end InterlacingDiffusions.Stochastic
