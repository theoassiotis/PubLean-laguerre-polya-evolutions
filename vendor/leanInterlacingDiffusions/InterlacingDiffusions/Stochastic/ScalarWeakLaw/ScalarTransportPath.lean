module

public import InterlacingDiffusions.Analysis.ScalarDiffusionInteriorSDE
public import InterlacingDiffusions.Analysis.ScalarDiffusionClock
public import LaguerreEvolution.Internal.ContinuousScalarItoFormula

/-! Canonical Itô transport and path-law transport through the scale inverse. -/

/-! Bounded-continuation refinement of actual stochastic C² transport of a driftless stopped scalar SDE.
The driving integrals, true L² martingales, global auxiliary continuations,
and prefix coefficient identifications are all retained explicitly. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
open InterlacingDiffusions.Stochastic
namespace InterlacingDiffusions.Stochastic.ScalarWeakLaw

/-- Transport an actual driftless scalar stopped SDE by an actual globally
C² bounded-jet test. The deterministic jet identities are required only on
the actual stopped prefix, and are supplied by inverse scale in the application. -/
theorem scalar_stopped_C2_transport_path {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    {σ : ℝ → ℝ} {lz uz xz : ℝ} {T : ℝ≥0}
    (S : ScalarCompactStoppedSDE P B hB ℱ hBa hind σ (fun _ => 0) lz uz xz T)
    (hσc : Continuous σ) (C : ℝ≥0) (hσb : ∀ z, ‖σ z‖ ≤ (C : ℝ))
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g) (C₁ C₂ : ℝ≥0)
    (h₁ : ∀ z, ‖deriv g z‖ ≤ (C₁ : ℝ)) (h₂ : ∀ z, ‖iteratedDeriv 2 g z‖ ≤ (C₂ : ℝ))
    (σx bx : ℝ → ℝ) (l u x : ℝ) (hinit : g xz = x)
    (hclock : ∀ ω, scalarInteriorExit S.path lz uz T ω =
      scalarInteriorExit (fun t ω => g (S.path t ω)) l u T ω)
    (hnoise : ∀ ω t, t ≤ scalarInteriorExit S.path lz uz T ω →
      deriv g (S.path t ω) * σ (S.path t ω) = σx (g (S.path t ω)))
    (hdrift : ∀ ω t, t ≤ scalarInteriorExit S.path lz uz T ω →
      (1 / 2 : ℝ) * (iteratedDeriv 2 g (S.path t ω) * σ (S.path t ω)^2) =
        bx (g (S.path t ω))) :
    ∃ R : ScalarStoppedPrefixSDE P B hB ℱ hBa hind σx bx l u x T,
      R.path = (fun t ω => g (S.path t ω)) ∧
      ∃ D : ℝ≥0, ∀ᵐ ω ∂P, ∀ t, ‖R.noise t ω‖ ≤ (D : ℝ) := by
  let K := fun t ω => σ (S.path t ω)
  have hKa : StronglyAdapted ℱ K := fun t => hσc.comp_stronglyMeasurable (S.adapted t)
  have hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω) :=
    Eventually.of_forall fun ω => hσc.comp (S.continuous_path ω)
  have hKb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ) :=
    Eventually.of_forall fun ω t => hσb (S.path t ω)
  obtain ⟨J, hJa, hJm, hJc, _hJ2, hJH⟩ :=
    exists_global_bounded_ito_terminal hB ℱ hBa hind K hKa hKc C hKb
  have hcanS := continuousLocalIto_bounded_prefix_terminal_agreement (hB := hB) K hKa hKc C hKb
    S.integral S.integral_continuous T S.integral_terminal
  have hcanJ := continuousLocalIto_bounded_prefix_terminal_agreement (hB := hB) K hKa hKc C hKb
    J hJc T (fun t _ => hJH t)
  have hJ0 : J 0 =ᵐ[P] 0 := by
    obtain ⟨H, hH, hJ⟩ := hJH 0
    exact hJ.trans (ito_terminal_cutoff_zero hB.toIsPreBrownianReal ℱ hBa hind K H hH)
  let Y := fun t ω => xz + J t ω
  have hYa : StronglyAdapted ℱ Y := fun t => stronglyMeasurable_const.add (hJa t)
  have hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) :=
    hJc.mono fun _ hj => continuous_const.add hj
  have hYZ : ∀ᵐ ω ∂P, ∀ t, t ≤ scalarInteriorExit S.path lz uz T ω → Y t ω = S.path t ω := by
    filter_upwards [hcanS, hcanJ, S.equation] with ω hs hj he t ht
    have htT := ht.trans (boundedClosedExitTime_le (scalarInteriorSensor S.path lz uz) T ω)
    have hij : J t ω = S.integral t ω := (hj t htT).symm.trans (hs t htT)
    have h := he t ht
    simpa only [Y, hij, integral_zero, add_zero] using h.symm
  have hYI (t : ℝ≥0) : ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand K t ∧
      (fun ω => Y t ω - Y 0 ω - ∫ r in Ioc (0 : ℝ) (t : ℝ), (0 : ℝ)) =ᵐ[P]
        itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H := by
    obtain ⟨H, hH, hJ⟩ := hJH t
    refine ⟨H, hH, ?_⟩
    filter_upwards [hJ0, hJ] with ω h0 ht
    change J 0 ω = 0 at h0
    dsimp only [Y]
    simpa only [integral_zero, h0, add_zero, add_sub_cancel_left, sub_zero] using ht
  obtain ⟨M, hMa, hMm, hMc, hM2, hMH, hF⟩ :=
    scalar_ito_C2_bounded_continuous hB ℱ hBa hind Y (fun _ _ => 0) K hYa hYc
      (Eventually.of_forall fun _ _ _ => intervalIntegrable_const) hKa hKc C hKb hYI g hg C₁ C₂
      (Eventually.of_forall fun _ t => h₁ (Y t _)) (Eventually.of_forall fun _ t => h₂ (Y t _))
  let X := fun t ω => g (S.path t ω)
  let W := fun t ω => deriv g (Y t ω) * K t ω
  let A := fun t ω => (1 / 2 : ℝ) * (iteratedDeriv 2 g (Y t ω) * K t ω^2)
  have hdg : Continuous (deriv g) := by
    simpa only [iteratedDeriv_one] using hg.continuous_iteratedDeriv 1 (by norm_num)
  have hddg : Continuous (iteratedDeriv 2 g) := hg.continuous_iteratedDeriv' 2
  refine ⟨{
    path := X
    noise := W
    drift := A
    integral := M
    adapted := fun t => hg.continuous.comp_stronglyMeasurable (S.adapted t)
    continuous_path := fun ω => hg.continuous.comp (S.continuous_path ω)
    initial := fun ω => by change g (S.path 0 ω) = x; rw [S.initial, hinit]
    noise_adapted := fun t => (hdg.comp_stronglyMeasurable (hYa t)).mul (hKa t)
    noise_continuous := by
      filter_upwards [hYc, hKc] with ω hy hk
      exact (hdg.comp hy).mul hk
    drift_adapted := fun t => stronglyMeasurable_const.mul
      ((hddg.comp_stronglyMeasurable (hYa t)).mul ((hKa t).pow 2))
    drift_continuous := by
      filter_upwards [hYc, hKc] with ω hy hk
      exact continuous_const.mul ((hddg.comp hy).mul (hk.pow 2))
    noise_prefix := ?_
    drift_prefix := ?_
    integral_adapted := hMa
    integral_martingale := hMm
    integral_continuous := hMc
    integral_memLp := hM2
    integral_terminal := hMH
    equation := ?_ }, rfl, C₁*C, ?_⟩
  · filter_upwards [hYZ] with ω he t ht
    have htz : t ≤ scalarInteriorExit S.path lz uz T ω := by rwa [hclock ω]
    change deriv g (Y t ω) * K t ω = σx (g (S.path t ω))
    rw [he t htz]
    exact hnoise ω t htz
  · filter_upwards [hYZ] with ω he t ht
    have htz : t ≤ scalarInteriorExit S.path lz uz T ω := by rwa [hclock ω]
    change (1 / 2 : ℝ) * (iteratedDeriv 2 g (Y t ω) * K t ω^2) = bx (g (S.path t ω))
    rw [he t htz]
    exact hdrift ω t htz
  · filter_upwards [hF, hYZ] with ω hf he t ht
    have htz : t ≤ scalarInteriorExit S.path lz uz T ω := by rwa [hclock ω]
    have h := hf t
    rw [he t htz, he 0 (zero_le.trans htz), S.initial, hinit] at h
    simp only [mul_zero, integral_zero, add_zero] at h
    have hA : (∫ r in Ioc (0 : ℝ) (t : ℝ), A r.toNNReal ω) =
        (1 / 2 : ℝ) * ∫ r in Ioc (0 : ℝ) (t : ℝ),
          iteratedDeriv 2 g (Y r.toNNReal ω) * K r.toNNReal ω^2 := by
      exact integral_const_mul _ _
    change g (S.path t ω) = x + (∫ r in Ioc (0 : ℝ) (t : ℝ), A r.toNNReal ω) + M t ω
    rw [hA]
    linarith only [h]

  · filter_upwards [hKb] with ω hk t
    change ‖deriv g (Y t ω) * K t ω‖ ≤ ((C₁*C : ℝ≥0) : ℝ)
    rw [norm_mul, NNReal.coe_mul]
    exact mul_le_mul (h₁ _) (hk t) (norm_nonneg _) C₁.coe_nonneg

end InterlacingDiffusions.Stochastic.ScalarWeakLaw
