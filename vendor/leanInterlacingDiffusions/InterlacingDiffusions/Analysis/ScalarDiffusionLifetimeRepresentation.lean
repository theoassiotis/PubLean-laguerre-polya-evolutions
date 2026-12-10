module

public import InterlacingDiffusions.Analysis.ScalarDiffusionLifetimeTest

/-! A genuine common continuous Brownian martingale represents a bounded
cutoff test of the actual scalar interior path, at every time before lifetime.
State-noise and generator cutoffs are explicit test data agreeing on I; no
endpoint convergence is assumed to construct the martingale or its locality. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic.ScalarInteriorFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {x : ℝ} {E : ScalarInteriorExhaustion I x}
  (F : ScalarInteriorFamily P B hB ℱ hBa hind a b E)

theorem exists_lifetime_test_representation (R : ScalarDiffusionRegularOn a b I)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (C₁ C₂ : ℝ≥0)
    (h₁ : ∀ z, ‖deriv f z‖ ≤ (C₁ : ℝ))
    (h₂ : ∀ z, ‖iteratedDeriv 2 f z‖ ≤ (C₂ : ℝ))
    (H G : ℝ → ℝ) (hH : Continuous H) (hG : Continuous G) (CH CG : ℝ≥0)
    (hHb : ∀ y, ‖H y‖ ≤ (CH : ℝ)) (hGb : ∀ y, ‖G y‖ ≤ (CG : ℝ))
    (hHe : ∀ y ∈ I, H y=deriv f y * Real.sqrt (2*a y))
    (hGe : ∀ y ∈ I, G y=scalarDiffusionGenerator a b f y) (T : ℝ≥0) :
    ∃ M : ℝ≥0 → Ω → ℝ, StronglyAdapted ℱ M ∧ Martingale M ℱ P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => M t ω)) ∧ (∀ t, MemLp (M t) 2 P) ∧
      (∀ t, t ≤ T → ∃ Q : predictableL2Closure ℱ P,
        (Q.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
          horizonIntegrand (scalarLifetimeCutoff F.lifetime F.path H) t ∧
        M t =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind Q) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T → (t : WithTop ℝ≥0) < F.lifetime ω →
        f (F.path t ω) = f x +
          (∫ r in Ioc (0 : ℝ) (t : ℝ),scalarLifetimeCutoff F.lifetime F.path G r.toNNReal ω) + M t ω := by
  have hn (n : ℕ) := (F.prefix_data n).exit_ito_representation_with_terminal
    (F.noise_cap n) (F.noise_bound n) (scalarInteriorHorizon_pos n)
    (E.lower_initial n) (E.upper_initial n)
    (fun y hy => (R.positive y (E.inside n hy)).le) f hf C₁ C₂ h₁ h₂
  choose N hNm hNc hN0 hNH hNr using hn
  obtain ⟨M,hMa,hMm,hMc,hM2,hMH⟩ := F.exists_lifetimeCutoff_ito H hH CH hHb T
  let K := scalarLifetimeCutoff F.lifetime F.path H
  let L := fun n t ω => deriv f ((F.prefix_data n).auxiliaryPath t ω)*(F.prefix_data n).noise t ω
  have hdf : Continuous (deriv f) := by
    simpa only [iteratedDeriv_one] using hf.continuous_iteratedDeriv 1 (by norm_num)
  have hLa (n) : StronglyAdapted ℱ (L n) := fun t =>
    (hdf.comp_stronglyMeasurable ((F.prefix_data n).auxiliaryPath_adapted t)).mul
      ((F.prefix_data n).noise_adapted t)
  have hLc (n) : ∀ᵐ ω ∂P, Continuous (fun t => L n t ω) := by
    filter_upwards [(F.prefix_data n).auxiliaryPath_continuous,(F.prefix_data n).noise_continuous] with ω ha hn
    exact (hdf.comp ha).mul hn
  have hLb (n) : ∀ᵐ ω ∂P, ∀ t, ‖L n t ω‖ ≤ ((C₁*F.noise_cap n : ℝ≥0) : ℝ) := by
    filter_upwards [F.noise_bound n] with ω hb t
    exact (norm_mul_le _ _).trans (mul_le_mul (h₁ _) (hb t) (norm_nonneg _) C₁.coe_nonneg)
  have hloc (n) := scalar_aeContinuous_versions_prefix_locality_on_horizon
    hB.toIsPreBrownianReal ℱ hBa hind K (L n)
    (F.lifetimeCutoff_adapted H hH) (hLa n) (F.lifetimeCutoff_product_ae_continuousAt H hH)
    (((Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := P)).ae
      (hLc n)).mono (fun z hz => hz.continuousAt))
    CH (C₁*F.noise_cap n) (Eventually.of_forall (F.lifetimeCutoff_bound H CH hHb)) (hLb n)
    M (N n) hMc (hNc n) T hMH (fun t _ => hNH n t)
  refine ⟨M,hMa,hMm,hMc,hM2,hMH,?_⟩
  filter_upwards [ae_all_iff.mpr hloc,ae_all_iff.mpr hNr,F.path_prefix,
    ae_all_iff.mpr (fun n => (F.prefix_data n).auxiliaryPath_prefix),
    ae_all_iff.mpr (fun n => (F.prefix_data n).noise_prefix)] with ω hl hr hp ha hn t ht htL
  obtain ⟨n,htn⟩ := (F.clock_lt_lifetime_coverage ω t).mp htL
  have hstate (s : ℝ≥0) (hs : s ≤ t) : (F.prefix_data n).path s ω ∈ I :=
    E.inside n ((F.prefix_data n).prefix_bounds (scalarInteriorHorizon_pos n)
      (E.lower_initial n) (E.upper_initial n) ω (hs.trans htn.le))
  have hbefore (s : ℝ≥0) (hs : s ≤ t) : (s : WithTop ℝ≥0) < F.lifetime ω :=
    (WithTop.coe_le_coe.mpr hs).trans_lt htL
  have hsame : ∀ s ≤ t,K s ω=L n s ω := by
    intro s hs
    dsimp only [K,L,scalarLifetimeCutoff]
    rw [ite_eq_left (hbefore s hs),ha n s (hs.trans htn.le),hn n s (hs.trans htn.le),
      hp n s (hs.trans htn.le),hHe _ (hstate s hs)]
  have hm : M t ω=N n t ω := hl n t ht hsame t le_rfl
  have hg : (∫ r in Ioc (0 : ℝ) (t : ℝ),scalarLifetimeCutoff F.lifetime F.path G r.toNNReal ω) =
      ∫ r in Ioc (0 : ℝ) (t : ℝ),scalarDiffusionGenerator a b f ((F.prefix_data n).path r.toNNReal ω) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have hrs : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hr.2
    dsimp only [scalarLifetimeCutoff]
    rw [ite_eq_left (hbefore _ hrs),hp n _ (hrs.trans htn.le),hGe _ (hstate _ hrs)]
  have hh := hr n t htn.le
  rw [hp n t htn.le,hg,hm]
  linarith only [hh]

end InterlacingDiffusions.Stochastic.ScalarInteriorFamily
