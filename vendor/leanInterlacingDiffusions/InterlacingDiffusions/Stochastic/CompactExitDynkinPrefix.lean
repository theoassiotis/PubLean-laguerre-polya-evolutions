module

public import InterlacingDiffusions.Stochastic.CompactExitDynkin
public import InterlacingDiffusions.Analysis.ScalarDiffusionC2Extension
public import InterlacingDiffusions.Analysis.ScalarResolventPrimitive
import Mathlib.Tactic

/-! Actual compact-exit Dynkin identities. A local C² test is extended by the
proved compact segment cutoff, and the original SDE is used only up to exit. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic.ScalarStoppedPrefixSDE

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u x : ℝ} {T : ℝ≥0}
  (S : ScalarStoppedPrefixSDE P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z)) b l u x T)

/-- Continuous tests at every deterministic truncation of the actual exit
are integrable; no condition on a continuation after exit is used. -/
theorem integrable_prefix_test (hT : 0 < T) (hlx : l < x) (hxu : x < u)
    (f : ℝ → ℝ) (hf : Continuous f) (t : ℝ≥0) :
    Integrable (fun ω => f (S.path (min t (scalarInteriorExit S.path l u T ω)) ω)) P := by
  have ha := S.adapted.stoppedProcess S.continuous_path S.exit_isStoppingTime
  have heq : (fun ω => stoppedProcess S.path
      (fun ω => (scalarInteriorExit S.path l u T ω : WithTop ℝ≥0)) t ω) =
      (fun ω => S.path (min t (scalarInteriorExit S.path l u T ω)) ω) := by
    funext ω
    simp only [stoppedProcess, ← WithTop.coe_min, WithTop.untopA, WithTop.untopD_coe]
  have hm : StronglyMeasurable (fun ω => f (S.path (min t (scalarInteriorExit S.path l u T ω)) ω)) := by
    apply hf.comp_stronglyMeasurable
    rw [← heq]
    exact (ha t).mono (ℱ.le t)
  obtain ⟨D,hD⟩ := (isCompact_Icc : IsCompact (Icc l u)).exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hm.aestronglyMeasurable D (Eventually.of_forall fun ω =>
    hD _ (S.prefix_bounds hT hlx hxu ω (min_le_right _ _)))

/-- The actual all-time truncated-exit Dynkin identity, first for globally
bounded C² jets. -/
theorem prefix_dynkin_bounded (C : ℝ≥0)
    (hC : ∀ᵐ ω ∂P, ∀ t, ‖S.noise t ω‖ ≤ (C : ℝ))
    (hT : 0 < T) (hlx : l < x) (hxu : x < u)
    (ha : ∀ z ∈ Icc l u, 0 ≤ a z)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (C₁ C₂ : ℝ≥0)
    (h₁ : ∀ z, ‖deriv f z‖ ≤ (C₁ : ℝ))
    (h₂ : ∀ z, ‖iteratedDeriv 2 f z‖ ≤ (C₂ : ℝ))
    (t : ℝ≥0) (ht : t ≤ T) :
    Integrable (fun ω => f (S.path (min t (scalarInteriorExit S.path l u T ω)) ω)) P ∧
    Integrable (fun ω => ∫ r in Ioc (0 : ℝ) (min t (scalarInteriorExit S.path l u T ω) : ℝ),
      scalarDiffusionGenerator a b f (S.path r.toNNReal ω)) P ∧
    (∫ ω, f (S.path (min t (scalarInteriorExit S.path l u T ω)) ω) ∂P) - f x =
      ∫ ω, (∫ r in Ioc (0 : ℝ) (min t (scalarInteriorExit S.path l u T ω) : ℝ),
        scalarDiffusionGenerator a b f (S.path r.toNNReal ω)) ∂P := by
  obtain ⟨M,hMm,hMc,hM0,hrep⟩ := S.exit_ito_representation C hC hT hlx hxu ha f hf C₁ C₂ h₁ h₂
  let τ := scalarInteriorExit S.path l u T
  obtain ⟨hMi,hmean⟩ := continuous_martingale_closed_exit_prefix_mean ℱ
    (scalarInteriorSensor S.path l u) (scalarInteriorSensor_adapted ℱ S.path l u S.adapted)
    (Eventually.of_forall fun ω => scalarInteriorSensor_continuous S.path l u ω (S.continuous_path ω))
    M hMm hMc T t ht
  change Integrable (fun ω => M (min t (τ ω)) ω) P at hMi
  change (∫ ω, M (min t (τ ω)) ω ∂P) = ∫ ω, M 0 ω ∂P at hmean
  have hmean0 : (∫ ω, M (min t (τ ω)) ω ∂P) = 0 := by
    rw [hmean, integral_congr_ae hM0, MeasureTheory.integral_zero]
  have hfi := S.integrable_prefix_test hT hlx hxu f hf.continuous t
  have heq : (fun ω => ∫ r in Ioc (0 : ℝ) (min t (τ ω) : ℝ),
      scalarDiffusionGenerator a b f (S.path r.toNNReal ω)) =ᵐ[P]
      (fun ω => f (S.path (min t (τ ω)) ω) - f x - M (min t (τ ω)) ω) := by
    filter_upwards [hrep] with ω hh
    have h := hh (min t (τ ω)) (min_le_right _ _)
    simp only [NNReal.coe_min] at h
    linarith only [h]
  have hi := ((hfi.sub (integrable_const (f x))).sub hMi).congr heq.symm
  refine ⟨hfi,hi,?_⟩
  have hs1 := integral_sub (hfi.sub (integrable_const (f x))) hMi
  have hs2 := integral_sub hfi (integrable_const (f x))
  simp only [Pi.sub_apply] at hs1 hs2
  rw [integral_congr_ae heq,hs1,hs2,hmean0]
  simp

/-- Every local C² test, in particular every displacement polynomial, satisfies
the genuine truncated-exit Dynkin identity at all t≤T. -/
theorem prefix_dynkin_local (C : ℝ≥0)
    (hC : ∀ᵐ ω ∂P, ∀ t, ‖S.noise t ω‖ ≤ (C : ℝ))
    (hT : 0 < T) (hlx : l < x) (hxu : x < u)
    (ha : ∀ z ∈ Icc l u, 0 ≤ a z)
    {U : Set ℝ} (hU : IsOpen U) (f : ℝ → ℝ) (hf : ContDiffOn ℝ 2 f U)
    (hseg : Icc l u ⊆ U) (t : ℝ≥0) (ht : t ≤ T) :
    Integrable (fun ω => f (S.path (min t (scalarInteriorExit S.path l u T ω)) ω)) P ∧
    Integrable (fun ω => ∫ r in Ioc (0 : ℝ) (min t (scalarInteriorExit S.path l u T ω) : ℝ),
      scalarDiffusionGenerator a b f (S.path r.toNNReal ω)) P ∧
    (∫ ω, f (S.path (min t (scalarInteriorExit S.path l u T ω)) ω) ∂P) - f x =
      ∫ ω, (∫ r in Ioc (0 : ℝ) (min t (scalarInteriorExit S.path l u T ω) : ℝ),
        scalarDiffusionGenerator a b f (S.path r.toNNReal ω)) ∂P := by
  obtain ⟨g,hgc,_hgs,⟨C₁,C₂,h₁,h₂⟩,hge⟩ :=
    exists_scalar_C2_segment_extension hU hf (hlx.trans hxu).le hseg
  have hm := S.prefix_dynkin_bounded C hC hT hlx hxu ha g hgc C₁ C₂ h₁ h₂ t ht
  have hterm : (fun ω => g (S.path (min t (scalarInteriorExit S.path l u T ω)) ω)) =
      (fun ω => f (S.path (min t (scalarInteriorExit S.path l u T ω)) ω)) := by
    funext ω
    exact (hge _ (S.prefix_bounds hT hlx hxu ω (min_le_right _ _))).self_of_nhds
  have hggen (z : ℝ) (hz : z ∈ Icc l u) :
      scalarDiffusionGenerator a b g z = scalarDiffusionGenerator a b f z := by
    simp only [scalarDiffusionGenerator,(hge z hz).deriv_eq,(hge z hz).deriv.deriv_eq]
  have hint : (fun ω => ∫ r in Ioc (0 : ℝ) (min t (scalarInteriorExit S.path l u T ω) : ℝ),
      scalarDiffusionGenerator a b g (S.path r.toNNReal ω)) =
      (fun ω => ∫ r in Ioc (0 : ℝ) (min t (scalarInteriorExit S.path l u T ω) : ℝ),
      scalarDiffusionGenerator a b f (S.path r.toNNReal ω)) := by
    funext ω
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    exact hggen _ (S.prefix_bounds hT hlx hxu ω
      ((Real.toNNReal_le_iff_le_coe.mpr hr.2).trans (min_le_right _ _)))
  rw [hterm,hint,(hge x ⟨hlx.le,hxu.le⟩).self_of_nhds] at hm
  exact hm

end InterlacingDiffusions.Stochastic.ScalarStoppedPrefixSDE
