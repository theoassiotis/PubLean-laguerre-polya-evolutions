module

public import InterlacingDiffusions.Stochastic.CompactExitDynkinData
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

/-- Bounded global test jets on the genuine auxiliary semimartingale give an
actual martingale representation of the original test up to physical exit. -/
theorem exit_ito_representation (C : ℝ≥0)
    (hC : ∀ᵐ ω ∂P, ∀ t, ‖S.noise t ω‖ ≤ (C : ℝ))
    (hT : 0 < T) (hlx : l < x) (hxu : x < u)
    (ha : ∀ z ∈ Icc l u, 0 ≤ a z)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (C₁ C₂ : ℝ≥0)
    (h₁ : ∀ z, ‖deriv f z‖ ≤ (C₁ : ℝ))
    (h₂ : ∀ z, ‖iteratedDeriv 2 f z‖ ≤ (C₂ : ℝ)) :
    ∃ M : ℝ≥0 → Ω → ℝ, Martingale M ℱ P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => M t ω)) ∧
      M 0 =ᵐ[P] (fun _ => 0) ∧
      ∀ᵐ ω ∂P, ∀ t, t ≤ scalarInteriorExit S.path l u T ω →
        f (S.path t ω) - f x = M t ω +
          (∫ r in Ioc (0 : ℝ) (t : ℝ), scalarDiffusionGenerator a b f (S.path r.toNNReal ω)) := by
  have hd : ∀ᵐ ω ∂P, ∀ s t,
      IntervalIntegrable (fun r : ℝ => S.drift r.toNNReal ω) volume s t :=
    S.drift_continuous.mono fun ω hc s t => (hc.comp continuous_real_toNNReal).intervalIntegrable s t
  let Z : Ω → StieltjesFunction ℝ≥0 := fun _ => 0
  have hZc : ∀ᵐ ω ∂P, Continuous (Z ω) := Eventually.of_forall fun _ => continuous_const
  have hZ0 : ∀ᵐ ω ∂P, Z ω 0 = 0 := Eventually.of_forall fun _ => rfl
  have hZa : StronglyAdapted ℱ (fun t ω => Z ω t - Z ω t) := by
    intro t
    simp only [sub_self]
    exact stronglyMeasurable_const
  have hXI (t : ℝ≥0) : ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand S.noise t ∧
      (fun ω => S.auxiliaryPath t ω - S.auxiliaryPath 0 ω -
        (∫ r in Ioc (0 : ℝ) (t : ℝ), S.drift r.toNNReal ω) - (Z ω t-Z ω t)) =ᵐ[P]
        itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H := by
    simpa only [sub_self,sub_zero] using S.auxiliaryPath_terminal t
  obtain ⟨M,_hMa,hMm,hMc,_hM2,_hMH,hF⟩ := scalar_ito_C2_bounded_finiteVariation_continuous
    hB ℱ hBa hind S.auxiliaryPath S.drift S.noise S.auxiliaryPath_adapted S.auxiliaryPath_continuous
    hd S.noise_adapted S.noise_continuous C hC Z Z hZc hZc hZ0 hZ0 hZa hXI
    f hf C₁ C₂ (Eventually.of_forall fun _ t => h₁ _) (Eventually.of_forall fun _ t => h₂ _)
  have hM0 : M 0 =ᵐ[P] (fun _ => 0) := by
    filter_upwards [hF] with ω hfω
    have h := hfω 0
    simpa [NNReal.coe_zero] using h.symm
  refine ⟨M,hMm,hMc,hM0,?_⟩
  have hdf : Continuous (deriv f) := by
    simpa only [iteratedDeriv_one] using hf.continuous_iteratedDeriv 1 (by norm_num)
  have hddf : Continuous (iteratedDeriv 2 f) := hf.continuous_iteratedDeriv' 2
  filter_upwards [hF,S.auxiliaryPath_prefix,S.auxiliaryPath_zero,
    S.drift_prefix,S.noise_prefix,S.auxiliaryPath_continuous,S.drift_continuous,S.noise_continuous]
    with ω hfω hx h0 hbω hσ hYc hdc hnc t ht
  have hD : IntegrableOn (fun r : ℝ => deriv f (S.auxiliaryPath r.toNNReal ω) * S.drift r.toNNReal ω)
      (Ioc 0 (t : ℝ)) volume :=
    (((hdf.comp hYc).mul hdc).comp continuous_real_toNNReal).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hQ : IntegrableOn (fun r : ℝ => iteratedDeriv 2 f (S.auxiliaryPath r.toNNReal ω) * S.noise r.toNNReal ω^2)
      (Ioc 0 (t : ℝ)) volume :=
    (((hddf.comp hYc).mul (hnc.pow 2)).comp continuous_real_toNNReal).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hgen : (∫ r in Ioc (0 : ℝ) (t : ℝ), scalarDiffusionGenerator a b f (S.path r.toNNReal ω)) =
      (∫ r in Ioc (0 : ℝ) (t : ℝ), deriv f (S.auxiliaryPath r.toNNReal ω) * S.drift r.toNNReal ω) +
      (1 / 2 : ℝ) * ∫ r in Ioc (0 : ℝ) (t : ℝ),
        iteratedDeriv 2 f (S.auxiliaryPath r.toNNReal ω) * S.noise r.toNNReal ω^2 := by
    rw [← integral_const_mul,← integral_add hD (hQ.const_mul (1 / 2 : ℝ))]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    dsimp only
    have hrs : r.toNNReal ≤ scalarInteriorExit S.path l u T ω :=
      (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht
    have hap := ha _ (S.prefix_bounds hT hlx hxu ω hrs)
    rw [hx _ hrs,hbω _ hrs,hσ _ hrs,Real.sq_sqrt (mul_nonneg (by norm_num) hap)]
    have htwo : iteratedDeriv 2 f = deriv (deriv f) := by
      rw [show (2 : ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one]
    rw [htwo,scalarDiffusionGenerator]
    ring
  have hfT := hfω t
  rw [hx t ht,h0] at hfT
  have hz : (∫ s in Icc (0 : ℝ≥0) t, deriv f (S.auxiliaryPath s ω) ∂(Z ω).measure) = 0 := by
    simp [Z]
  rw [hz,sub_self,add_zero] at hfT
  linarith only [hfT,hgen]

/-- Dynkin's formula with actual terminal and occupation integrability, for
bounded global test jets. The continuation cap is an internal producer datum. -/
theorem exit_dynkin_bounded (C : ℝ≥0)
    (hC : ∀ᵐ ω ∂P, ∀ t, ‖S.noise t ω‖ ≤ (C : ℝ))
    (hT : 0 < T) (hlx : l < x) (hxu : x < u)
    (ha : ∀ z ∈ Icc l u, 0 ≤ a z)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (C₁ C₂ : ℝ≥0)
    (h₁ : ∀ z, ‖deriv f z‖ ≤ (C₁ : ℝ))
    (h₂ : ∀ z, ‖iteratedDeriv 2 f z‖ ≤ (C₂ : ℝ)) :
    Integrable (fun ω => f (S.path (scalarInteriorExit S.path l u T ω) ω)) P ∧
      Integrable (fun ω => ∫ r in Ioc (0 : ℝ) (scalarInteriorExit S.path l u T ω : ℝ),
        scalarDiffusionGenerator a b f (S.path r.toNNReal ω)) P ∧
      (∫ ω, f (S.path (scalarInteriorExit S.path l u T ω) ω) ∂P) - f x =
        ∫ ω, (∫ r in Ioc (0 : ℝ) (scalarInteriorExit S.path l u T ω : ℝ),
          scalarDiffusionGenerator a b f (S.path r.toNNReal ω)) ∂P := by
  obtain ⟨M,hMm,hMc,hM0,hrep⟩ := S.exit_ito_representation C hC hT hlx hxu ha f hf C₁ C₂ h₁ h₂
  let τ := scalarInteriorExit S.path l u T
  obtain ⟨hMi,_,hmean⟩ := continuous_martingale_bounded_stopping_mean ℱ M hMm hMc τ
    S.exit_isStoppingTime T (boundedClosedExitTime_le (scalarInteriorSensor S.path l u) T)
  have hmean0 : (∫ ω, M (τ ω) ω ∂P) = 0 := by
    rw [hmean,integral_congr_ae hM0,MeasureTheory.integral_zero]
  have hfi := S.integrable_exit_test hT hlx hxu f hf.continuous
  change Integrable (fun ω => f (S.path (τ ω) ω)) P at hfi
  have heq : (fun ω => ∫ r in Ioc (0 : ℝ) (τ ω : ℝ), scalarDiffusionGenerator a b f (S.path r.toNNReal ω)) =ᵐ[P]
      (fun ω => f (S.path (τ ω) ω) - f x - M (τ ω) ω) := by
    filter_upwards [hrep] with ω hh
    linarith only [hh (τ ω) le_rfl]
  have hi := ((hfi.sub (integrable_const (f x))).sub hMi).congr heq.symm
  refine ⟨hfi,hi,?_⟩
  have hs1 := integral_sub (hfi.sub (integrable_const (f x))) hMi
  have hs2 := integral_sub hfi (integrable_const (f x))
  simp only [Pi.sub_apply] at hs1 hs2
  rw [integral_congr_ae heq,hs1,hs2,hmean0]
  simp [τ]

/-- Actual terminal and generator-occupation integrability together with the
compact-exit Dynkin expectation identity. -/
def ExitDynkinIdentity (f : ℝ → ℝ) : Prop :=
  Integrable (fun ω => f (S.path (scalarInteriorExit S.path l u T ω) ω)) P ∧
    Integrable (fun ω => ∫ r in Ioc (0 : ℝ) (scalarInteriorExit S.path l u T ω : ℝ),
      scalarDiffusionGenerator a b f (S.path r.toNNReal ω)) P ∧
    (∫ ω, f (S.path (scalarInteriorExit S.path l u T ω) ω) ∂P) - f x =
      ∫ ω, (∫ r in Ioc (0 : ℝ) (scalarInteriorExit S.path l u T ω : ℝ),
        scalarDiffusionGenerator a b f (S.path r.toNNReal ω)) ∂P

/-- Source-local C² tests satisfy Dynkin at the genuine compact exit. The
actual global compact test extension and its derivative bounds are constructed. -/
theorem exit_dynkin_local (C : ℝ≥0)
    (hC : ∀ᵐ ω ∂P, ∀ t, ‖S.noise t ω‖ ≤ (C : ℝ))
    (hT : 0 < T) (hlx : l < x) (hxu : x < u)
    (ha : ∀ z ∈ Icc l u, 0 ≤ a z)
    {U : Set ℝ} (hU : IsOpen U) (f : ℝ → ℝ) (hf : ContDiffOn ℝ 2 f U)
    (hseg : Icc l u ⊆ U) : S.ExitDynkinIdentity f := by
  obtain ⟨g,hgc,_hgs,⟨C₁,C₂,h₁,h₂⟩,hge⟩ :=
    exists_scalar_C2_segment_extension hU hf (hlx.trans hxu).le hseg
  have hm := S.exit_dynkin_bounded C hC hT hlx hxu ha g hgc C₁ C₂ h₁ h₂
  have hterm : (fun ω => g (S.path (scalarInteriorExit S.path l u T ω) ω)) =
      (fun ω => f (S.path (scalarInteriorExit S.path l u T ω) ω)) := by
    funext ω
    exact (hge _ (S.prefix_bounds hT hlx hxu ω le_rfl)).self_of_nhds
  have hggen (z : ℝ) (hz : z ∈ Icc l u) :
      scalarDiffusionGenerator a b g z = scalarDiffusionGenerator a b f z := by
    simp only [scalarDiffusionGenerator,(hge z hz).deriv_eq,(hge z hz).deriv.deriv_eq]
  have hint : (fun ω => ∫ r in Ioc (0 : ℝ) (scalarInteriorExit S.path l u T ω : ℝ),
      scalarDiffusionGenerator a b g (S.path r.toNNReal ω)) =
      (fun ω => ∫ r in Ioc (0 : ℝ) (scalarInteriorExit S.path l u T ω : ℝ),
      scalarDiffusionGenerator a b f (S.path r.toNNReal ω)) := by
    funext ω
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    exact hggen _ (S.prefix_bounds hT hlx hxu ω
      (Real.toNNReal_le_iff_le_coe.mpr hr.2))
  rw [hterm,hint,(hge x ⟨hlx.le,hxu.le⟩).self_of_nhds] at hm
  exact hm

end InterlacingDiffusions.Stochastic.ScalarStoppedPrefixSDE
