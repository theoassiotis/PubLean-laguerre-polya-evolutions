module

public import InterlacingDiffusions.Stochastic.CompactExitDynkin
public import InterlacingDiffusions.Analysis.ScalarLamperti
public import LaguerreEvolution.Internal.BoundedItoPrefixLocality
public import LaguerreEvolution.Internal.ContinuousBoundedBrownianItoFormula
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
theorem prefix_normalized_ito_bounded (C : ℝ≥0)
    (hC : ∀ᵐ ω ∂P, ∀ t, ‖S.noise t ω‖ ≤ (C : ℝ))
    (hT : 0 < T) (hlx : l < x) (hxu : x < u)
    (ha : ∀ z ∈ Icc l u, 0 ≤ a z)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (C₁ C₂ : ℝ≥0)
    (h₁ : ∀ z, ‖deriv f z‖ ≤ (C₁ : ℝ))
    (h₂ : ∀ z, ‖iteratedDeriv 2 f z‖ ≤ (C₂ : ℝ))
    (hnorm : ∀ z∈Icc l u, deriv f z * Real.sqrt (2*a z)=1) :
      ∀ᵐ ω ∂P, ∀ t, t ≤ scalarInteriorExit S.path l u T ω →
        f (S.path t ω) - f x = B t ω-B 0 ω +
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
  obtain ⟨M,_hMa,_hMm,hMc,_hM2,hMH,hF⟩ := scalar_ito_C2_bounded_finiteVariation_continuous
    hB ℱ hBa hind S.auxiliaryPath S.drift S.noise S.auxiliaryPath_adapted S.auxiliaryPath_continuous
    hd S.noise_adapted S.noise_continuous C hC Z Z hZc hZc hZ0 hZ0 hZa hXI
    f hf C₁ C₂ (Eventually.of_forall fun _ t => h₁ _) (Eventually.of_forall fun _ t => h₂ _)
  have hdf : Continuous (deriv f) := by
    simpa only [iteratedDeriv_one] using hf.continuous_iteratedDeriv 1 (by norm_num)
  have hddf : Continuous (iteratedDeriv 2 f) := hf.continuous_iteratedDeriv' 2
  let W := fun t ω => deriv f (S.auxiliaryPath t ω) * S.noise t ω
  have hWa : StronglyAdapted ℱ W := fun t =>
    (hdf.comp_stronglyMeasurable (S.auxiliaryPath_adapted t)).mul (S.noise_adapted t)
  have hWc : ∀ᵐω ∂P, Continuous (fun t => W t ω) := by
    filter_upwards [S.auxiliaryPath_continuous,S.noise_continuous] with ω hx hk
    exact (hdf.comp hx).mul hk
  have hWb : ∀ᵐω ∂P, ∀t, ‖W t ω‖≤((C₁*C:ℝ≥0):ℝ) := by
    filter_upwards [hC] with ω hc t
    simpa only [W,norm_mul,NNReal.coe_mul] using mul_le_mul (h₁ _) (hc t) (norm_nonneg _) C₁.coe_nonneg
  obtain ⟨N,_hNa,_hNm,hNc,_hN2,hNH,hNF⟩ := brownian_ito_C2_bounded_continuous
    hB ℱ hBa hind (fun z : ℝ => z) (by fun_prop) 1 0 (by intro z; simp) (by intro z; simp [iteratedDeriv_succ])
  let V := fun t ω => deriv (fun z : ℝ => z) (B t ω)
  have hVa : StronglyAdapted ℱ V := by intro t; simpa [V] using (stronglyMeasurable_const : StronglyMeasurable[ℱ t] (fun _ : Ω => (1:ℝ)))
  have hVc : ∀ᵐω ∂P, Continuous (fun t => V t ω) := Eventually.of_forall fun ω => by simp [V]; fun_prop
  have hVb : ∀ᵐω ∂P, ∀t, ‖V t ω‖≤((1:ℝ≥0):ℝ) := Eventually.of_forall fun ω t => by simp [V]
  have hlocal := bounded_ito_versions_prefix_locality_continuous hB.toIsPreBrownianReal ℱ hBa hind
    W V hWa hVa hWc hVc (C₁*C) 1 hWb hVb M N hMc hNc hMH hNH
  filter_upwards [hF,S.auxiliaryPath_prefix,S.auxiliaryPath_zero,
    S.drift_prefix,S.noise_prefix,S.auxiliaryPath_continuous,S.drift_continuous,S.noise_continuous,hlocal,hNF]
    with ω hfω hx h0 hbω hσ hYc hdc hnc hloc hnf t ht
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
  have heq : M t ω=N t ω := hloc (scalarInteriorExit S.path l u T ω) (fun s hs => by
    dsimp [W,V]
    rw [hx s hs,hσ s hs,hnorm _ (S.prefix_bounds hT hlx hxu ω hs)]
    simp) t ht
  have hN := hnf t
  simp only [iteratedDeriv_succ,iteratedDeriv_zero,deriv_id'',deriv_const] at hN
  simp at hN
  linarith only [hfT,hgen,heq,hN]


/-- A genuine local normalized C² test has the original Brownian increment
as its stochastic term on the actual scalar prefix. -/
theorem prefix_normalized_ito_local (C : ℝ≥0)
    (hC : ∀ᵐω ∂P, ∀t, ‖S.noise t ω‖≤(C:ℝ))
    (hT : 0<T) (hlx : l<x) (hxu : x<u)
    (ha : ∀z∈Icc l u,0≤a z)
    {U : Set ℝ} (hU : IsOpen U) (f : ℝ → ℝ) (hf : ContDiffOn ℝ 2 f U)
    (hseg : Icc l u⊆U) (hnorm : ∀z∈Icc l u,deriv f z*Real.sqrt (2*a z)=1) :
    ∀ᵐω ∂P, ∀t, t≤scalarInteriorExit S.path l u T ω →
      f (S.path t ω)-f x=B t ω-B 0 ω+
        ∫r in Ioc (0:ℝ) (t:ℝ), scalarDiffusionGenerator a b f (S.path r.toNNReal ω) := by
  obtain ⟨g,hgc,_hgs,⟨C₁,C₂,h₁,h₂⟩,hge⟩ :=
    exists_scalar_C2_segment_extension hU hf (hlx.trans hxu).le hseg
  have hgnorm : ∀z∈Icc l u,deriv g z*Real.sqrt (2*a z)=1 := by
    intro z hz
    rw [(hge z hz).deriv_eq]
    exact hnorm z hz
  have h := S.prefix_normalized_ito_bounded C hC hT hlx hxu ha g hgc C₁ C₂ h₁ h₂ hgnorm
  filter_upwards [h] with ω hh t ht
  have hterm := (hge _ (S.prefix_bounds hT hlx hxu ω ht)).self_of_nhds
  have hint : (∫r in Ioc (0:ℝ) (t:ℝ),scalarDiffusionGenerator a b g (S.path r.toNNReal ω)) =
      ∫r in Ioc (0:ℝ) (t:ℝ),scalarDiffusionGenerator a b f (S.path r.toNNReal ω) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have hz := S.prefix_bounds hT hlx hxu ω ((Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht)
    simp only [scalarDiffusionGenerator,(hge _ hz).deriv_eq,(hge _ hz).deriv.deriv_eq]
  simpa only [hterm,(hge x ⟨hlx.le,hxu.le⟩).self_of_nhds,hint] using hh t ht

/-- The actual compact-prefix Lamperti identity under exact scalar (R), with
its deterministic bounded transformed drift produced from compact continuity. -/
theorem lamperti_prefix_of_regular (C : ℝ≥0)
    (hC : ∀ᵐω ∂P, ∀t, ‖S.noise t ω‖≤(C:ℝ))
    (hT : 0<T) (hlx : l<x) (hxu : x<u)
    {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I) (hseg : Icc l u⊆I)
    (c : ℝ) (hc : c∈I) :
    (∃ D : ℝ≥0, ∀z∈Icc l u, |scalarDiffusionGenerator a b (scalarLampertiPrimitive a c) z|≤(D:ℝ)) ∧
    ∀ᵐω ∂P, ∀t, t≤scalarInteriorExit S.path l u T ω →
      scalarLampertiPrimitive a c (S.path t ω)-scalarLampertiPrimitive a c x = B t ω-B 0 ω+
        ∫r in Ioc (0:ℝ) (t:ℝ), scalarDiffusionGenerator a b (scalarLampertiPrimitive a c) (S.path r.toNNReal ω) := by
  exact ⟨R.exists_lamperti_generator_bound hc hseg,
    S.prefix_normalized_ito_local C hC hT hlx hxu (fun z hz => (R.positive z (hseg hz)).le)
      R.isOpen _ (R.lampertiPrimitive_contDiffOn hc) hseg
      (fun z hz => R.lampertiPrimitive_normalizes_noise hc (hseg hz))⟩

end InterlacingDiffusions.Stochastic.ScalarStoppedPrefixSDE
