module

public import InterlacingDiffusions.Stochastic.CompactPrefixLamperti
public import InterlacingDiffusions.Stochastic.CompactExitMoments
import Mathlib.Tactic

/-! A globally Borel Lamperti test and genuine bounded-drift increment control
on the actual compact scalar prefix. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic.ScalarStoppedPrefixSDE

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u x : ℝ} {T : ℝ≥0}
  (S : ScalarStoppedPrefixSDE P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z)) b l u x T)

/-- Actual transformed increments differ from original Brownian increments by
at most a deterministic multiple of elapsed time, on the same original exit
prefix. The exported test is globally C², hence globally Borel measurable. -/
theorem exists_lamperti_increment_test (C : ℝ≥0)
    (hC : ∀ᵐω ∂P, ∀t, ‖S.noise t ω‖≤(C:ℝ))
    (hT : 0<T) (hlx : l<x) (hxu : x<u)
    {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I) (hseg : Icc l u⊆I)
    (c : ℝ) (hc : c∈I) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧
      (∀z∈Icc l u,g z=scalarLampertiPrimitive a c z) ∧
      ∃ D : ℝ≥0, ∀ᵐω ∂P, ∀s t : ℝ≥0, s≤t → t≤scalarInteriorExit S.path l u T ω →
        |g (S.path t ω)-g (S.path s ω)-(B t ω-B s ω)|≤(D:ℝ)*((t:ℝ)-(s:ℝ)) := by
  obtain ⟨g,hgc,_hgs,⟨C₁,C₂,h₁,h₂⟩,hge⟩ := exists_scalar_C2_segment_extension
    R.isOpen (R.lampertiPrimitive_contDiffOn hc) (hlx.trans hxu).le hseg
  have hggen (z : ℝ) (hz : z∈Icc l u) :
      scalarDiffusionGenerator a b g z=scalarDiffusionGenerator a b (scalarLampertiPrimitive a c) z := by
    simp only [scalarDiffusionGenerator,(hge z hz).deriv_eq,(hge z hz).deriv.deriv_eq]
  obtain ⟨D,hD⟩ := R.exists_lamperti_generator_bound hc hseg
  have hnorm : ∀z∈Icc l u,deriv g z*Real.sqrt (2*a z)=1 := by
    intro z hz
    rw [(hge z hz).deriv_eq]
    exact R.lampertiPrimitive_normalizes_noise hc (hseg hz)
  have hrep := S.prefix_normalized_ito_bounded C hC hT hlx hxu
    (fun z hz => (R.positive z (hseg hz)).le) g hgc C₁ C₂ h₁ h₂ hnorm
  refine ⟨g,hgc,fun z hz => (hge z hz).self_of_nhds,D,?_⟩
  filter_upwards [hrep] with ω hh s t hst ht
  let H := fun r : ℝ => scalarDiffusionGenerator a b (scalarLampertiPrimitive a c)
    (S.compactStoppedPath r.toNNReal ω)
  have hHc : Continuous H := ((R.lamperti_generator_continuousOn hc).comp_continuous
    (S.compactStoppedPath_continuous ω)
    (fun r => hseg (S.compactStoppedPath_mem hT hlx hxu r ω))).comp continuous_real_toNNReal
  have hHb (r : ℝ) : ‖H r‖≤(D:ℝ) :=
    hD _ (S.compactStoppedPath_mem hT hlx hxu r.toNNReal ω)
  have hi (v : ℝ≥0) (hv : v≤scalarInteriorExit S.path l u T ω) :
      (∫r in Ioc (0:ℝ) (v:ℝ),scalarDiffusionGenerator a b g (S.path r.toNNReal ω)) =
        ∫r in (0:ℝ)..(v:ℝ),H r := by
    rw [intervalIntegral.integral_of_le v.coe_nonneg]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have hrτ := (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans hv
    dsimp [H,compactStoppedPath]
    rw [min_eq_left hrτ]
    exact hggen _ (S.prefix_bounds hT hlx hxu ω hrτ)
  have hs := hh s (hst.trans ht)
  have htt := hh t ht
  rw [hi s (hst.trans ht)] at hs
  rw [hi t ht] at htt
  have heq : g (S.path t ω)-g (S.path s ω)-(B t ω-B s ω) = ∫r in (s:ℝ)..(t:ℝ),H r := by
    rw [← intervalIntegral.integral_interval_sub_left (hHc.intervalIntegrable 0 t) (hHc.intervalIntegrable 0 s)]
    linarith only [hs,htt]
  rw [heq]
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (fun r _ => hHb r) (a := (s:ℝ)) (b := (t:ℝ))
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (show (s:ℝ)≤t from hst))] using hbound

end InterlacingDiffusions.Stochastic.ScalarStoppedPrefixSDE
