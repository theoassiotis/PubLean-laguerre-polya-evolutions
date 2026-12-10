module

public import InterlacingDiffusions.Stochastic.CompactExitDynkinDiscountResolvent
public import InterlacingDiffusions.Analysis.ScalarDiffusionInteriorFamily
public import InterlacingDiffusions.Stochastic.OneWallClockExhaustionPatch
import Mathlib.Tactic

/-! Actual fixed-compact, increasing-horizon scalar solutions and their
common stopped process. Consistency is proved from exact-(R) uniqueness. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

structure ScalarCompactHorizonFamily {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (a b : ℝ → ℝ) (l u x : ℝ) where
  prefix_data : ∀ n, ScalarStoppedPrefixSDE P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z)) b l u x (scalarInteriorHorizon n)
  noise_cap : ℕ → ℝ≥0
  noise_bound : ∀ n, ∀ᵐ ω ∂P, ∀ t, ‖(prefix_data n).noise t ω‖ ≤ (noise_cap n : ℝ)

/-- Exact (R) constructs the full actual same-domain horizon family. -/
theorem exists_scalar_compact_horizon_family_of_regular
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (A l x u C : ℝ) (hAl : A < l) (hlx : l < x) (hxu : x < u) (huC : u < C)
    (hI : Icc A C ⊆ I) : Nonempty (ScalarCompactHorizonFamily P B hB ℱ hBa hind a b l u x) := by
  have hex (n) := exists_scalar_stopped_diffusion_bounded_of_regular hB ℱ hBa hind hnull R
    A l x u C hAl hlx hxu huC hI (scalarInteriorHorizon n) (scalarInteriorHorizon_pos n)
  choose S D hD using hex
  exact ⟨⟨S,D,hD⟩⟩

private lemma stopped_scalar_paths_eq_on_cap {Ω : Type*} (X Y : ℝ≥0 → Ω → ℝ)
    (l u : ℝ) (T V : ℝ≥0) (hTV : T ≤ V) (ω : Ω)
    (hXc : Continuous (fun t => X t ω))
    (horder : scalarInteriorExit X l u T ω ≤ scalarInteriorExit Y l u V ω)
    (hp : ∀ s ≤ scalarInteriorExit X l u T ω, X s ω = Y s ω)
    (t : ℝ≥0) (ht : t ≤ T) :
    X (min t (scalarInteriorExit X l u T ω)) ω = Y (min t (scalarInteriorExit Y l u V ω)) ω := by
  by_cases hs : t ≤ scalarInteriorExit X l u T ω
  · rw [min_eq_left hs,min_eq_left (hs.trans horder)]
    exact hp t hs
  · have hst : scalarInteriorExit X l u T ω < t := lt_of_not_ge hs
    have htouch := boundedClosedExitTime_touch (scalarInteriorSensor X l u) T ω
      (scalarInteriorSensor_continuous X l u ω hXc) (hst.trans_le ht)
    have hrev : scalarInteriorExit Y l u V ω ≤ scalarInteriorExit X l u T ω := by
      apply csInf_le ⟨0,fun _ _ => bot_le⟩
      refine Or.inl ⟨(boundedClosedExitTime_le (scalarInteriorSensor X l u) T ω).trans hTV,?_⟩
      change scalarInteriorSensor Y l u (scalarInteriorExit X l u T ω) ω ≤ 0
      change min (Y (scalarInteriorExit X l u T ω) ω-l) (u-Y (scalarInteriorExit X l u T ω) ω) ≤ 0
      rw [← hp _ le_rfl]
      exact htouch
    have he := le_antisymm horder hrev
    rw [← he,min_eq_right hst.le]
    exact hp _ le_rfl

namespace ScalarCompactHorizonFamily
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u x : ℝ}
  (F : ScalarCompactHorizonFamily P B hB ℱ hBa hind a b l u x)

def clock (n : ℕ) : Ω → ℝ≥0 :=
  scalarInteriorExit (F.prefix_data n).path l u (scalarInteriorHorizon n)

def stoppedPath (n : ℕ) : ℝ≥0 → Ω → ℝ :=
  fun t ω => (F.prefix_data n).path (min t (F.clock n ω)) ω

def path : ℝ≥0 → Ω → ℝ := ywLifetimePatch F.stoppedPath

def exitTime (ω : Ω) : WithTop ℝ≥0 := ⨆ n, (F.clock n ω : WithTop ℝ≥0)

theorem stoppedPath_adapted (n : ℕ) : StronglyAdapted ℱ (F.stoppedPath n) := by
  have h := (F.prefix_data n).adapted.stoppedProcess (F.prefix_data n).continuous_path (F.prefix_data n).exit_isStoppingTime
  have heq : stoppedProcess (F.prefix_data n).path
      (fun ω => (F.clock n ω : WithTop ℝ≥0)) = F.stoppedPath n := by
    funext t ω
    simp only [stoppedProcess,← WithTop.coe_min,WithTop.untopA,WithTop.untopD_coe]
    rfl
  change StronglyAdapted ℱ (stoppedProcess (F.prefix_data n).path
    (fun ω => (F.clock n ω : WithTop ℝ≥0))) at h
  rwa [heq] at h

theorem stoppedPath_continuous (n : ℕ) (ω : Ω) : Continuous (fun t => F.stoppedPath n t ω) :=
  ((F.prefix_data n).continuous_path ω).comp (continuous_id.min continuous_const)

theorem stoppedPath_initial (n : ℕ) (ω : Ω) : F.stoppedPath n 0 ω = x := by
  change (F.prefix_data n).path (min 0 (F.clock n ω)) ω = x
  rw [min_eq_left (show (0 : ℝ≥0) ≤ F.clock n ω from bot_le),(F.prefix_data n).initial]

theorem path_adapted : StronglyAdapted ℱ F.path :=
  ywLifetimePatch_stronglyAdapted ℱ F.stoppedPath F.stoppedPath_adapted

theorem path_initial (ω : Ω) : F.path 0 ω = x :=
  ywLifetimePatch_const_initial F.stoppedPath (fun _ => x) F.stoppedPath_initial ω

variable {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
  (hlx : l < x) (hxu : x < u) (hI : Icc l u ⊆ I)

include R hlx hxu hI in
theorem nested_consistency (n m : ℕ) (hnm : n ≤ m) :
    ∀ᵐ ω ∂P, F.clock n ω ≤ F.clock m ω ∧
      ∀ t ≤ F.clock n ω, (F.prefix_data n).path t ω = (F.prefix_data m).path t ω :=
  ScalarStoppedPrefixSDE.nested_consistent_of_regular hB ℱ hBa hind R le_rfl hxu hlx le_rfl hI
    (scalarInteriorHorizon_pos n) (scalarInteriorHorizon_pos m) (scalarInteriorHorizon_monotone hnm)
    (F.prefix_data n) (F.prefix_data m) (F.noise_cap n) (F.noise_cap m) (F.noise_bound n) (F.noise_bound m)

include R hlx hxu hI in
theorem stopped_consistency (n m : ℕ) :
    ∀ᵐ ω ∂P, ∀ t ≤ min (scalarInteriorHorizon n) (scalarInteriorHorizon m),
      F.stoppedPath n t ω = F.stoppedPath m t ω := by
  rcases le_total n m with hnm | hmn
  · filter_upwards [F.nested_consistency R hlx hxu hI n m hnm] with ω hc t ht
    exact stopped_scalar_paths_eq_on_cap _ _ l u _ _ (scalarInteriorHorizon_monotone hnm) ω
      ((F.prefix_data n).continuous_path ω) hc.1 hc.2 t (ht.trans (min_le_left _ _))
  · filter_upwards [F.nested_consistency R hlx hxu hI m n hmn] with ω hc t ht
    exact (stopped_scalar_paths_eq_on_cap _ _ l u _ _ (scalarInteriorHorizon_monotone hmn) ω
      ((F.prefix_data m).continuous_path ω) hc.1 hc.2 t (ht.trans (min_le_right _ _))).symm

private theorem horizon_covers : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∀ᶠ n : ℕ in atTop, t < scalarInteriorHorizon n := by
  apply Eventually.of_forall
  intro ω t
  obtain ⟨n,hn⟩ := scalarInteriorHorizon_covers t
  exact eventually_atTop.mpr ⟨n,fun m hm => hn.trans_le (scalarInteriorHorizon_monotone hm)⟩

include R hlx hxu hI in
theorem path_prefix : ∀ᵐ ω ∂P, ∀ n t, t ≤ scalarInteriorHorizon n → F.stoppedPath n t ω = F.path t ω :=
  ywLifetimePatch_prefix_agreement_of_eventual_coverage P (fun n _ => scalarInteriorHorizon n)
    (horizon_covers (P := P)) F.stoppedPath (F.stopped_consistency R hlx hxu hI)

include R hlx hxu hI in
theorem path_continuous : ∀ᵐ ω ∂P, Continuous (fun t => F.path t ω) :=
  ywLifetimePatch_continuous_of_eventual_coverage P (fun n _ => scalarInteriorHorizon n)
    (horizon_covers (P := P)) F.stoppedPath (F.stopped_consistency R hlx hxu hI)
    (fun n => Eventually.of_forall (F.stoppedPath_continuous n))

include R hlx hxu hI in
theorem path_mem_compact : ∀ᵐ ω ∂P, ∀ t, F.path t ω ∈ Icc l u := by
  filter_upwards [F.path_prefix R hlx hxu hI] with ω hp t
  obtain ⟨n,hn⟩ := scalarInteriorHorizon_covers t
  rw [← hp n t hn.le]
  exact (F.prefix_data n).prefix_bounds (scalarInteriorHorizon_pos n) hlx hxu ω (min_le_right _ _)

end ScalarCompactHorizonFamily
end InterlacingDiffusions.Stochastic
