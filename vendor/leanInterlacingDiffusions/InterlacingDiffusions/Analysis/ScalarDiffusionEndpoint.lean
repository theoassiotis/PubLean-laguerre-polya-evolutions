module

public import InterlacingDiffusions.Analysis.ScalarDiffusionNonoscillation
public import InterlacingDiffusions.Analysis.ScalarDiffusionCompactEscape
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Compactness.Compact

/-! Actual extended-real limits at finite maximal interior lifetime. No
accessibility, Feller endpoint classification, or boundary condition is assumed. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace InterlacingDiffusions

theorem exists_ereal_limit_of_interior_nonoscillation
    {ι : Type*} {l : Filter ι} [NeBot l] (X : ι → ℝ) (I : Set ℝ)
    (hord : OrdConnected I) (hI : ∀ᶠ t in l,X t ∈ I)
    (hno : ∀ p q : ℝ,p<q → Icc p q ⊆ I →
      (∀ᶠ t in l,X t<q) ∨ (∀ᶠ t in l,p<X t)) :
    ∃ z : EReal,Tendsto (fun t => (X t : EReal)) l (𝓝 z) := by
  let Z := fun t => (X t : EReal)
  have huniq {z w : EReal} (hz : MapClusterPt z l Z) (hw : MapClusterPt w l Z) : z=w := by
    suffices hn : ¬ z<w by
      by_contra hne
      have hwz : w<z := lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hne)
      obtain ⟨p,hwp,hpz⟩ := EReal.exists_between_coe_real hwz
      obtain ⟨q,hpq,hqz⟩ := EReal.exists_between_coe_real hpz
      have hlow : ∃ᶠ t in l,X t<p := by
        simpa only [Z,EReal.coe_lt_coe_iff] using hw.frequently (isOpen_Iio.mem_nhds hwp)
      have hupp : ∃ᶠ t in l,q<X t := by
        simpa only [Z,EReal.coe_lt_coe_iff] using hz.frequently (isOpen_Ioi.mem_nhds hqz)
      obtain ⟨i,hi,hii⟩ := (hlow.and_eventually hI).exists
      obtain ⟨j,hj,hji⟩ := (hupp.and_eventually hI).exists
      have hseg : Icc p q ⊆ I := (Icc_subset_Icc hi.le hj.le).trans (hord.out hii hji)
      rcases hno p q (EReal.coe_lt_coe_iff.mp hpq) hseg with h | h
      · exact (hupp.and_eventually h).exists.elim fun _ ht => (not_lt_of_ge ht.2.le) ht.1
      · exact (hlow.and_eventually h).exists.elim fun _ ht => (not_lt_of_ge ht.1.le) ht.2
    intro hzw
    obtain ⟨p,hzp,hpw⟩ := EReal.exists_between_coe_real hzw
    obtain ⟨q,hpq,hqw⟩ := EReal.exists_between_coe_real hpw
    have hlow : ∃ᶠ t in l,X t<p := by
      simpa only [Z,EReal.coe_lt_coe_iff] using hz.frequently (isOpen_Iio.mem_nhds hzp)
    have hupp : ∃ᶠ t in l,q<X t := by
      simpa only [Z,EReal.coe_lt_coe_iff] using hw.frequently (isOpen_Ioi.mem_nhds hqw)
    obtain ⟨i,hi,hii⟩ := (hlow.and_eventually hI).exists
    obtain ⟨j,hj,hji⟩ := (hupp.and_eventually hI).exists
    have hseg : Icc p q ⊆ I := (Icc_subset_Icc hi.le hj.le).trans (hord.out hii hji)
    rcases hno p q (EReal.coe_lt_coe_iff.mp hpq) hseg with h | h
    · exact (hupp.and_eventually h).exists.elim fun _ ht => (not_lt_of_ge ht.2.le) ht.1
    · exact (hlow.and_eventually h).exists.elim fun _ ht => (not_lt_of_ge ht.1.le) ht.2
  obtain ⟨z,hz⟩ := exists_clusterPt_of_compactSpace (Filter.map Z l)
  exact ⟨z,tendsto_nhds_of_unique_mapClusterPt fun w hw => huniq hw hz⟩

end InterlacingDiffusions

namespace InterlacingDiffusions.Stochastic.ScalarInteriorFamily
open LaguerreGeneral.Internal
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {x : ℝ} {E : ScalarInteriorExhaustion I x}
  (F : ScalarInteriorFamily P B hB ℱ hBa hind a b E)

/-- Every finite compact-prefix clock is strictly before the actual maximal
interior lifetime. A later strictly larger interval leaves a positive margin
at this clock, and its deterministic horizon is also strictly larger. -/
theorem clock_strict_lt_lifetime : ∀ᵐ ω ∂P, ∀ n,
    (F.clock n ω : WithTop ℝ≥0) < F.lifetime ω := by
  filter_upwards [F.consistency_event] with ω hc n
  obtain ⟨N,hN⟩ := E.eventually_contains_compact isCompact_Icc (E.inside n)
  let m := max N (n+1)
  have hnm : n<m := (Nat.lt_succ_self n).trans_le (le_max_right _ _)
  have hclock : F.clock n ω ≤ F.clock m ω := (hc n m hnm.le).1
  have hH : scalarInteriorHorizon n < scalarInteriorHorizon m := by
    change (n : ℝ≥0)+1<(m : ℝ≥0)+1
    simpa only [add_comm] using add_lt_add_right (Nat.cast_lt.mpr hnm : (n : ℝ≥0)<m) (1 : ℝ≥0)
  have hcT : F.clock n ω < scalarInteriorHorizon m :=
    (boundedClosedExitTime_le _ _ ω).trans_lt hH
  have hstrict : F.clock n ω < F.clock m ω := by
    by_contra hnlt
    have he : F.clock m ω=F.clock n ω := le_antisymm (le_of_not_gt hnlt) hclock
    have ht := boundedClosedExitTime_touch
      (scalarInteriorSensor (F.prefix_data m).path (E.lower m) (E.upper m))
      (scalarInteriorHorizon m) ω
      (scalarInteriorSensor_continuous _ _ _ ω ((F.prefix_data m).continuous_path ω))
      (show F.clock m ω<scalarInteriorHorizon m by rw [he];exact hcT)
    have hsmall := (F.prefix_data n).prefix_bounds (scalarInteriorHorizon_pos n)
      (E.lower_initial n) (E.upper_initial n) ω (t := F.clock n ω) le_rfl
    have hi := hN m (le_max_left _ _) hsmall
    have hp := (hc n m hnm.le).2 (F.clock n ω) le_rfl
    change min ((F.prefix_data m).path (F.clock m ω) ω-E.lower m)
      (E.upper m-(F.prefix_data m).path (F.clock m ω) ω) ≤ 0 at ht
    rw [he,←hp] at ht
    exact (not_le_of_gt (lt_min (sub_pos.mpr hi.1) (sub_pos.mpr hi.2))) ht
  exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hstrict)
    (le_iSup (fun k => (F.clock k ω : WithTop ℝ≥0)) m)

theorem clock_tendsto_finite_lifetime : ∀ᵐ ω ∂P, ∀ L : ℝ≥0,
    F.lifetime ω=(L : WithTop ℝ≥0) →
      Tendsto (fun n => F.clock n ω) atTop (𝓝[<] L) := by
  filter_upwards [F.consistency_event,F.clock_strict_lt_lifetime] with ω hc hs L hL
  have hmono : Monotone (fun n => F.clock n ω) := fun n m hnm => (hc n m hnm).1
  have hle (n) : F.clock n ω ≤ L := WithTop.coe_le_coe.mp
    ((le_iSup (fun k => (F.clock k ω : WithTop ℝ≥0)) n).trans_eq hL)
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · apply tendsto_order.mpr
    constructor
    · intro r hr
      obtain ⟨n,hn⟩ := (F.clock_lt_lifetime_coverage ω r).mp (by rw [hL];exact WithTop.coe_lt_coe.mpr hr)
      exact eventually_atTop.mpr ⟨n,fun m hnm => hn.trans_le (hmono hnm)⟩
    · intro r hr
      exact Eventually.of_forall fun n => (hle n).trans_lt hr
  · apply Eventually.of_forall
    intro n
    change F.clock n ω<L
    exact WithTop.coe_lt_coe.mp (show (F.clock n ω : WithTop ℝ≥0)<(L : WithTop ℝ≥0) from by rw [←hL];exact hs n)

/-- Genuine convergence in the extended real line at each finite actual
interior lifetime, derived from actual stochastic nonoscillation. -/
theorem exists_finite_lifetime_ereal_limit
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (R : ScalarDiffusionRegularOn a b I) :
    ∀ᵐ ω ∂P, ∀ L : ℝ≥0,F.lifetime ω=(L : WithTop ℝ≥0) →
      ∃ z : EReal,Tendsto (fun t => (F.path t ω : EReal)) (𝓝[<] L) (𝓝 z) := by
  filter_upwards [F.finite_lifetime_nonoscillation hnull R,F.path_mem_before_lifetime]
    with ω hn hi L hL
  have hLpos : 0<L := WithTop.coe_lt_coe.mp (by
    simpa only [hL,WithTop.coe_zero] using F.lifetime_pos ω)
  letI : NeBot (𝓝[<] L) := nhdsLT_neBot_of_exists_lt ⟨0,hLpos⟩
  apply exists_ereal_limit_of_interior_nonoscillation (fun t => F.path t ω) I R.ordConnected
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact hi t (by rw [hL];exact WithTop.coe_lt_coe.mpr ht)
  · exact hn L hL

end InterlacingDiffusions.Stochastic.ScalarInteriorFamily

namespace InterlacingDiffusions.Stochastic.ScalarInteriorFamily
open LaguerreGeneral.Internal
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {x : ℝ} {E : ScalarInteriorExhaustion I x}
  (F : ScalarInteriorFamily P B hB ℱ hBa hind a b E)

/-- A measurable extended-real endpoint trace, defined from the actual
compact-exit states, with no choice of a hypothetical endpoint law. -/
def endpoint (ω : Ω) : EReal := limsup (fun n => ((F.prefix_data n).path (F.clock n ω) ω : EReal)) atTop

private theorem endpoint_clock_measurable (n : ℕ) : Measurable (F.clock n) := by
  apply measurable_of_Iic
  intro r
  have hs := (F.clock_isStoppingTime n) r
  have he : (F.clock n) ⁻¹' Iic r =
      {ω | (F.clock n ω : WithTop ℝ≥0) ≤ (r : WithTop ℝ≥0)} := by
    ext ω
    simp only [mem_preimage,mem_Iic,mem_ofPred_eq,WithTop.coe_le_coe]
  rw [he]
  exact ℱ.le r _ hs

private theorem endpoint_state_measurable (n : ℕ) :
    Measurable (fun ω => ((F.prefix_data n).path (F.clock n ω) ω : EReal)) := by
  have hpair : Measurable (fun ω => (F.clock n ω,ω)) :=
    (endpoint_clock_measurable F n).prodMk measurable_id
  have hj := (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    (F.prefix_data n).continuous_path
    (fun t => ((F.prefix_data n).adapted t).mono (ℱ.le t))).measurable
  exact continuous_coe_real_ereal.measurable.comp (hj.comp hpair)

theorem endpoint_measurable : Measurable F.endpoint := by
  exact Measurable.limsup (endpoint_state_measurable F)

/-- The actual path converges to its measurable endpoint trace as time
increases to any finite true interior lifetime. -/
theorem finite_lifetime_tendsto_endpoint
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (R : ScalarDiffusionRegularOn a b I) :
    ∀ᵐ ω ∂P, ∀ L : ℝ≥0,F.lifetime ω=(L : WithTop ℝ≥0) →
      Tendsto (fun t => (F.path t ω : EReal)) (𝓝[<] L) (𝓝 (F.endpoint ω)) := by
  filter_upwards [F.exists_finite_lifetime_ereal_limit hnull R,F.clock_tendsto_finite_lifetime,F.path_prefix]
    with ω hl hc hp L hL
  obtain ⟨z,hz⟩ := hl L hL
  have hs := hz.comp (hc L hL)
  have he : F.endpoint ω=z :=
    (hs.congr' (Eventually.of_forall fun n => congrArg (fun y : ℝ => (y : EReal)) (hp n (F.clock n ω) le_rfl))).limsup_eq
  rwa [←he] at hz

/-- At a finite lifetime the actual trace is in the extended-real closure of
I and outside its real interior. This identifies a physical boundary trace,
without asserting accessibility or any Feller boundary classification. -/
theorem finite_lifetime_endpoint_boundary
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (R : ScalarDiffusionRegularOn a b I) :
    ∀ᵐ ω ∂P, ∀ L : ℝ≥0,F.lifetime ω=(L : WithTop ℝ≥0) →
      F.endpoint ω ∈ closure (((↑) : ℝ → EReal) '' I) ∧
      F.endpoint ω ∉ (((↑) : ℝ → EReal) '' I) := by
  filter_upwards [F.finite_lifetime_tendsto_endpoint hnull R,F.path_mem_before_lifetime,
    F.clock_tendsto_finite_lifetime,F.finite_lifetime_compact_escape]
    with ω ht hi hc he L hL
  have hLpos : 0<L := WithTop.coe_lt_coe.mp (by
    simpa only [hL,WithTop.coe_zero] using F.lifetime_pos ω)
  letI : NeBot (𝓝[<] L) := nhdsLT_neBot_of_exists_lt ⟨0,hLpos⟩
  refine ⟨?_,?_⟩
  · apply isClosed_closure.mem_of_tendsto (ht L hL)
    filter_upwards [self_mem_nhdsWithin] with t htl
    apply subset_closure
    exact ⟨F.path t ω,hi t (by rw [hL];exact WithTop.coe_lt_coe.mpr htl),rfl⟩
  · rintro ⟨y,hy,hey⟩
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (R.isOpen.mem_nhds hy)
    let K := Metric.closedBall y (ε/2)
    have hKI : K ⊆ I := (Metric.closedBall_subset_ball (by linarith : ε/2<ε)).trans hball
    have hKR : IsCompact K := isCompact_closedBall _ _
    have hs : Tendsto (fun n => F.path (F.clock n ω) ω) atTop (𝓝 y) :=
      EReal.tendsto_coe.mp (by
        rw [hey]
        exact (ht L hL).comp (hc L hL))
    have hm : ∀ᶠ n in atTop,F.path (F.clock n ω) ω ∈ K :=
      hs.eventually (Metric.closedBall_mem_nhds y (by linarith : (0 : ℝ)<ε/2))
    have hn : ∀ᶠ n in atTop,F.path (F.clock n ω) ω ∉ K := eventually_atTop.mpr (he L hL K hKR hKI)
    obtain ⟨n,hmem,hnmem⟩ := (hm.and hn).exists
    exact hnmem hmem

end InterlacingDiffusions.Stochastic.ScalarInteriorFamily
