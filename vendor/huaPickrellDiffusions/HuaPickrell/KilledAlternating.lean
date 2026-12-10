module

public import HuaPickrell.Definitions
public import LaguerreEvolution.Internal.ClosedExitStoppingApproximation
public import LaguerreEvolution.Internal.JacobiClosedGapExit
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! # First-contact cancellation for bounded backward actions

A first-contact cancellation lemma for the strict Karlin–McGregor identity
used in Lemma 4.2 of arXiv:1703.01813v3. Only deterministic-time Markov identities on
past events are used. The closed exit is approximated from above in the
original filtration; no strong Markov statement at that raw exit is assumed.
The transition semigroup, its deterministic-time realization, and continuity
of the backward action remain explicit inputs. No Hua–Pickrell scalar law or
killed transition density is asserted here.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology BigOperators BoundedContinuousFunction

namespace HuaPickrell.KilledAlternating

open LaguerreGeneral.Internal

/-- The prefix approximation takes values in an actual finite grid, with the
terminal cap included. -/
theorem prefixGridExitTime_finite_range {Ω : Type*}
    (f : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (k : ℕ) :
    (Set.range (prefixGridExitTime f T k)).Finite := by
  classical
  let q : ℝ≥0 := (k : ℝ≥0) + 1
  let N := Nat.ceil (q * T)
  apply ((Finset.range (N + 1)).finite_toSet.image
    (fun j : ℕ => min ((j : ℝ≥0) / q) T)).subset
  rintro _ ⟨ω, rfl⟩
  let u := fun j : ℕ => (closedPrefixEvent f ((j : ℝ≥0) / q)).indicator (fun _ => (1 : ℝ))
  let J := hittingBtwn u {1} 0 N ω
  refine ⟨J, ?_, rfl⟩
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hittingBtwn_le ω))

/-- Before the cap, a grid exit has already detected an actual closed contact. -/
theorem prefixGridExitTime_lt_cap_mem {Ω : Type*}
    (f : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (k : ℕ) (ω : Ω)
    (hc : Continuous (fun r => f r ω)) (hτ : prefixGridExitTime f T k ω < T) :
    ω ∈ closedPrefixEvent f T := by
  let ρ := boundedClosedExitTime f T ω
  have hρT : ρ < T := (prefixGridExitTime_bounds f T k ω hc).1.trans_lt hτ
  exact (closedPrefixEvent_iff f T ω hc).mpr
    ⟨ρ, boundedClosedExitTime_le f T ω, boundedClosedExitTime_touch f T ω hc hρT⟩

/-- A terminal collision event restricted to one prefix-grid fiber is a past
event at precisely that grid time, including the terminal fiber. -/
theorem closedPrefixEvent_inter_gridFiber_measurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (f : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted ℱ f)
    (hc : ∀ ω, Continuous (fun r => f r ω)) (T : ℝ≥0) (k : ℕ)
    (u : ℝ≥0) (hu : u ≤ T) :
    MeasurableSet[ℱ u] (closedPrefixEvent f T ∩ {ω | prefixGridExitTime f T k ω = u}) := by
  have hfiber : MeasurableSet[ℱ u] {ω | prefixGridExitTime f T k ω = u} := by
    simpa only [WithTop.coe_eq_coe] using
      (prefixGridExitTime_isStoppingTime ℱ f ha T k).measurableSet_eq u
  by_cases h : u < T
  · have he : closedPrefixEvent f T ∩ {ω | prefixGridExitTime f T k ω = u} =
        {ω | prefixGridExitTime f T k ω = u} := by
      ext ω
      constructor
      · exact fun hh => hh.2
      · intro hh
        exact ⟨prefixGridExitTime_lt_cap_mem f T k ω (hc ω) (hh ▸ h), hh⟩
    rw [he]
    exact hfiber
  · have he : u = T := le_antisymm hu (le_of_not_gt h)
    subst u
    exact (closedPrefixEvent_measurable ℱ f ha T).inter hfiber

private theorem indicator_at_finite_time {Ω : Type*}
    (A : Set Ω) (τ : Ω → ℝ≥0) (s : Finset ℝ≥0) (hτ : ∀ ω, τ ω ∈ s)
    (M : ℝ≥0 → Ω → ℝ) :
    A.indicator (fun ω => M (τ ω) ω) =
      ∑ u ∈ s, (A ∩ {ω | τ ω = u}).indicator (M u) := by
  classical
  funext ω
  simp only [Finset.sum_apply]
  symm
  calc
    _ = (A ∩ {ω | τ ω = τ ω}).indicator (M (τ ω)) ω := by
      apply Finset.sum_eq_single (τ ω)
      · intro u hu hne
        have hn : ω ∉ A ∩ {ω | τ ω = u} := by
          intro hh
          exact hne hh.2.symm
        exact Set.indicator_of_notMem hn _
      · intro hn
        exact (hn (hτ ω)).elim
    _ = _ := by simp only [Set.indicator_apply, Set.mem_inter_iff, Set.mem_ofPred_eq, and_true]

/-- Integrating over a finite clock is the finite sum over its actual event
fibers. This version permits a separate deterministic-time proof of each
fiber identity, including identities obtained by almost-everywhere equality
with an original-filtration past event. -/
theorem integral_indicator_at_finite_time {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω}
    (T : ℝ≥0) (A : Set Ω) (τ : Ω → ℝ≥0) (s : Finset ℝ≥0)
    (hτ : ∀ ω, τ ω ∈ s)
    (hmeas : ∀ u ∈ s, MeasurableSet (A ∩ {ω | τ ω = u}))
    (M : ℝ≥0 → Ω → ℝ) (hMT : Integrable (M T) P)
    (hMi : ∀ u ∈ s, Integrable (M u) P)
    (hMarkov : ∀ u ∈ s,
      (∫ ω in A ∩ {ω | τ ω = u}, M T ω ∂P) =
        ∫ ω in A ∩ {ω | τ ω = u}, M u ω ∂P) :
    (∫ ω, A.indicator (fun ω => M (τ ω) ω) ω ∂P) = ∫ ω in A, M T ω ∂P := by
  classical
  rw [indicator_at_finite_time A τ s hτ M]
  simp only [Finset.sum_apply]
  rw [integral_finsetSum]
  · have hpartition : (⋃ u ∈ s, A ∩ {ω | τ ω = u}) = A := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, _, h, _⟩ => h, fun h => ⟨τ ω, hτ ω, h, rfl⟩⟩
    have hdisj : Set.Pairwise (↑s)
        (fun u v => Disjoint (A ∩ {ω | τ ω = u}) (A ∩ {ω | τ ω = v})) := by
      intro u hu v hv huv
      apply Set.disjoint_left.mpr
      intro ω hωu hωv
      exact huv (hωu.2.symm.trans hωv.2)
    calc
      _ = ∑ u ∈ s, ∫ ω in A ∩ {ω | τ ω = u}, M T ω ∂P := by
        apply Finset.sum_congr rfl
        intro u hu
        rw [integral_indicator (hmeas u hu)]
        exact (hMarkov u hu).symm
      _ = _ := by
        rw [← integral_biUnion_finset s hmeas hdisj
          (fun _ _ => hMT.integrableOn), hpartition]
  · intro u hu
    exact (hMi u hu).indicator (hmeas u hu)

/-- Closed-contact cancellation from deterministic-time Markov identities.
The sensor and the backward action have continuous paths. The action vanishes
on the closed contact set. This also includes a first contact at the cap `T`. -/
theorem setIntegral_closedContact_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (sensor : ℝ≥0 → Ω → ℝ)
    (hsa : StronglyAdapted ℱ sensor)
    (hsc : ∀ᵐ ω ∂P, Continuous (fun r => sensor r ω))
    (M : ℝ≥0 → Ω → ℝ) (hMa : StronglyAdapted ℱ M)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun r => M r ω))
    (T : ℝ≥0) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ r ≤ T, ∀ ω, ‖M r ω‖ ≤ C)
    (hMarkov : ∀ r ≤ T, ∀ B : Set Ω, MeasurableSet[ℱ r] B →
      (∫ ω in B, M T ω ∂P) = ∫ ω in B, M r ω ∂P)
    (hzero : ∀ r ≤ T, ∀ ω, sensor r ω ≤ 0 → M r ω = 0) :
    (∫ ω in closedPrefixEvent sensor T, M T ω ∂P) = 0 := by
  classical
  let A := closedPrefixEvent sensor T
  let τ := fun k => prefixGridExitTime sensor T k
  let F := fun k => A.indicator (fun ω => M (τ k ω) ω)
  have hA : MeasurableSet A := ℱ.le T _ (closedPrefixEvent_measurable ℱ sensor hsa T)
  have hFm (k : ℕ) : StronglyMeasurable (F k) := by
    let s := (prefixGridExitTime_finite_range sensor T k).toFinset
    have hs (ω) : τ k ω ∈ s := (prefixGridExitTime_finite_range sensor T k).mem_toFinset.mpr ⟨ω, rfl⟩
    change StronglyMeasurable (A.indicator (fun ω => M (τ k ω) ω))
    rw [indicator_at_finite_time A (τ k) s hs M]
    apply Finset.stronglyMeasurable_sum
    intro u hu
    have hτu : MeasurableSet {ω | τ k ω = u} := by
      have he := (prefixGridExitTime_isStoppingTime ℱ sensor hsa T k).measurableSet_eq u
      exact ℱ.le u _ (by simpa only [WithTop.coe_eq_coe] using he)
    exact ((hMa u).mono (ℱ.le u)).indicator (hA.inter hτu)
  have hFm_bound (k : ℕ) (ω : Ω) : ‖F k ω‖ ≤ C := by
    by_cases hω : ω ∈ A
    · simpa only [F, Set.indicator_of_mem hω] using
        hbound (τ k ω) (prefixGridExitTime_le sensor T k ω) ω
    · simpa only [F, Set.indicator_of_notMem hω, norm_zero] using hC
  have hFlim : ∀ᵐ ω ∂P, Tendsto (fun k => F k ω) atTop (𝓝 0) := by
    filter_upwards [hsc, hMc] with ω hωsc hωMc
    by_cases hω : ω ∈ A
    · have hcontact : sensor (boundedClosedExitTime sensor T ω) ω ≤ 0 :=
        boundedClosedExitTime_contact_of_closedPrefixEvent sensor T ω hωsc hω
      have hz : M (boundedClosedExitTime sensor T ω) ω = 0 :=
        hzero _ (boundedClosedExitTime_le sensor T ω) ω hcontact
      simpa only [F, τ, Function.comp_def, Set.indicator_of_mem hω, hz] using
        (hωMc.tendsto (boundedClosedExitTime sensor T ω)).comp
          (prefixGridExitTime_tendsto sensor T ω hωsc)
    · simpa only [F, Set.indicator_of_notMem hω] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have hInt (k : ℕ) : (∫ ω, F k ω ∂P) = ∫ ω in A, M T ω ∂P := by
    let s := (prefixGridExitTime_finite_range sensor T k).toFinset
    have hs (ω) : τ k ω ∈ s := (prefixGridExitTime_finite_range sensor T k).mem_toFinset.mpr ⟨ω, rfl⟩
    have hsT (u) (hu : u ∈ s) : u ≤ T := by
      obtain ⟨ω, rfl⟩ := (prefixGridExitTime_finite_range sensor T k).mem_toFinset.mp hu
      exact prefixGridExitTime_le sensor T k ω
    have hMi (u : ℝ≥0) (hu : u ≤ T) : Integrable (M u) P :=
      (integrable_const C).mono' ((hMa u).mono (ℱ.le u)).aestronglyMeasurable
        (Eventually.of_forall (hbound u hu))
    have hfiber (u : ℝ≥0) : MeasurableSet[ℱ u] {ω | τ k ω = u} := by
      simpa only [WithTop.coe_eq_coe] using
        (prefixGridExitTime_isStoppingTime ℱ sensor hsa T k).measurableSet_eq u
    apply integral_indicator_at_finite_time T A (τ k) s hs
      (fun u _ => hA.inter (ℱ.le u _ (hfiber u))) M (hMi T le_rfl)
      (fun u hu => hMi u (hsT u hu))
    intro u hu
    by_cases huT : u < T
    · have he : A ∩ {ω | τ k ω = u} =ᵐ[P] {ω | τ k ω = u} := by
        filter_upwards [hsc] with ω hωc
        apply propext
        constructor
        · exact fun hh => hh.2
        · intro hh
          exact ⟨prefixGridExitTime_lt_cap_mem sensor T k ω hωc (by change τ k ω < T; rw [hh]; exact huT), hh⟩
      calc
        _ = ∫ ω in {ω | τ k ω = u}, M T ω ∂P := setIntegral_congr_set he
        _ = ∫ ω in {ω | τ k ω = u}, M u ω ∂P := hMarkov u (hsT u hu) _ (hfiber u)
        _ = _ := (setIntegral_congr_set he).symm
    · have he : u = T := le_antisymm (hsT u hu) (le_of_not_gt huT)
      subst u
      rfl
  have hlim : Tendsto (fun k => ∫ ω, F k ω ∂P) atTop (𝓝 0) := by
    have hh := tendsto_integral_of_dominated_convergence (μ := P) (fun _ : Ω => C)
      (fun k => (hFm k).aestronglyMeasurable) (integrable_const C)
      (fun k => Eventually.of_forall (hFm_bound k))
      hFlim
    simpa only [integral_zero] using hh
  exact tendsto_nhds_unique tendsto_const_nhds (by simpa only [hInt] using hlim)

/-- The actual collision event, with a tie of any two distinct coordinates,
including a tie first reached at the terminal time. -/
def collisionBy {Ω : Type*} (n : ℕ) (Z : ℝ≥0 → Ω → Fin n → ℝ)
    (T : ℝ≥0) : Set Ω :=
  {ω | ∃ r ≤ T, ∃ i j : Fin n, i ≠ j ∧ Z r ω i = Z r ω j}

/-- The all-pair absolute-gap detector agrees with literal collision on
 each actual continuous path. -/
theorem mem_closedPrefixEvent_gap_iff {Ω : Type*} (n : ℕ)
    (Z : ℝ≥0 → Ω → Fin n → ℝ) (T : ℝ≥0) (ω : Ω)
    (hc : Continuous (fun r => Z r ω)) :
    ω ∈ closedPrefixEvent (fun r ω => jacobiGapSensor n 0 (Z r ω)) T ↔
      ω ∈ collisionBy n Z T := by
  rw [closedPrefixEvent_iff _ _ ω ((jacobiGapSensor_continuous n 0).comp hc)]
  constructor
  · rintro ⟨r, hr, hg⟩
    obtain ⟨i, j, hij, hgap⟩ := (jacobiGapSensor_nonpos_iff n 0 _).mp hg
    exact ⟨r, hr, i, j, hij, sub_eq_zero.mp (abs_nonpos_iff.mp hgap)⟩
  · rintro ⟨r, hr, i, j, hij, hgap⟩
    exact ⟨r, hr, (jacobiGapSensor_nonpos_iff n 0 _).mpr
      ⟨i, j, hij, by rw [hgap, sub_self, abs_zero]⟩⟩

/-- The all-pair absolute-gap sensor detects exactly the literal collision
 event when all raw vector paths are continuous. -/
theorem closedPrefixEvent_gap_eq_collisionBy {Ω : Type*} (n : ℕ)
    (Z : ℝ≥0 → Ω → Fin n → ℝ) (hc : ∀ ω, Continuous (fun r => Z r ω))
    (T : ℝ≥0) :
    closedPrefixEvent (fun r ω => jacobiGapSensor n 0 (Z r ω)) T = collisionBy n Z T := by
  ext ω
  exact mem_closedPrefixEvent_gap_iff n Z T ω (hc ω)

/-- At the raw bounded first collision, two distinct coordinates really tie.
No stopping-time assertion for this raw exit is used. -/
theorem collisionBy_first_contact {Ω : Type*} (n : ℕ)
    (Z : ℝ≥0 → Ω → Fin n → ℝ) (T : ℝ≥0) (ω : Ω)
    (hc : Continuous (fun r => Z r ω)) (hh : ω ∈ collisionBy n Z T) :
    ∃ i j : Fin n, i ≠ j ∧
      Z (boundedClosedExitTime (fun r ω => jacobiGapSensor n 0 (Z r ω)) T ω) ω i =
      Z (boundedClosedExitTime (fun r ω => jacobiGapSensor n 0 (Z r ω)) T ω) ω j := by
  have hh' : ω ∈ closedPrefixEvent (fun r ω => jacobiGapSensor n 0 (Z r ω)) T := by
    obtain ⟨r, hr, i, j, hij, he⟩ := hh
    exact (closedPrefixEvent_iff _ _ ω ((jacobiGapSensor_continuous n 0).comp hc)).mpr
      ⟨r, hr, (jacobiGapSensor_nonpos_iff n 0 _).mpr
        ⟨i, j, hij, by rw [he, sub_self, abs_zero]⟩⟩
  obtain ⟨i, j, hij, hg⟩ := jacobi_gap_closed_exit_pair_contact n 0 Z T ω hc
    (fun i j _ => abs_nonneg _) hh'
  exact ⟨i, j, hij, sub_eq_zero.mp (abs_eq_zero.mp hg)⟩

/-- A strict deterministic start puts the raw first-collision clock strictly
after zero on each continuous path, for every positive cap. -/
theorem strictStart_firstCollision_pos {Ω : Type*} (n : ℕ)
    (Z : ℝ≥0 → Ω → Fin n → ℝ) (T : ℝ≥0) (hT : 0 < T) (ω : Ω)
    (hc : Continuous (fun r => Z r ω)) (x : Fin n → ℝ) (hx : StrictMono x)
    (hstart : Z 0 ω = x) :
    0 < boundedClosedExitTime (fun r ω => jacobiGapSensor n 0 (Z r ω)) T ω := by
  let sensor := fun r ω => jacobiGapSensor n 0 (Z r ω)
  have h0 : 0 < sensor 0 ω := by
    apply (jacobiGapSensor_pos_iff n 0 _).mpr
    intro i j hij
    rw [hstart]
    exact abs_pos.mpr (sub_ne_zero.mpr (fun he => hij (hx.injective he)))
  by_contra! hρ
  have he : boundedClosedExitTime sensor T ω = 0 := le_antisymm hρ bot_le
  have ht := boundedClosedExitTime_touch sensor T ω
    ((jacobiGapSensor_continuous n 0).comp hc) (he ▸ hT)
  rw [he] at ht
  exact (not_le_of_gt h0) ht

/-- Swapping tied coordinates fixes the row, so an alternating real payoff
vanishes on that row. -/
theorem alternating_eq_zero_of_tie {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf : ∀ i j : Fin n, i ≠ j → ∀ z, f (z ∘ Equiv.swap i j) = -f z)
    (z : Fin n → ℝ) (i j : Fin n) (hij : i ≠ j) (hz : z i = z j) : f z = 0 := by
  have hfix : z ∘ Equiv.swap i j = z := funext (Equiv.apply_swap_eq_self hz)
  have he := hf i j hij z
  rw [hfix] at he
  linarith

/-- First-contact cancellation for a vector process and a bounded continuous
backward action. The deterministic-time identity is stated on actual past
events. Alternation is needed for the backward action at every time, not only
for the terminal payoff. -/
theorem setIntegral_collisionBy_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (n : ℕ) (Z : ℝ≥0 → Ω → Fin n → ℝ)
    (hZa : StronglyAdapted ℱ Z) (hZc : ∀ᵐ ω ∂P, Continuous (fun r => Z r ω))
    (T : ℝ≥0) (f : (Fin n → ℝ) →ᵇ ℝ)
    (G : ℝ≥0 → (Fin n → ℝ) → ℝ)
    (hGc : Continuous (Function.uncurry G))
    (hGT : ∀ z, G T z = f z)
    (C : ℝ) (hC : 0 ≤ C) (hGb : ∀ r ≤ T, ∀ z, ‖G r z‖ ≤ C)
    (hMarkov : ∀ r ≤ T, ∀ A : Set Ω, MeasurableSet[ℱ r] A →
      (∫ ω in A, f (Z T ω) ∂P) = ∫ ω in A, G r (Z r ω) ∂P)
    (hGalt : ∀ r ≤ T, ∀ i j : Fin n, i ≠ j → ∀ z,
      G r (z ∘ Equiv.swap i j) = -G r z) :
    (∫ ω in collisionBy n Z T, f (Z T ω) ∂P) = 0 := by
  let sensor := fun r ω => jacobiGapSensor n 0 (Z r ω)
  let M := fun r ω => G r (Z r ω)
  have hsa : StronglyAdapted ℱ sensor := fun r =>
    (jacobiGapSensor_continuous n 0).comp_stronglyMeasurable (hZa r)
  have hsc : ∀ᵐ ω ∂P, Continuous (fun r => sensor r ω) := by
    filter_upwards [hZc] with ω hωc
    exact (jacobiGapSensor_continuous n 0).comp hωc
  have hMa : StronglyAdapted ℱ M := fun r =>
    hGc.comp_stronglyMeasurable (stronglyMeasurable_const.prodMk (hZa r))
  have hMc : ∀ᵐ ω ∂P, Continuous (fun r => M r ω) := by
    filter_upwards [hZc] with ω hωc
    exact hGc.comp (continuous_id.prodMk hωc)
  have hzero : ∀ r ≤ T, ∀ ω, sensor r ω ≤ 0 → M r ω = 0 := by
    intro r hr ω hω
    obtain ⟨i, j, hij, hg⟩ := (jacobiGapSensor_nonpos_iff n 0 _).mp hω
    exact alternating_eq_zero_of_tie (G r) (hGalt r hr) _ i j hij
      (sub_eq_zero.mp (abs_nonpos_iff.mp hg))
  have hh := setIntegral_closedContact_eq_zero ℱ sensor hsa hsc M hMa hMc T C hC
    (fun r hr ω => hGb r hr (Z r ω))
    (by intro r hr A hA; simpa only [M, hGT] using hMarkov r hr A hA) hzero
  have he : closedPrefixEvent sensor T =ᵐ[P] collisionBy n Z T := by
    filter_upwards [hZc] with ω hωc
    exact propext (mem_closedPrefixEvent_gap_iff n Z T ω hωc)
  rw [setIntegral_congr_set he] at hh
  simpa only [M, hGT] using hh

/-- Equivariance of an actual transition law transfers terminal alternation
to its backward expectation. -/
theorem integral_alternating_of_swap_map {n : ℕ}
    (ν : (Fin n → ℝ) → Measure (Fin n → ℝ))
    (f : (Fin n → ℝ) →ᵇ ℝ)
    (hf : ∀ i j : Fin n, i ≠ j → ∀ z, f (z ∘ Equiv.swap i j) = -f z)
    (hν : ∀ i j : Fin n, i ≠ j → ∀ z,
      ν (z ∘ Equiv.swap i j) = (ν z).map (fun y => y ∘ Equiv.swap i j))
    (i j : Fin n) (hij : i ≠ j) (z : Fin n → ℝ) :
    (∫ y, f y ∂ν (z ∘ Equiv.swap i j)) = -(∫ y, f y ∂ν z) := by
  have hm : Measurable (fun y : Fin n → ℝ => y ∘ Equiv.swap i j) := by
    fun_prop
  rw [hν i j hij z, integral_map hm.aemeasurable f.continuous.aestronglyMeasurable]
  simp_rw [hf i j hij]
  exact integral_neg _

/-- The literal collision event is null measurable under adaptedness and
almost-everywhere continuous paths, in the original ambient measure space. -/
theorem collisionBy_nullMeasurableSet {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (ℱ : Filtration ℝ≥0 mΩ) (n : ℕ)
    (Z : ℝ≥0 → Ω → Fin n → ℝ) (hZa : StronglyAdapted ℱ Z)
    (hZc : ∀ᵐ ω ∂P, Continuous (fun r => Z r ω)) (T : ℝ≥0) :
    NullMeasurableSet (collisionBy n Z T) P := by
  have hsa : StronglyAdapted ℱ (fun r ω => jacobiGapSensor n 0 (Z r ω)) :=
    fun r => (jacobiGapSensor_continuous n 0).comp_stronglyMeasurable (hZa r)
  have hA : MeasurableSet (closedPrefixEvent (fun r ω => jacobiGapSensor n 0 (Z r ω)) T) :=
    ℱ.le T _ (closedPrefixEvent_measurable ℱ _ hsa T)
  apply hA.nullMeasurableSet.congr
  filter_upwards [hZc] with ω hωc
  exact propext (mem_closedPrefixEvent_gap_iff n Z T ω hωc)

/-- Removing the paths which have collided does not change an alternating
terminal expectation, once first-contact cancellation has been proved.
Continuity is only needed almost everywhere. -/
theorem integral_eq_integral_noCollision {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (ℱ : Filtration ℝ≥0 mΩ) (n : ℕ)
    (Z : ℝ≥0 → Ω → Fin n → ℝ) (hZa : StronglyAdapted ℱ Z)
    (hZc : ∀ᵐ ω ∂P, Continuous (fun r => Z r ω)) (T : ℝ≥0)
    (f : (Fin n → ℝ) → ℝ) (hf : Integrable (fun ω => f (Z T ω)) P)
    (hcancel : (∫ ω in collisionBy n Z T, f (Z T ω) ∂P) = 0) :
    (∫ ω, f (Z T ω) ∂P) = ∫ ω in (collisionBy n Z T)ᶜ, f (Z T ω) ∂P := by
  have hh := integral_add_compl₀ (collisionBy_nullMeasurableSet ℱ n Z hZa hZc T) hf
  rw [hcancel, zero_add] at hh
  exact hh.symm

/-- Cancellation for an actual transition semigroup. The backward expectation
is explicitly identified with its transition kernel. Its boundedness and
alternation are derived, rather than supplied as stopping-time assumptions.
The Markov premise only concerns deterministic times and past events. -/
theorem markov_setIntegral_collisionBy_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (n : ℕ) (Z : ℝ≥0 → Ω → Fin n → ℝ)
    (hZa : StronglyAdapted ℱ Z) (hZc : ∀ᵐ ω ∂P, Continuous (fun r => Z r ω))
    (Q : MarkovSemigroup (Fin n → ℝ))
    (hQswap : ∀ t, ∀ i j : Fin n, i ≠ j → ∀ z,
      Q.kernel t (z ∘ Equiv.swap i j) =
        (Q.kernel t z).map (fun y => y ∘ Equiv.swap i j))
    (T : ℝ≥0) (f : (Fin n → ℝ) →ᵇ ℝ)
    (hf : ∀ i j : Fin n, i ≠ j → ∀ z, f (z ∘ Equiv.swap i j) = -f z)
    (G : ℝ≥0 → (Fin n → ℝ) → ℝ)
    (hGc : Continuous (Function.uncurry G))
    (hG : ∀ r ≤ T, ∀ z, G r z = kernelAction (Q.kernel (T - r)) f z)
    (hMarkov : ∀ r ≤ T, ∀ A : Set Ω, MeasurableSet[ℱ r] A →
      (∫ ω in A, f (Z T ω) ∂P) = ∫ ω in A, G r (Z r ω) ∂P) :
    (∫ ω in collisionBy n Z T, f (Z T ω) ∂P) = 0 := by
  have hGT (z) : G T z = f z := by
    rw [hG T le_rfl z, tsub_self, Q.zero, kernelAction, Kernel.id_apply]
    exact integral_dirac f z
  have hGb (r) (hr : r ≤ T) (z) : ‖G r z‖ ≤ ‖f‖ := by
    have := Q.isMarkov (T - r)
    rw [hG r hr z, kernelAction]
    simpa only [probReal_univ, mul_one] using
      (norm_integral_le_of_norm_le_const
        (μ := Q.kernel (T - r) z) (Eventually.of_forall f.norm_coe_le_norm))
  have hGalt (r) (hr : r ≤ T) (i j : Fin n) (hij : i ≠ j) (z) :
      G r (z ∘ Equiv.swap i j) = -G r z := by
    simp_rw [hG r hr, kernelAction]
    exact integral_alternating_of_swap_map (Q.kernel (T - r)) f hf (hQswap (T - r)) i j hij z
  exact setIntegral_collisionBy_eq_zero ℱ n Z hZa hZc T f G hGc hGT
    ‖f‖ (norm_nonneg _) hGb hMarkov hGalt

end HuaPickrell.KilledAlternating
