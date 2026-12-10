import ISDE.Finite.IndependentAffineDiffusions
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Collision-time cancellation in the Karlin–McGregor proof of (78).
Only deterministic-time Markov identities on past events are used. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators BoundedContinuousFunction NNReal Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal

variable {Ω : Type*} {N : ℕ}

/-- A countable observation event for a collision by time `s`. The same
pair is approximated at all resolutions. -/
def collisionObservationEvent (X : ℝ≥0 → Ω → Fin N → ℝ) (s : ℝ≥0) : Set Ω :=
  {w | ∃ i j : Fin N, i ≠ j ∧ ∀ m : ℕ, ∃ q : ℚ,
    0 ≤ (q : ℝ) ∧ (q : ℝ).toNNReal ≤ s ∧
      dist (X (q : ℝ).toNNReal w i) (X (q : ℝ).toNNReal w j) < 1 / ((m : ℝ) + 1)}

theorem monotone_collisionObservationEvent (X : ℝ≥0 → Ω → Fin N → ℝ) :
    Monotone (collisionObservationEvent X) := by
  intro s t hst w hw
  obtain ⟨i, j, hij, h⟩ := hw
  exact ⟨i, j, hij, fun m => by
    obtain ⟨q, hq0, hqs, hgap⟩ := h m
    exact ⟨q, hq0, hqs.trans hst, hgap⟩⟩

/-- The pair in the rational test may be chosen separately at each
resolution. Finiteness of the set of pairs gives the same event. -/
theorem mem_collisionObservationEvent_iff_each_resolution (X : ℝ≥0 → Ω → Fin N → ℝ)
    (s : ℝ≥0) (w : Ω) : w ∈ collisionObservationEvent X s ↔
    ∀ m : ℕ, ∃ i j : Fin N, i ≠ j ∧ ∃ q : ℚ,
      0 ≤ (q : ℝ) ∧ (q : ℝ).toNNReal ≤ s ∧
        dist (X (q : ℝ).toNNReal w i) (X (q : ℝ).toNNReal w j) < 1 / ((m : ℝ) + 1) := by
  classical
  constructor
  · rintro ⟨i, j, hij, h⟩ m
    exact ⟨i, j, hij, h m⟩
  · intro h
    by_contra hno
    have hfail (i j : Fin N) (hij : i ≠ j) : ∃ m : ℕ, ∀ q : ℚ,
        0 ≤ (q : ℝ) → (q : ℝ).toNNReal ≤ s →
          1 / ((m : ℝ) + 1) ≤ dist (X (q : ℝ).toNNReal w i) (X (q : ℝ).toNNReal w j) := by
      have hf : ¬∀ m : ℕ, ∃ q : ℚ, 0 ≤ (q : ℝ) ∧ (q : ℝ).toNNReal ≤ s ∧
          dist (X (q : ℝ).toNNReal w i) (X (q : ℝ).toNNReal w j) < 1 / ((m : ℝ) + 1) :=
        fun he => hno ⟨i, j, hij, he⟩
      push Not at hf
      exact hf
    let a (p : Fin N × Fin N) := if hij : p.1 ≠ p.2 then (hfail p.1 p.2 hij).choose else 0
    let m := Finset.univ.sup a
    obtain ⟨i, j, hij, q, hq0, hqs, hgap⟩ := h m
    have hle : a (i, j) ≤ m := Finset.le_sup (f := a) (Finset.mem_univ (i, j))
    have hle' : (a (i, j) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hle
    have hb : 1 / ((a (i, j) : ℝ) + 1) ≤ dist (X (q : ℝ).toNNReal w i) (X (q : ℝ).toNNReal w j) := by
      simpa only [a, dite_eq_left hij] using (hfail i j hij).choose_spec q hq0 hqs
    exact (not_lt_of_ge ((one_div_le_one_div_of_le (by positivity)
      (add_le_add hle' le_rfl)).trans hb)) hgap

/-- On every continuous path, the observation event is exactly a genuine
collision on the closed time interval. This includes time zero. -/
theorem mem_collisionObservationEvent_iff (X : ℝ≥0 → Ω → Fin N → ℝ)
    (s : ℝ≥0) (w : Ω) (hc : Continuous (fun t => X t w)) :
    w ∈ collisionObservationEvent X s ↔
      ∃ t : ℝ≥0, t ≤ s ∧ ∃ i j : Fin N, i ≠ j ∧ X t w i = X t w j := by
  constructor
  · rintro ⟨i, j, hij, h⟩
    let g (t : ℝ≥0) := dist (X t w i) (X t w j)
    have hg : Continuous g := ((continuous_apply i).comp hc).dist ((continuous_apply j).comp hc)
    obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn
      (⟨0, zero_le, zero_le⟩ : (Icc (0 : ℝ≥0) s).Nonempty) hg.continuousOn
    have hz : g t ≤ 0 := by
      apply ge_of_tendsto' (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      intro m
      obtain ⟨q, _, hqs, hq⟩ := h m
      exact (hmin ⟨zero_le, hqs⟩).trans hq.le
    exact ⟨t, ht.2, i, j, hij, dist_eq_zero.mp (le_antisymm hz dist_nonneg)⟩
  · rintro ⟨t, hts, i, j, hij, he⟩
    refine ⟨i, j, hij, fun m => ?_⟩
    have hε : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    by_cases ht : t = 0
    · subst t
      exact ⟨0, by simp, by simp, by simpa [he] using hε⟩
    · let g (u : ℝ) := dist (X u.toNNReal w i) (X u.toNNReal w j)
      have hg : Continuous g := ((continuous_apply i).comp (hc.comp continuous_real_toNNReal)).dist
        ((continuous_apply j).comp (hc.comp continuous_real_toNNReal))
      have hot := isOpen_lt hg (continuous_const (y := 1 / ((m : ℝ) + 1)))
      have hgt : (t : ℝ) ∈ {u | g u < 1 / ((m : ℝ) + 1)} := by
        change dist (X (t : ℝ).toNNReal w i) (X (t : ℝ).toNNReal w j) < _
        simpa only [Real.toNNReal_coe, he, dist_self] using hε
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hot (t : ℝ) hgt
      have htpos : 0 < (t : ℝ) := show (0 : ℝ≥0) < t from zero_lt_iff.mpr ht
      obtain ⟨q, hqlo, hqhi⟩ := exists_rat_btwn (max_lt_iff.mpr
        ⟨htpos, sub_lt_self _ hδ⟩ : max 0 ((t : ℝ) - δ) < (t : ℝ))
      have hq0 : 0 ≤ (q : ℝ) := (le_max_left _ _).trans hqlo.le
      have hqt : (q : ℝ).toNNReal ≤ t := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq0]
        exact hqhi.le
      refine ⟨q, hq0, hqt.trans hts, hball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hqhi.le)]
      linarith [(le_max_right 0 ((t : ℝ) - δ)).trans_lt hqlo]

theorem collisionObservationEvent_ae_eq [MeasurableSpace Ω] {μ : Measure Ω}
    (X : ℝ≥0 → Ω → Fin N → ℝ) (s : ℝ≥0) (hc : ∀ᵐ w ∂μ, Continuous (fun t => X t w)) :
    collisionObservationEvent X s =ᵐ[μ]
      {w | ∃ t : ℝ≥0, t ≤ s ∧ ∃ i j : Fin N, i ≠ j ∧ X t w i = X t w j} :=
  hc.mono fun w hw => propext (mem_collisionObservationEvent_iff X s w hw)

theorem measurableSet_collisionObservationEvent [mΩ : MeasurableSpace Ω] (X : ℝ≥0 → Ω → Fin N → ℝ)
    (ℱ : Filtration ℝ≥0 mΩ) (hX : ∀ t, Measurable[ℱ t] (X t)) (s : ℝ≥0) :
    MeasurableSet[ℱ s] (collisionObservationEvent X s) := by
  have hq (q : ℚ) (hq : (q : ℝ).toNNReal ≤ s) : Measurable[ℱ s] (X (q : ℝ).toNNReal) :=
    (hX _).mono (ℱ.mono hq) le_rfl
  let : MeasurableSpace Ω := ℱ s
  classical
  have he : collisionObservationEvent X s =
      ⋃ i : Fin N, ⋃ j : Fin N, ⋃ (_ : i ≠ j), ⋂ m : ℕ, ⋃ q : ℚ,
        ⋃ (_ : 0 ≤ (q : ℝ)), ⋃ (_ : (q : ℝ).toNNReal ≤ s),
          {w | dist (X (q : ℝ).toNNReal w i) (X (q : ℝ).toNNReal w j) < 1 / ((m : ℝ) + 1)} := by
    ext w
    simp [collisionObservationEvent, and_left_comm]
  rw [he]
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iInter fun m => MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iUnion fun hqs => ?_
  exact measurableSet_lt (((measurable_pi_apply i).comp (hq q hqs)).dist
    ((measurable_pi_apply j).comp (hq q hqs))) measurable_const

/-- The paths whose first observed grid collision is at the given grid
index. Grid index zero is included. -/
def firstGridCollisionEvent (X : ℝ≥0 → Ω → Fin N → ℝ) (T : ℝ≥0) (n : ℕ)
    (k : Fin (n + 2)) : Set Ω :=
  collisionObservationEvent X (uniformItoTime T n k) ∩
    ⋂ j : Fin (n + 2), ⋂ (_ : j < k), (collisionObservationEvent X (uniformItoTime T n j))ᶜ

private theorem mem_firstGridCollisionEvent (X : ℝ≥0 → Ω → Fin N → ℝ) (T : ℝ≥0) (n : ℕ)
    (k : Fin (n + 2)) (w : Ω) : w ∈ firstGridCollisionEvent X T n k ↔
    w ∈ collisionObservationEvent X (uniformItoTime T n k) ∧
      ∀ j : Fin (n + 2), j < k → w ∉ collisionObservationEvent X (uniformItoTime T n j) := by
  simp [firstGridCollisionEvent]

theorem measurableSet_firstGridCollisionEvent [mΩ : MeasurableSpace Ω] (X : ℝ≥0 → Ω → Fin N → ℝ)
    (ℱ : Filtration ℝ≥0 mΩ) (hX : ∀ t, Measurable[ℱ t] (X t)) (T : ℝ≥0) (n : ℕ)
    (k : Fin (n + 2)) : MeasurableSet[ℱ (uniformItoTime T n k)] (firstGridCollisionEvent X T n k) := by
  have h (j : Fin (n + 2)) (hj : j ≤ k) : MeasurableSet[ℱ (uniformItoTime T n k)]
      (collisionObservationEvent X (uniformItoTime T n j)) :=
    ℱ.mono (uniformItoTime_mono T n hj) _ (measurableSet_collisionObservationEvent X ℱ hX _)
  let : MeasurableSpace Ω := ℱ (uniformItoTime T n k)
  exact (h k le_rfl).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj => (h j hj.le).compl)

private theorem exists_collisionGridIndex (X : ℝ≥0 → Ω → Fin N → ℝ) (T : ℝ≥0) (n : ℕ)
    (w : Ω) (hw : w ∈ collisionObservationEvent X T) :
    ∃ k : ℕ, w ∈ collisionObservationEvent X (uniformItoTime T n k) :=
  ⟨n + 1, by simpa only [uniformItoTime_last] using hw⟩

/-- Select the least grid index where the observation event has occurred. -/
noncomputable def firstGridCollisionIndex (X : ℝ≥0 → Ω → Fin N → ℝ) (T : ℝ≥0) (n : ℕ)
    (w : Ω) (hw : w ∈ collisionObservationEvent X T) : Fin (n + 2) := by
  classical
  let e := exists_collisionGridIndex X T n w hw
  exact ⟨Nat.find e, Nat.lt_succ_of_le (Nat.find_min' e (by simpa only [uniformItoTime_last] using hw))⟩

theorem mem_firstGridCollisionIndex_event (X : ℝ≥0 → Ω → Fin N → ℝ) (T : ℝ≥0) (n : ℕ)
    (w : Ω) (hw : w ∈ collisionObservationEvent X T) :
    w ∈ firstGridCollisionEvent X T n (firstGridCollisionIndex X T n w hw) := by
  classical
  rw [mem_firstGridCollisionEvent]
  refine ⟨Nat.find_spec (exists_collisionGridIndex X T n w hw), fun j hj => ?_⟩
  exact Nat.find_min (exists_collisionGridIndex X T n w hw) hj

private theorem firstGridCollisionIndex_le (X : ℝ≥0 → Ω → Fin N → ℝ) (T : ℝ≥0) (n : ℕ)
    (w : Ω) (hw : w ∈ collisionObservationEvent X T) (j : ℕ)
    (hj : w ∈ collisionObservationEvent X (uniformItoTime T n j)) :
    (firstGridCollisionIndex X T n w hw).val ≤ j := by
  classical
  exact Nat.find_min' (exists_collisionGridIndex X T n w hw) hj

theorem pairwiseDisjoint_firstGridCollisionEvent (X : ℝ≥0 → Ω → Fin N → ℝ) (T : ℝ≥0) (n : ℕ) :
    Pairwise (fun j k => Disjoint (firstGridCollisionEvent X T n j) (firstGridCollisionEvent X T n k)) := by
  intro j k hne
  rw [Set.disjoint_left]
  intro w hj hk
  obtain ⟨hj, hj'⟩ := (mem_firstGridCollisionEvent X T n j w).mp hj
  obtain ⟨hk, hk'⟩ := (mem_firstGridCollisionEvent X T n k w).mp hk
  rcases lt_or_gt_of_ne hne with h | h
  · exact hk' j h hj
  · exact hj' k h hk

private theorem firstGridCollisionEvent_subset (X : ℝ≥0 → Ω → Fin N → ℝ) (T : ℝ≥0) (n : ℕ)
    (k : Fin (n + 2)) : firstGridCollisionEvent X T n k ⊆ collisionObservationEvent X T :=
  inter_subset_left.trans (monotone_collisionObservationEvent X
    (uniformItoTime_le T n k (Nat.le_of_lt_succ k.isLt)))

theorem iUnion_firstGridCollisionEvent (X : ℝ≥0 → Ω → Fin N → ℝ) (T : ℝ≥0) (n : ℕ) :
    (⋃ k : Fin (n + 2), firstGridCollisionEvent X T n k) = collisionObservationEvent X T := by
  apply le_antisymm (iUnion_subset (firstGridCollisionEvent_subset X T n))
  intro w hw
  exact mem_iUnion.mpr ⟨firstGridCollisionIndex X T n w hw, mem_firstGridCollisionIndex_event X T n w hw⟩

/-- A continuous path in the collision observation event has a first
genuine collision in the closed horizon. -/
theorem exists_earliestCollision (X : ℝ≥0 → Ω → Fin N → ℝ) (T : ℝ≥0) (w : Ω)
    (hc : Continuous (fun t => X t w)) (hw : w ∈ collisionObservationEvent X T) :
    ∃ τ : ℝ≥0, τ ≤ T ∧ (∃ i j : Fin N, i ≠ j ∧ X τ w i = X τ w j) ∧
      ∀ u : ℝ≥0, u ≤ T → (∃ i j : Fin N, i ≠ j ∧ X u w i = X u w j) → τ ≤ u := by
  let S := Icc (0 : ℝ≥0) T ∩ ⋃ i : Fin N, ⋃ j : Fin N, ⋃ (_ : i ≠ j), {t | X t w i = X t w j}
  have hS (t : ℝ≥0) : t ∈ S ↔ t ≤ T ∧ ∃ i j : Fin N, i ≠ j ∧ X t w i = X t w j := by
    simp [S]
  have hK : IsCompact S := isCompact_Icc.inter_right <|
    isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j =>
      isClosed_iUnion_of_finite fun _ => isClosed_eq ((continuous_apply i).comp hc) ((continuous_apply j).comp hc)
  obtain ⟨u, hu⟩ := (mem_collisionObservationEvent_iff X T w hc).mp hw
  obtain ⟨τ, hτ, hmin⟩ := hK.exists_isMinOn ⟨u, (hS u).mpr hu⟩ continuous_id.continuousOn
  exact ⟨τ, (hS τ).mp hτ |>.1, (hS τ).mp hτ |>.2, fun v hv hcol => hmin ((hS v).mpr ⟨hv, hcol⟩)⟩

/-- The first grid time approaches the earliest collision from above on
each continuous path. Each mesh uses times `k*T/(n+1)`. -/
theorem tendsto_firstGridCollisionTime (X : ℝ≥0 → Ω → Fin N → ℝ) (T : ℝ≥0) (w : Ω)
    (hc : Continuous (fun t => X t w)) (hw : w ∈ collisionObservationEvent X T)
    {τ : ℝ≥0} (hτ : τ ≤ T) (hcol : ∃ i j : Fin N, i ≠ j ∧ X τ w i = X τ w j)
    (hmin : ∀ u : ℝ≥0, u ≤ T → (∃ i j : Fin N, i ≠ j ∧ X u w i = X u w j) → τ ≤ u) :
    Tendsto (fun n => uniformItoTime T n (firstGridCollisionIndex X T n w hw)) atTop (𝓝 τ) := by
  let g (n : ℕ) := uniformItoTime T n (firstGridCollisionIndex X T n w hw)
  have hlo (n : ℕ) : τ ≤ g n := by
    have he := (mem_firstGridCollisionEvent X T n _ w).mp (mem_firstGridCollisionIndex_event X T n w hw)
    obtain ⟨u, hu, hit⟩ := (mem_collisionObservationEvent_iff X (g n) w hc).mp he.1
    have hg : g n ≤ T := uniformItoTime_le T n _ (Nat.le_of_lt_succ (firstGridCollisionIndex X T n w hw).isLt)
    exact (hmin u (hu.trans hg) hit).trans hu
  have hhi (n : ℕ) : (g n : ℝ) ≤ (τ : ℝ) + (T : ℝ) / ((n : ℝ) + 1) := by
    by_cases ht : τ = 0
    · have he : w ∈ collisionObservationEvent X (uniformItoTime T n 0) := by
        rw [uniformItoTime_zero, ← ht]
        exact (mem_collisionObservationEvent_iff X τ w hc).mpr ⟨τ, le_rfl, hcol⟩
      have hi := firstGridCollisionIndex_le X T n w hw 0 he
      have hzero : g n = 0 := by
        change uniformItoTime T n (firstGridCollisionIndex X T n w hw).val = _
        rw [Nat.le_zero.mp hi, uniformItoTime_zero]
      rw [hzero, NNReal.coe_zero, ht, NNReal.coe_zero, zero_add]
      positivity
    · have htI : (τ : ℝ) ∈ Ioc 0 (T : ℝ) := ⟨show (0 : ℝ≥0) < τ from zero_lt_iff.mpr ht, hτ⟩
      obtain ⟨j, _, hj⟩ := uniformItoTime_cover T n htI
      have he := (mem_collisionObservationEvent_iff X (uniformItoTime T n (j + 1)) w hc).mpr
        ⟨τ, hj.2, hcol⟩
      have hgi := uniformItoTime_mono T n (firstGridCollisionIndex_le X T n w hw (j + 1) he)
      calc
        (g n : ℝ) ≤ (uniformItoTime T n (j + 1) : ℝ) := hgi
        _ = (uniformItoTime T n j : ℝ) + (T : ℝ) / ((n : ℝ) + 1) := uniformItoTime_next T n j
        _ ≤ _ := add_le_add hj.1.le le_rfl
  have hd (n : ℕ) : dist (g n) τ ≤ (T : ℝ) / ((n : ℝ) + 1) := by
    have hlo' : (τ : ℝ) ≤ (g n : ℝ) := hlo n
    rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo')]
    linarith only [hhi n]
  have hlim : Tendsto (fun n : ℕ => (T : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (T : ℝ)
  exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) hd hlim)

/-- A bounded terminal test with a continuous transition expectation
vanishing at every tie cancels on the collision event. The only Markov input
is the identity on deterministic-time past events. -/
theorem setIntegral_collisionObservationEvent_eq_zero [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (X : ℝ≥0 → Ω → Fin N → ℝ)
    (ℱ : Filtration ℝ≥0 mΩ) (hX : ∀ s, Measurable[ℱ s] (X s))
    (hcont : ∀ᵐ w ∂μ, Continuous (fun s => X s w)) (T : ℝ≥0)
    (f : (Fin N → ℝ) →ᵇ ℝ) (Q : ℝ≥0 × (Fin N → ℝ) → ℝ)
    (hQ : Continuous Q) (hQbound : ∀ p, ‖Q p‖ ≤ ‖f‖)
    (hMarkov : ∀ s t (A : Set Ω), MeasurableSet[ℱ s] A →
      (∫ w in A, f (X (s + t) w) ∂μ) = ∫ w in A, Q (t, X s w) ∂μ)
    (hTie : ∀ t y, (∃ i j : Fin N, i ≠ j ∧ y i = y j) → Q (t, y) = 0) :
    (∫ w in collisionObservationEvent X T, f (X T w) ∂μ) = 0 := by
  classical
  let E (n : ℕ) (k : Fin (n + 2)) := firstGridCollisionEvent X T n k
  let g (n : ℕ) (k : Fin (n + 2)) := uniformItoTime T n k
  let H (n : ℕ) (k : Fin (n + 2)) (w : Ω) := Q (T - g n k, X (g n k) w)
  let F (n : ℕ) (w : Ω) := ∑ k : Fin (n + 2), (E n k).indicator (H n k) w
  have hE (n) (k : Fin (n + 2)) : MeasurableSet[ℱ (g n k)] (E n k) :=
    measurableSet_firstGridCollisionEvent X ℱ hX T n k
  have hmE (n) (k : Fin (n + 2)) : MeasurableSet (E n k) := ℱ.le (g n k) _ (hE n k)
  have hmX (s) : Measurable (X s) := (hX s).mono (ℱ.le s) le_rfl
  have hmH (n) (k : Fin (n + 2)) : Measurable (H n k) :=
    hQ.measurable.comp (measurable_const.prodMk (hmX (g n k)))
  have hIntH (n) (k : Fin (n + 2)) : Integrable (H n k) μ :=
    (integrable_const ‖f‖).mono' (hmH n k).aestronglyMeasurable (ae_of_all _ fun w => hQbound _)
  have hIntf : Integrable (fun w => f (X T w)) μ :=
    (integrable_const ‖f‖).mono' (f.continuous.measurable.comp (hmX T)).aestronglyMeasurable
      (ae_of_all _ fun w => f.norm_coe_le_norm (X T w))
  have hFin (w : Ω) (hw : w ∈ collisionObservationEvent X T) (n : ℕ) :
      F n w = H n (firstGridCollisionIndex X T n w hw) w := by
    let k := firstGridCollisionIndex X T n w hw
    have hk : w ∈ E n k := mem_firstGridCollisionIndex_event X T n w hw
    change (∑ j : Fin (n + 2), (E n j).indicator (H n j) w) = H n k w
    rw [Finset.sum_eq_single k]
    · exact indicator_of_mem hk _
    · intro j _ hj
      exact indicator_of_notMem (fun hjw => Set.disjoint_left.mp
        (pairwiseDisjoint_firstGridCollisionEvent X T n hj) hjw hk) _
    · simp
  have hFout (w : Ω) (hw : w ∉ collisionObservationEvent X T) (n : ℕ) : F n w = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    exact indicator_of_notMem (fun hk => hw (firstGridCollisionEvent_subset X T n k hk)) _
  have hmF (n : ℕ) : AEStronglyMeasurable (F n) μ :=
    (Finset.measurable_fun_sum _ fun k _ => (hmH n k).indicator (hmE n k)).aestronglyMeasurable
  have hbF (n : ℕ) : ∀ᵐ w ∂μ, ‖F n w‖ ≤ ‖f‖ := ae_of_all _ fun w => by
    by_cases hw : w ∈ collisionObservationEvent X T
    · rw [hFin w hw]
      exact hQbound _
    · rw [hFout w hw, norm_zero]
      exact norm_nonneg f
  have hInt (n : ℕ) : (∫ w, F n w ∂μ) = ∫ w in collisionObservationEvent X T, f (X T w) ∂μ := by
    calc
      (∫ w, F n w ∂μ) = ∑ k : Fin (n + 2), ∫ w, (E n k).indicator (H n k) w ∂μ :=
        integral_finsetSum _ (fun k _ => (hIntH n k).indicator (hmE n k))
      _ = ∑ k : Fin (n + 2), ∫ w in E n k, f (X T w) ∂μ := by
        apply Finset.sum_congr rfl
        intro k _
        rw [integral_indicator (hmE n k)]
        have h := hMarkov (g n k) (T - g n k) (E n k) (hE n k)
        have hg : g n k ≤ T := uniformItoTime_le T n k (Nat.le_of_lt_succ k.isLt)
        rw [add_tsub_cancel_of_le hg] at h
        exact h.symm
      _ = _ := by
        rw [← iUnion_firstGridCollisionEvent X T n]
        exact (integral_iUnion_fintype (hmE n) (pairwiseDisjoint_firstGridCollisionEvent X T n)
          (fun _ => hIntf.integrableOn)).symm
  have hlim : ∀ᵐ w ∂μ, Tendsto (fun n => F n w) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hcont] with w hwc
    by_cases hw : w ∈ collisionObservationEvent X T
    · obtain ⟨τ, hτ, hcol, hmin⟩ := exists_earliestCollision X T w hwc hw
      let r (n : ℕ) := g n (firstGridCollisionIndex X T n w hw)
      have hr : Tendsto r atTop (𝓝 τ) := tendsto_firstGridCollisionTime X T w hwc hw hτ hcol hmin
      have hdelay : Continuous (fun u : ℝ≥0 => T - u) := by
        simp only [NNReal.sub_def]
        exact continuous_real_toNNReal.comp (continuous_const.sub continuous_subtype_val)
      have hpair : Tendsto (fun n => (T - r n, X (r n) w)) atTop (𝓝 (T - τ, X τ w)) :=
        ((hdelay.tendsto τ).comp hr).prodMk_nhds ((hwc.tendsto τ).comp hr)
      have hval : Tendsto (fun n => Q (T - r n, X (r n) w)) atTop (𝓝 (Q (T - τ, X τ w))) :=
        (hQ.tendsto _).comp hpair
      rw [hTie _ _ hcol] at hval
      simpa only [hFin w hw] using hval
    · simpa only [hFout w hw] using (tendsto_const_nhds (x := (0 : ℝ)) (f := (atTop : Filter ℕ)))
  have hD := tendsto_integral_of_dominated_convergence (fun _ => ‖f‖) hmF (integrable_const _) hbF hlim
  have hD' : Tendsto (fun _ : ℕ => ∫ w in collisionObservationEvent X T, f (X T w) ∂μ) atTop (𝓝 0) := by
    simpa only [hInt, integral_zero] using hD
  exact tendsto_nhds_unique tendsto_const_nhds hD'

/-- Collision cancellation for the independent affine product. An
alternating test supplies `hTie` by exchanging the tied coordinates. -/
theorem setIntegral_independentAffineProcess_collision_eq_zero [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (D : SourceBrownianBasis 1 Ω P) (b : ℝ)
    (x : Fin N → ℝ) (T : ℝ≥0) (f : (Fin N → ℝ) →ᵇ ℝ)
    (hTie : ∀ (t : ℝ≥0) (y : Fin N → ℝ), (∃ i j : Fin N, i ≠ j ∧ y i = y j) →
      (∫ z, f z ∂Measure.pi (fun i => scalarAffineTransitionKernel D b t (y i))) = 0) :
    (∫ w in collisionObservationEvent (independentAffineProcess D b x) T,
      f (independentAffineProcess D b x T w) ∂Measure.pi (fun _ : Fin N => P)) = 0 := by
  let μ := Measure.pi (fun _ : Fin N => P)
  let Q (p : ℝ≥0 × (Fin N → ℝ)) :=
    ∫ z, f z ∂Measure.pi (fun i => scalarAffineTransitionKernel D b p.1 (p.2 i))
  have he (p : ℝ≥0 × (Fin N → ℝ)) : Q p =
      ∫ w, f (independentAffineProcess D b p.2 p.1 w) ∂μ := by
    change (∫ z, f z ∂Measure.pi (fun i => scalarAffineTransitionKernel D b p.1 (p.2 i))) = _
    rw [← map_independentAffineProcess_eq_pi_transition D b p.2 p.1]
    exact integral_map (measurable_independentAffineProcess D b p.2 p.1).aemeasurable
      f.continuous.aestronglyMeasurable
  have hQ : Continuous Q := by
    change Continuous (fun p : ℝ≥0 × (Fin N → ℝ) => Q p)
    simp_rw [he]
    exact continuous_independentAffine_expectation D b f
  refine setIntegral_collisionObservationEvent_eq_zero μ (independentAffineProcess D b x)
    (independentAffineDriverFiltration D N) (measurable_independentAffineProcess_natural D b x)
    (ae_continuous_independentAffineProcess D b x) T f Q hQ ?_ ?_ hTie
  · intro p
    rw [he]
    have h := norm_integral_le_of_norm_le_const (μ := μ)
      (ae_of_all _ fun w => f.norm_coe_le_norm (independentAffineProcess D b p.2 p.1 w))
    simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using h
  · intro s t A hA
    exact setIntegral_independentAffineProcess_markov D b x s t hA f.continuous.measurable
      ⟨‖f‖, f.norm_coe_le_norm⟩

end ISDE.Finite
