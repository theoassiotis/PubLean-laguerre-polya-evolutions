module

public import OrbitalBeta.Foundations.OVPowerSums

/-! Deterministic convergence of normalized signed row points away from zero.
Tests may be real or complex valued, or take values in any normed additive
commutative group. No interlacing or compact-support hypothesis is needed. -/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology BigOperators
namespace OrbitalBeta.Foundations
open Draft

/-- One converging ordered coordinate controls the entire remaining tail. -/
theorem exists_uniform_small_ordered_tail
    {u : ℕ → ℕ → ℝ} {v : ℕ → ℝ}
    (hu : ∀ n k, 0 ≤ u n k) (hanti : ∀ n, Antitone (u n))
    (hv : ∀ k, 0 ≤ v k) (hvanti : Antitone v)
    (hvzero : Tendsto v atTop (𝓝 0))
    (hpoint : ∀ k, Tendsto (fun n => u n k) atTop (𝓝 (v k)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K, (∀ k, K ≤ k → |v k| < ε) ∧
      ∀ᶠ n in atTop, ∀ k, K ≤ k → |u n k| < ε := by
  obtain ⟨K, hK⟩ := (hvzero.eventually (gt_mem_nhds hε)).exists
  refine ⟨K, fun k hk => ?_, ?_⟩
  · rw [abs_of_nonneg (hv k)]
    exact (hvanti hk).trans_lt hK
  · filter_upwards [(hpoint K).eventually (gt_mem_nhds hK)] with n hn
    intro k hk
    rw [abs_of_nonneg (hu n k)]
    exact (hanti n hk).trans_lt hn

/-- A test vanishing near zero has finite support along any sequence tending
to zero. In particular its infinite sum has an actual finite-sum meaning. -/
theorem exists_test_tail_zero_of_tendsto_zero {E : Type*} [Zero E]
    {v : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 0)) (f : ℝ → E)
    (hzero : ∃ ε > 0, ∀ x, |x| < ε → f x = 0) :
    ∃ K, ∀ k, K ≤ k → f (v k) = 0 := by
  obtain ⟨ε, hε, hf⟩ := hzero
  have hsmall : ∀ᶠ k in atTop, |v k| < ε := by
    simpa only [Real.dist_eq, sub_zero] using (Metric.tendsto_nhds.mp hv) ε hε
  exact eventually_atTop.mp (hsmall.mono fun k hk => hf (v k) hk)

theorem summable_test_of_tendsto_zero {E : Type*} [NormedAddCommGroup E]
    {v : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 0)) (f : ℝ → E)
    (hzero : ∃ ε > 0, ∀ x, |x| < ε → f x = 0) :
    Summable (fun k => f (v k)) := by
  obtain ⟨K, hK⟩ := exists_test_tail_zero_of_tendsto_zero hv f hzero
  exact summable_of_ne_finset_zero (s := Finset.range K) (fun k hk =>
    hK k (Nat.le_of_not_lt (by simpa only [Finset.mem_range] using hk)))

/-- Continuous tests vanishing near zero reduce to one fixed finite head,
uniformly for all sufficiently late rows. -/
theorem tendsto_sum_range_test_away_zero {E : Type*} [NormedAddCommGroup E]
    {u : ℕ → ℕ → ℝ} {v : ℕ → ℝ}
    (hu : ∀ n k, 0 ≤ u n k) (hanti : ∀ n, Antitone (u n))
    (hv : ∀ k, 0 ≤ v k) (hvanti : Antitone v)
    (hvzero : Tendsto v atTop (𝓝 0))
    (hpoint : ∀ k, Tendsto (fun n => u n k) atTop (𝓝 (v k)))
    (f : ℝ → E) (hf : Continuous f)
    (hzero : ∃ ε > 0, ∀ x, |x| < ε → f x = 0) :
    Tendsto (fun n => ∑ k ∈ Finset.range (n+1), f (u n k)) atTop
      (𝓝 (∑' k, f (v k))) := by
  obtain ⟨ε, hε, hfzero⟩ := hzero
  obtain ⟨K, hK, htail⟩ := exists_uniform_small_ordered_tail hu hanti hv hvanti hvzero hpoint ε hε
  have hboundary (k : ℕ) (hk : K ≤ k) : f (v k) = 0 := hfzero _ (hK k hk)
  rw [tsum_eq_sum (s := Finset.range K) (fun k hk =>
    hboundary k (Nat.le_of_not_lt (by simpa only [Finset.mem_range] using hk)))]
  have hhead : Tendsto (fun n => ∑ k ∈ Finset.range K, f (u n k)) atTop
      (𝓝 (∑ k ∈ Finset.range K, f (v k))) :=
    tendsto_finsetSum _ (fun k _ => (hf.tendsto (v k)).comp (hpoint k))
  apply hhead.congr'
  filter_upwards [htail, eventually_ge_atTop K] with n hn hKn
  apply Finset.sum_subset (Finset.range_mono (show K ≤ n+1 by omega))
  intro k _ hk
  exact hfzero _ (hn k (Nat.le_of_not_lt (by simpa only [Finset.mem_range] using hk)))

/-- Exact sign splitting of normalized row tests, preserving multiplicities.
The zero value is not counted twice because the test vanishes there. -/
theorem sum_normalized_test_eq_alphaAt {E : Type*} [AddCommMonoid E]
    (a : Draft.Array) (n : ℕ) (f : ℝ → E) (hfzero : f 0 = 0) :
    (∑ j : Fin (n+1), f ((a n).val j / (n+1 : ℕ))) =
      (∑ k ∈ Finset.range (n+1), f (alphaPlusAt a n k)) +
        ∑ k ∈ Finset.range (n+1), f (-alphaMinusAt a n k) := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => f (alphaPlusAt a n k)),
    ← Fin.sum_univ_eq_sum_range (fun k => f (-alphaMinusAt a n k))]
  have hm : (∑ k : Fin (n+1), f (-alphaMinusAt a n k)) =
      ∑ k : Fin (n+1), f (-(max (-(a n).val k) 0 / (n+1 : ℕ))) := by
    simpa only [alphaMinusAt, dite_eq_left (Fin.is_lt _), Fin.revPerm_apply, Fin.rev,
      Nat.add_sub_add_right] using
      (Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin (n+1)))
        (fun k => f (-(max (-(a n).val k) 0 / (n+1 : ℕ)))))
  rw [hm, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [alphaPlusAt, dite_eq_left j.is_lt]
  by_cases hj : 0 ≤ (a n).val j
  · simp [max_eq_left hj, max_eq_right (neg_nonpos.mpr hj), hfzero]
  · simp [max_eq_right (le_of_not_ge hj), max_eq_left (neg_nonneg.mpr (le_of_not_ge hj)),
      neg_div, hfzero]

/-- Both signed boundary test sequences vanish beyond one finite cutoff. -/
theorem boundary_point_test_tail_zero {E : Type*} [Zero E]
    (ω : Omega) (f : ℝ → E)
    (hzero : ∃ ε > 0, ∀ x, |x| < ε → f x = 0) :
    ∃ K, ∀ k, K ≤ k → f (ω.alphaPlus k) = 0 ∧ f (-ω.alphaMinus k) = 0 := by
  obtain ⟨Kp, hp⟩ := exists_test_tail_zero_of_tendsto_zero
    (tendsto_zero_of_nonneg_square_summable ω.plus_nonneg ω.plus_sq_summable) f hzero
  have hmzero : Tendsto (fun k => -ω.alphaMinus k) atTop (𝓝 0) := by
    simpa only [neg_zero] using
      (tendsto_zero_of_nonneg_square_summable ω.minus_nonneg ω.minus_sq_summable).neg
  obtain ⟨Km, hm⟩ := exists_test_tail_zero_of_tendsto_zero hmzero f hzero
  exact ⟨max Kp Km, fun k hk =>
    ⟨hp k ((le_max_left _ _).trans hk), hm k ((le_max_right _ _).trans hk)⟩⟩

theorem summable_boundary_point_tests {E : Type*} [NormedAddCommGroup E]
    (ω : Omega) (f : ℝ → E)
    (hzero : ∃ ε > 0, ∀ x, |x| < ε → f x = 0) :
    Summable (fun k => f (ω.alphaPlus k)) ∧ Summable (fun k => f (-ω.alphaMinus k)) := by
  obtain ⟨K, hK⟩ := boundary_point_test_tail_zero ω f hzero
  constructor
  · exact summable_of_ne_finset_zero (s := Finset.range K) (fun k hk =>
      (hK k (Nat.le_of_not_lt (by simpa only [Finset.mem_range] using hk))).1)
  · exact summable_of_ne_finset_zero (s := Finset.range K) (fun k hk =>
      (hK k (Nat.le_of_not_lt (by simpa only [Finset.mem_range] using hk))).2)

/-- O-V convergence implies convergence of normalized signed point
configurations tested away from zero, at raw rank `N=n+1`.
The two boundary sums are genuinely summable (indeed finitely supported). -/
theorem tendsto_normalized_point_test_of_ovLimit {E : Type*} [NormedAddCommGroup E]
    {a : Draft.Array} {ω : Omega} (hω : OVLimit a ω)
    (f : ℝ → E) (hf : Continuous f)
    (hzero : ∃ ε > 0, ∀ x, |x| < ε → f x = 0) :
    Tendsto (fun n => ∑ j : Fin (n+1), f ((a n).val j / (n+1 : ℕ))) atTop
      (𝓝 ((∑' k, f (ω.alphaPlus k)) + ∑' k, f (-ω.alphaMinus k))) := by
  have hminuszero : ∃ ε > 0, ∀ x, |x| < ε → f (-x) = 0 := by
    obtain ⟨ε, hε, h⟩ := hzero
    exact ⟨ε, hε, fun x hx => h (-x) (by simpa only [abs_neg] using hx)⟩
  have hp := tendsto_sum_range_test_away_zero (alphaPlusAt_nonneg a) (alphaPlusAt_antitone a)
    ω.plus_nonneg ω.plus_antitone
    (tendsto_zero_of_nonneg_square_summable ω.plus_nonneg ω.plus_sq_summable)
    hω.1 f hf hzero
  have hm := tendsto_sum_range_test_away_zero (alphaMinusAt_nonneg a) (alphaMinusAt_antitone a)
    ω.minus_nonneg ω.minus_antitone
    (tendsto_zero_of_nonneg_square_summable ω.minus_nonneg ω.minus_sq_summable)
    hω.2.1 (fun x => f (-x)) (hf.comp continuous_neg) hminuszero
  have hf0 : f 0 = 0 := by
    obtain ⟨ε, hε, h⟩ := hzero
    exact h 0 (by simpa only [abs_zero] using hε)
  simpa only [sum_normalized_test_eq_alphaAt a _ f hf0] using hp.add hm

end OrbitalBeta.Foundations
