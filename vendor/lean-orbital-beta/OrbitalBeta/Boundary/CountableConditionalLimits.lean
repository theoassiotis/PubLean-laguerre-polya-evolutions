module

public import OrbitalBeta.Boundary.ExtremalConditionalLimits

/-! A single almost-everywhere convergent subsequence for countably many reverse
conditional expectations. The subsequence is chosen before the almost-everywhere
quantifier, by simultaneous finite error bounds and Borel-Cantelli. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
namespace OrbitalBeta
open Draft Foundations

/-- Countably many sequences converging in measure admit one common strict
subsequence converging almost everywhere in every coordinate. -/
theorem exists_common_subsequence_tendsto_ae {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoEMetricSpace E] (μ : Measure Ω) (f : ℕ → ℕ → Ω → E) (g : ℕ → Ω → E)
    (hfg : ∀ k, TendstoInMeasure μ (f k) atTop (g k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂μ, ∀ k : ℕ,
      Tendsto (fun n => f k (φ n) ω) atTop (𝓝 (g k ω)) := by
  classical
  let q : ℕ → ℕ := fun n => (Finset.range (n+1)).sup
    (fun k => ExistsSeqTendstoAe.seqTendstoAeSeqAux (hfg k) n)
  let φ : ℕ → ℕ := Nat.rec (q 0) (fun n prev => max (q (n+1)) (prev+1))
  have hφ : StrictMono φ := by
    apply strictMono_nat_of_lt_succ
    intro n
    exact lt_of_lt_of_le (Nat.lt_succ_self (φ n)) (le_max_right _ _)
  have hq (n : ℕ) : q n ≤ φ n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_left _ _
  have hbound (n k : ℕ) (hk : k ≤ n) :
      μ {ω | (2 : ℝ≥0∞)⁻¹ ^ n ≤ edist (f k (φ n) ω) (g k ω)} ≤
        (2 : ℝ≥0∞)⁻¹ ^ n := by
    apply Classical.choose_spec (ExistsSeqTendstoAe.exists_nat_measure_lt_two_inv (hfg k) n)
    exact (Finset.le_sup (f := fun k =>
      ExistsSeqTendstoAe.seqTendstoAeSeqAux (hfg k) n)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans (hq n)
  refine ⟨φ, hφ, ae_all_iff.mpr fun k => ?_⟩
  let S : ℕ → Set Ω := fun n => if k ≤ n then
    {ω | (2 : ℝ≥0∞)⁻¹ ^ n ≤ edist (f k (φ n) ω) (g k ω)} else ∅
  have hS (n : ℕ) : μ (S n) ≤ (2 : ℝ≥0∞)⁻¹ ^ n := by
    by_cases hn : k ≤ n
    · simpa only [S, ite_eq_left hn] using hbound n k hn
    · simp only [S, ite_eq_right hn, measure_empty, zero_le]
  have hsum : (∑' n, μ (S n)) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hS)
    simpa only [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
      using (ENNReal.ofNat_ne_top : (2 : ℝ≥0∞) ≠ ∞)
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  apply EMetric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := ENNReal.exists_inv_two_pow_lt hε.ne'
  have hev : ∀ᶠ n in atTop, edist (f k (φ n) ω) (g k ω) < ε := by
    filter_upwards [hω, eventually_ge_atTop k, eventually_ge_atTop N] with n hn hkn hNn
    have hbad : ¬ (2 : ℝ≥0∞)⁻¹ ^ n ≤ edist (f k (φ n) ω) (g k ω) := by
      simpa only [S, ite_eq_left hkn, Set.mem_ofPred_eq] using hn
    exact (not_le.mp hbad).trans_le ((pow_le_pow_of_le_one
      (by positivity) (by norm_num) hNn).trans hN.le)
  exact (eventually_atTop.mp hev)

theorem extremal_countable_condExp_tail_subsequence {K : Links} {M : Law}
    (hM : Extremal K M) (X : ℕ → Array → ℝ)
    (hX : ∀ k, MemLp (X k) 2 (M : Measure Array)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ a ∂(M : Measure Array), ∀ k : ℕ,
      Tendsto (fun n => (M : Measure Array)[X k | tailSigma (φ n)] a) atTop
        (𝓝 (∫ a, X k a ∂(M : Measure Array))) := by
  apply exists_common_subsequence_tendsto_ae (M : Measure Array)
    (fun k n => (M : Measure Array)[X k | tailSigma n])
    (fun k _ => ∫ a, X k a ∂(M : Measure Array))
  intro k
  have hlim := (extremal_condExp_tail_L2_limit hM (hX k)).1
  have hmeasure := tendstoInMeasure_of_tendsto_Lp hlim
  apply TendstoInMeasure.congr
    (fun n => MemLp.coeFn_toLp _) (MemLp.coeFn_toLp _) hmeasure

end OrbitalBeta
