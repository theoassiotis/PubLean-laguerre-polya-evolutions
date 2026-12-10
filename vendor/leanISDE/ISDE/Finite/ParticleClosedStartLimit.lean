import ISDE.Finite.ParticleSameNoiseApproximation
import ISDE.StateTopology
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! A continuous adapted limit of simple starts on one Brownian basis.
This constructs the candidate at a closed start. Positive-time entrance and
the singular drift equation for this limit are separate obligations. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem compactUniformLimit_of_eventually_geometric_dist
    (z : ℕ → ℝ≥0 → Fin N → ℝ) (hc : ∀ n, Continuous (z n)) (T : ℝ≥0)
    (hs : ∀ᶠ n in atTop, ∀ t ≤ T, dist (z n t) (z (n+1) t) ≤ (2⁻¹:ℝ)^n) :
    TendstoUniformlyOn z (fun t => limUnder atTop fun n => z n t) atTop (Icc 0 T) := by
  let K := Icc (0:ℝ≥0) T
  letI : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let b (n : ℕ) : BoundedContinuousFunction K (Fin N → ℝ) :=
    BoundedContinuousFunction.mkOfCompact ⟨fun t : K => z n t, (hc n).comp continuous_subtype_val⟩
  obtain ⟨k,hk⟩ := eventually_atTop.mp hs
  have hC : CauchySeq (fun n : ℕ => b (n+k)) := by
    apply cauchySeq_of_dist_le_of_summable (fun n : ℕ => (2⁻¹:ℝ)^(n+k))
    · intro n
      apply (BoundedContinuousFunction.dist_le (by positivity)).mpr
      intro t
      change dist (z (n+k) t) (z (n.succ+k) t) ≤ _
      rw [show n.succ+k = n+k+1 by omega]
      exact hk (n+k) (by omega) t t.property.2
    · exact (summable_nat_add_iff k).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  obtain ⟨bLim, hblim⟩ := cauchySeq_tendsto_of_complete hC
  have hB : Tendsto b atTop (𝓝 bLim) := (tendsto_add_atTop_iff_nat k).mp hblim
  have hU := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hB
  apply tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr
  have he : (fun t : K => limUnder atTop fun n => z n t) = bLim := by
    funext t
    exact (hU.tendsto_at t).limUnder_eq
  change TendstoUniformly (fun n (t : K) => z n t) (fun t : K => limUnder atTop fun n => z n t) atTop
  rw [he]
  exact hU

private theorem eventually_two_indices {Q : ℕ × ℕ → Prop}
    (h : ∀ᶠ p in (atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ), Q p) :
    ∃ M : ℕ, ∀ p q : ℕ, M ≤ p → M ≤ q → Q (p,q) := by
  obtain ⟨a, ha, b, hb, hab⟩ := eventually_prod_iff.mp h
  obtain ⟨m, hm⟩ := eventually_atTop.mp ha
  obtain ⟨n, hn⟩ := eventually_atTop.mp hb
  exact ⟨max m n, fun p q hp hq => hab (hm p ((le_max_left ..).trans hp)) (hn q ((le_max_right ..).trans hq))⟩

set_option maxHeartbeats 1200000 in
/-- From any converging deterministic simple starts, a subsequence on a
common Brownian basis converges almost surely locally uniformly to an adapted
continuous closed-chamber process with the prescribed initial value. -/
theorem exists_subsequence_particleClosedStartLimit {D : SourceBrownianBasis N Ω P}
    {η : ℝ} (x : WFin N) (xn : ℕ → strictPositiveFiniteChamber N)
    (hxn : Tendsto (fun n => (xn n).val) atTop (𝓝 x.val))
    (X : ∀ n, StrictParticleSolution D η (xn n)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ Y : ℝ≥0 → Ω → Fin N → ℝ,
      StronglyAdapted D.filtration Y ∧
      ∀ᵐ w ∂P, Continuous (fun t => Y t w) ∧ Y 0 w = x.val ∧
        (∀ t, Antitone (Y t w) ∧ ∀ i, 0 ≤ Y t w i) ∧
        ∀ T : ℝ≥0, TendstoUniformlyOn (fun n t => (X (σ n)).X t w)
          (fun t => Y t w) atTop (Icc 0 T) := by
  let r (k : ℕ) : ℝ≥0 := (2⁻¹:ℝ≥0)^k
  let bad (k : ℕ) (n m : ℕ) :=
    {w | ∃ t ≤ (k:ℝ≥0), ((r k:ℝ)^2) ≤ unscaledParticleSquareDistance ((X n).X t w) ((X m).X t w)}
  have hSmall (k : ℕ) : ∃ M : ℕ, ∀ n m : ℕ, M ≤ n → M ≤ m →
      P (bad k n m) < (2⁻¹:ℝ≥0∞)^k := by
    have hd : 0 < (2⁻¹:ℝ≥0∞)^k :=
      pos_iff_ne_zero.mpr (pow_ne_zero k (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top))
    have hR : 0 < (r k)^2 := pow_pos (pow_pos (inv_pos.mpr (by norm_num)) k) 2
    have h := StrictParticleSolution.squareDistance_cauchyInProbability x xn hxn X hR k
    apply eventually_two_indices (Q := fun nm => P (bad k nm.1 nm.2) < (2⁻¹:ℝ≥0∞)^k)
    simpa only [bad, NNReal.coe_pow] using h.eventually (Iio_mem_nhds hd)
  choose m hm using hSmall
  let σ : ℕ → ℕ := fun n => Nat.rec (m 0) (fun k a => max (m (k+1)) (a+1)) n
  have hσm (n : ℕ) : m n ≤ σ n := by
    cases n with
    | zero => exact le_rfl
    | succ k => exact le_max_left _ _
  have hσ : StrictMono σ := strictMono_nat_of_lt_succ fun k =>
    (Nat.lt_succ_self (σ k)).trans_le (le_max_right (m (k+1)) _)
  let B (n : ℕ) := bad n (σ n) (σ (n+1))
  have hB (n : ℕ) : P (B n) ≤ (2⁻¹:ℝ≥0∞)^n :=
    (hm n _ _ (hσm n) ((hσm n).trans (hσ.le_iff_le.mpr (Nat.le_succ n)))).le
  have hBound : (∑' n : ℕ, (2⁻¹:ℝ≥0∞)^n) ≠ ∞ := by
    rw [ENNReal.tsum_geometric_two]
    exact ENNReal.ofNat_ne_top
  have hSum : (∑' n, P (B n)) ≠ ∞ := ne_top_of_le_ne_top hBound (ENNReal.tsum_le_tsum hB)
  let Y (t : ℝ≥0) (w : Ω) := limUnder atTop fun n => (X (σ n)).X t w
  have hYa : StronglyAdapted D.filtration Y := by
    intro t
    have hXa (n : ℕ) : StronglyMeasurable[D.filtration t] ((X (σ n)).X t) := (X (σ n)).adapted t
    let : MeasurableSpace Ω := D.filtration t
    exact StronglyMeasurable.limUnder hXa
  refine ⟨σ,hσ,Y,hYa,?_⟩
  filter_upwards [ae_eventually_notMem hSum, ae_all_iff.mpr (fun n => (X n).continuous),
    ae_all_iff.mpr (fun n => (X n).initial), ae_all_iff.mpr (fun n => (X n).strict)]
    with w hGood hCon hInit hStrict
  have hU (T : ℝ≥0) : TendstoUniformlyOn (fun n t => (X (σ n)).X t w)
      (fun t => Y t w) atTop (Icc 0 T) := by
    apply compactUniformLimit_of_eventually_geometric_dist _ (fun n => hCon (σ n)) T
    obtain ⟨K, hK⟩ := exists_nat_gt (T:ℝ)
    filter_upwards [hGood, eventually_ge_atTop K] with n hn hKn
    intro t ht
    have ht' : t ≤ (n:ℝ≥0) := ht.trans ((NNReal.coe_le_coe.mp
      (hK.le.trans (by exact_mod_cast hKn))))
    let p := (X (σ n)).X t w
    let q := (X (σ (n+1))).X t w
    have hlt : unscaledParticleSquareDistance p q < (r n:ℝ)^2 :=
      lt_of_not_ge fun h => hn ⟨t,ht',h⟩
    rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (show 0 ≤ (2⁻¹:ℝ)^n by positivity)]
    intro i
    change |p i-q i| ≤ (2⁻¹:ℝ)^n
    have hi : (p i-q i)^2 ≤ unscaledParticleSquareDistance p q :=
      Finset.single_le_sum (fun j _ => sq_nonneg (p j-q j)) (Finset.mem_univ i)
    have hri : |p i-q i| ≤ (r n:ℝ) := by
      by_contra! hneg
      have hb := pow_le_pow_left₀ (r n).coe_nonneg hneg.le 2
      rw [sq_abs] at hb
      exact (not_le_of_gt (hi.trans_lt hlt)) hb
    simpa only [r, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat] using hri
  have hYt (t : ℝ≥0) : Tendsto (fun n => (X (σ n)).X t w) atTop (𝓝 (Y t w)) :=
    (hU t).tendsto_at ⟨zero_le, le_rfl⟩
  refine ⟨?_,?_,?_,hU⟩
  · apply continuous_iff_continuousAt.mpr
    intro t
    have hN : Icc 0 (t+1) ∈ 𝓝 t := mem_of_superset (Iio_mem_nhds (by simp : t < t+1))
      fun u hu => ⟨zero_le, hu.le⟩
    exact ((hU (t+1)).continuousOn (Frequently.of_forall fun n => (hCon (σ n)).continuousOn)
      t ⟨zero_le, by simp⟩).continuousAt hN
  · have h0 : Tendsto (fun n => (X (σ n)).X 0 w) atTop (𝓝 x.val) :=
      (hxn.comp hσ.tendsto_atTop).congr fun n => (hInit (σ n)).symm
    exact tendsto_nhds_unique (hYt 0) h0
  · intro t
    apply isClosed_orderedNonnegative.mem_of_tendsto (hYt t)
    exact Eventually.of_forall fun n => ⟨(hStrict (σ n) t).1.antitone, fun i => ((hStrict (σ n) t).2 i).le⟩

end ISDE.Finite
