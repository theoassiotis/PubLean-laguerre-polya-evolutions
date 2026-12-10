module

public import LaguerreEvolution.Internal.SDEPairExpectationEnvelope
public import LaguerreEvolution.Internal.GeometricMartingaleControl
import Mathlib.Tactic

/-! Uniform increment control for fast approximations in an unbounded chamber.
Finite initial segments are padded with zero before applying Borel--Cantelli. -/

@[expose] public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
namespace LaguerreGeneral.Internal

lemma ae_eventually_norm_small_of_geometric_l1
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (F : ℕ → Ω → ℝ) (hF : ∀ k, Integrable (F k) P) (C : ℝ) (hC : 0 ≤ C)
    (he : ∀ k, (∫ ω, ‖F k ω‖ ∂P) ≤ C * (1 / 4 : ℝ) ^ k) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ‖F k ω‖ < (3 / 4 : ℝ) ^ k := by
  let A := fun k => {ω | (3 / 4 : ℝ) ^ k ≤ ‖F k ω‖}
  have hb := ae_eventually_notMem_of_geometric_probability A (Real.toNNReal C)
    (fun k => by
      rw [Real.coe_toNNReal _ hC]
      exact (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        (hF k).norm _).trans ((he k).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/4) (by norm_num : (1/4 : ℝ) ≤ 1/2) k) hC)))
  exact hb.mono fun _ h => h.mono fun _ hk => lt_of_not_ge hk

lemma lipschitz_prefix_drift_bound (n : ℕ) (b : (Fin n → ℝ) → Fin n → ℝ)
    (L : ℝ) (hL : 0 ≤ L) (hb : LipschitzWith (Real.toNNReal L) b)
    (X Y : ℝ≥0 → Fin n → ℝ) (hXc : Continuous X) (hYc : Continuous Y)
    (T t : ℝ≥0) (ht : t ≤ T) (i : Fin n) :
    ‖∫ r in Ioc (0 : ℝ) (t : ℝ), b (X r.toNNReal) i - b (Y r.toNNReal) i‖ ≤
      L * (∫ r in Ioc (0 : ℝ) (T : ℝ), ∑ j, |X r.toNNReal j - Y r.toNNReal j|) := by
  let U := fun r : ℝ => ∑ j, |X r.toNNReal j - Y r.toNNReal j|
  have hUc : Continuous U := continuous_finsetSum _ fun j _ =>
    ((((continuous_apply j).comp hXc).sub ((continuous_apply j).comp hYc)).abs).comp
      continuous_real_toNNReal
  have hUi (s : ℝ≥0) : IntegrableOn U (Ioc (0 : ℝ) (s : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le s.coe_nonneg).mp (hUc.intervalIntegrable 0 s)
  have hbc := (continuous_apply i).comp hb.continuous
  have hdc := (((hbc.comp hXc).sub (hbc.comp hYc)).norm).comp continuous_real_toNNReal
  have hdi : IntegrableOn (fun r : ℝ => ‖b (X r.toNNReal) i - b (Y r.toNNReal) i‖)
      (Ioc (0 : ℝ) (t : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).mp (hdc.intervalIntegrable 0 t)
  have hmono : (∫ r in Ioc (0 : ℝ) (t : ℝ), U r) ≤ ∫ r in Ioc (0 : ℝ) (T : ℝ), U r := by
    apply setIntegral_mono_set (hUi T)
      (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    exact Eventually.of_forall fun _ hr => ⟨hr.1,hr.2.trans ht⟩
  calc
    _ ≤ ∫ r in Ioc (0 : ℝ) (t : ℝ), ‖b (X r.toNNReal) i - b (Y r.toNNReal) i‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ r in Ioc (0 : ℝ) (t : ℝ), L * U r := by
      apply integral_mono hdi ((hUi t).const_mul L)
      intro r
      have h := (dist_le_pi_dist (b (X r.toNNReal)) (b (Y r.toNNReal)) i).trans
        (hb.dist_le_mul (X r.toNNReal) (Y r.toNNReal))
      rw [Real.dist_eq, Real.coe_toNNReal _ hL, ← Real.norm_eq_abs] at h
      exact h.trans (mul_le_mul_of_nonneg_left (finite_pi_dist_le_l1 n _ _) hL)
    _ = L * (∫ r in Ioc (0 : ℝ) (t : ℝ), U r) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hmono hL

set_option backward.isDefEq.respectTransparency false in
lemma laguerre_fast_family_uniform_increments
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (n : ℕ)
    (b : (Fin n → ℝ) → Fin n → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hb : LipschitzWith (Real.toNNReal L) b)
    (X : ℕ → ℝ≥0 → Ω → Fin n → ℝ)
    (hXc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t => X k t ω))
    (hL1 : ∀ (k : ℕ) (t : ℝ≥0), t ≤ ((k+1 : ℕ) : ℝ≥0) →
      (∫ ω, ∑ i, |X (k+1) t ω i - X k t ω i| ∂P) < (1/4 : ℝ)^k)
    (htime : ∀ (k : ℕ) (T : ℝ≥0),
      Integrable (fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ),
        ∑ i, |X (k+1) r.toNNReal ω i - X k r.toNNReal ω i|) P ∧
      (∫ ω, (∫ r in Ioc (0 : ℝ) (T : ℝ),
        ∑ i, |X (k+1) r.toNNReal ω i - X k r.toNNReal ω i|) ∂P) =
      ∫ r in Ioc (0 : ℝ) (T : ℝ), (∫ ω,
        ∑ i, |X (k+1) r.toNNReal ω i - X k r.toNNReal ω i| ∂P))
    (N : ℕ → Fin n → ℝ≥0 → Ω → ℝ)
    (hNm : ∀ k i, Martingale (N k i) ℱ P)
    (hNc : ∀ k i, ∀ᵐ ω ∂P, Continuous (fun t => N k i t ω))
    (hN2 : ∀ k i t, MemLp (N k i t) 2 P)
    (hEq : ∀ k i, ∀ᵐ ω ∂P, ∀ S, X (k+1) S ω i - X k S ω i =
      (∫ r in Ioc (0 : ℝ) (S : ℝ),
        b (X (k+1) r.toNNReal ω) i - b (X k r.toNNReal ω) i) + N k i S ω)
    (hNe : ∀ (k : ℕ) i (t : ℝ≥0), t ≤ ((k+1 : ℕ) : ℝ≥0) →
      (∫ ω, N k i t ω ^ 2 ∂P) < (1/4 : ℝ)^k) :
    ∀ (m : ℕ) (i : Fin n), ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∀ t ≤ (m : ℝ≥0),
      ‖X (k+2) t ω i - X (k+1) t ω i‖ ≤ 2 * (3/4 : ℝ)^k := by
  intro m i
  let M := fun k t ω => if m ≤ k then N k i t ω else 0
  have hMm (k) : Martingale (M k) ℱ P := by
    dsimp only [M]
    split_ifs with hk
    · exact hNm k i
    · exact martingale_zero ℝ ℱ P
  have hMc (k) : ∀ᵐ ω ∂P, Continuous (fun t => M k t ω) := by
    dsimp only [M]
    split_ifs with hk
    · exact hNc k i
    · exact Eventually.of_forall fun _ => continuous_const
  have hM2 (k) (t) : MemLp (M k t) 2 P := by
    dsimp only [M]
    split_ifs with hk
    · exact hN2 k i t
    · exact MemLp.zero
  have hlate (k : ℕ) (hk : m ≤ k) (t : ℝ≥0) (ht : t ≤ (m : ℝ≥0)) :
      t ≤ ((k+1 : ℕ) : ℝ≥0) := ht.trans (by exact_mod_cast hk.trans (Nat.le_succ k))
  have hMe (k : ℕ) (t : ℝ≥0) (ht : t ≤ (m : ℝ≥0)) :
      (∫ ω, M k t ω ^ 2 ∂P) ≤ 1 * (1/4 : ℝ)^k := by
    dsimp only [M]
    split_ifs with hk
    · simpa only [one_mul] using (hNe k i t (hlate k hk t ht)).le
    · simp only [zero_pow (by decide : 2 ≠ 0), integral_zero,one_mul]
      positivity
  have hnoise := ae_eventually_martingale_small_on_horizon ℱ M hMm hMc hM2
    (m : ℝ≥0) 1 (by norm_num) hMe
  let V := fun k ω => ∫ r in Ioc (0 : ℝ) (m : ℝ),
    ∑ j, |X (k+1) r.toNNReal ω j - X k r.toNNReal ω j|
  let F := fun k ω => if m ≤ k then L * V k ω else 0
  have hFn (k : ℕ) (ω) : 0 ≤ F k ω := by
    dsimp only [F,V]
    split_ifs with hk
    · exact mul_nonneg hL (integral_nonneg fun _ =>
        Finset.sum_nonneg fun _ _ => abs_nonneg _)
    · exact le_rfl
  have hFi (k : ℕ) : Integrable (F k) P := by
    dsimp only [F]
    split_ifs with hk
    · exact ((htime k m).1).const_mul L
    · exact integrable_zero _ _ _
  have hFe (k : ℕ) : (∫ ω, ‖F k ω‖ ∂P) ≤ (L * m) * (1/4 : ℝ)^k := by
    simp_rw [Real.norm_eq_abs,abs_of_nonneg (hFn k _)]
    dsimp only [F]
    split_ifs with hk
    · rw [integral_const_mul]
      change L * (∫ ω, (∫ r in Ioc (0 : ℝ) (m : ℝ),
        ∑ j, |X (k+1) r.toNNReal ω j - X k r.toNNReal ω j|) ∂P) ≤ _
      rw [show (m : ℝ) = ((m : ℝ≥0) : ℝ) by simp only [NNReal.coe_natCast],
        (htime k m).2]
      have hi := integral_mono_of_nonneg (μ := volume.restrict (Ioc (0 : ℝ) (m : ℝ)))
        (Eventually.of_forall fun _ => integral_nonneg fun _ =>
          Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (integrable_const ((1/4 : ℝ)^k)) (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          exact (hL1 k r.toNNReal (hlate k hk r.toNNReal
            (Real.toNNReal_le_iff_le_coe.mpr hr.2))).le)
      rw [setIntegral_const,Real.volume_real_Ioc_of_le (Nat.cast_nonneg m),sub_zero,
        smul_eq_mul] at hi
      exact (mul_le_mul_of_nonneg_left hi hL).trans_eq (by
        simp only [NNReal.coe_natCast]; ring)
    · simp only [integral_zero]
      positivity
  have hdrift := ae_eventually_norm_small_of_geometric_l1 F hFi (L * m) (by positivity) hFe
  filter_upwards [hdrift,hnoise,ae_all_iff.mpr (fun k => hEq k i),ae_all_iff.mpr hXc]
    with ω hFω hNω heq hxc
  have hadj : ∀ᶠ k in atTop, ∀ t ≤ (m : ℝ≥0),
      ‖X (k+1) t ω i - X k t ω i‖ ≤ 2 * (3/4 : ℝ)^k := by
    filter_upwards [hFω,hNω,eventually_ge_atTop m] with k hFk hNk hk t ht
    have hd := lipschitz_prefix_drift_bound n b L hL hb
      (fun t => X (k+1) t ω) (fun t => X k t ω) (hxc (k+1)) (hxc k)
      (m : ℝ≥0) t ht i
    have hdb : ‖∫ r in Ioc (0 : ℝ) (t : ℝ),
        b (X (k+1) r.toNNReal ω) i - b (X k r.toNNReal ω) i‖ ≤ F k ω := by
      simpa only [F,V,ite_eq_left hk,NNReal.coe_natCast] using hd
    have hnb : ‖N k i t ω‖ ≤ (3/4 : ℝ)^k := by
      simpa only [M,ite_eq_left hk] using hNk t ht
    rw [heq k t]
    calc
      _ ≤ ‖∫ r in Ioc (0 : ℝ) (t : ℝ),
        b (X (k+1) r.toNNReal ω) i - b (X k r.toNNReal ω) i‖ + ‖N k i t ω‖ := norm_add_le _ _
      _ ≤ F k ω + (3/4 : ℝ)^k := add_le_add hdb hnb
      _ ≤ ‖F k ω‖ + (3/4 : ℝ)^k := add_le_add (by
          simpa only [Real.norm_eq_abs] using le_abs_self (F k ω)) le_rfl
      _ ≤ _ := by linarith only [hFk]
  obtain ⟨K,hK⟩ := eventually_atTop.mp hadj
  apply eventually_atTop.mpr
  refine ⟨K,?_⟩
  intro k hk t ht
  have h := hK (k+1) (hk.trans (Nat.le_succ k)) t ht
  simp only [Nat.add_assoc,Nat.reduceAdd] at h
  apply h.trans
  rw [pow_succ]
  nlinarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3/4) k]

end LaguerreGeneral.Internal
