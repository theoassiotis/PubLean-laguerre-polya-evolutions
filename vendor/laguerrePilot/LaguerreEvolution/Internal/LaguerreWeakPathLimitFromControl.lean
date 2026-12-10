module

public import LaguerreEvolution.Internal.LaguerreStrictInitialApproximation
public import LaguerreEvolution.Internal.GeometricMartingaleControl
public import LaguerreEvolution.Internal.VectorPicardGlobalLimit
import Mathlib.Tactic

/-! A common original-adapted continuous weak-start limit from the actual
synchronous L1 path control and energy estimates. No cube bound is used. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

lemma eventually_laguerre_strict_initial_rate (n : ℕ) :
    ∀ᶠ k in atTop, 2*(n : ℝ)^2*(1/16 : ℝ)^k ≤ (3/4 : ℝ)^k := by
  have ht : Tendsto (fun k : ℕ => (2*(n : ℝ)^2)*(1/12 : ℝ)^k) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/12)
        (by norm_num : (1/12 : ℝ) < 1)).const_mul (2*(n : ℝ)^2)
  filter_upwards [(tendsto_order.mp ht).2 1 (by norm_num)] with k hk
  have he : (1/16 : ℝ)^k = (1/12 : ℝ)^k*(3/4 : ℝ)^k := by rw [← mul_pow]; norm_num
  rw [he,mul_assoc]
  simpa only [one_mul,mul_assoc] using
    mul_le_mul_of_nonneg_right hk.le (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3/4) k)

set_option backward.isDefEq.respectTransparency false in
lemma laguerre_weak_start_path_limit_of_l1_control
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (n : ℕ) (x : Fin n → ℝ)
    (X : ℕ → ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : ∀ k, StronglyAdapted ℱ (X k))
    (hXc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t => X k t ω))
    (hX0 : ∀ k, X k 0 =ᵐ[P] fun _ω : Ω => laguerreStrictInitialState n x k)
    (hXstate : ∀ k, ∀ᵐ ω ∂P, ∀ t, (∀ i, 0 ≤ X k t ω i) ∧ Monotone (X k t ω))
    (M : ℕ → ℝ≥0 → Ω → ℝ) (hMm : ∀ k, Martingale (M k) ℱ P)
    (hMc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t => M k t ω))
    (hM2 : ∀ k t, MemLp (M k t) 2 P)
    (hpath : ∀ k, ∀ᵐ ω ∂P, ∀ T, (∑ i, |X (k+1) T ω i-X k T ω i|) ≤
      (∑ i, |X (k+1) 0 ω i-X k 0 ω i|)+M k T ω)
    (henergy : ∀ k T, (∫ ω, M k T ω^2 ∂P) ≤
      4*n*T*(∫ ω, ∑ i, |X (k+1) 0 ω i-X k 0 ω i| ∂P)) :
    ∃ Y : ℝ≥0 → Ω → Fin n → ℝ,
      Y = vectorPicardGlobalLimit X ∧ StronglyAdapted ℱ Y ∧ (Y 0 =ᵐ[P] fun _ω : Ω => x) ∧
      (∀ᵐ ω ∂P, Continuous (fun t => Y t ω) ∧ ∀ t,
        (∀ i, 0 ≤ Y t ω i) ∧ Monotone (Y t ω) ∧
        Tendsto (fun k => X k t ω) atTop (𝓝 (Y t ω))) ∧
      ∀ (m : ℕ) (i : Fin n), ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∀ t ≤ (m : ℝ≥0),
        ‖X (k+2) t ω i-X (k+1) t ω i‖ ≤ 2*(3/4 : ℝ)^k := by
  have hD0 (k : ℕ) : (∫ ω, ∑ i, |X (k+1) 0 ω i-X k 0 ω i| ∂P) ≤
      2*(n : ℝ)^2*(1/16 : ℝ)^k := by
    calc
      _ = ∫ _ω : Ω, ∑ i, |laguerreStrictInitialState n x (k+1) i-laguerreStrictInitialState n x k i| ∂P :=
        integral_congr_ae (by
          filter_upwards [hX0 (k+1),hX0 k] with ω hx hy
          simp only [hx,hy])
      _ = ∑ i, |laguerreStrictInitialState n x (k+1) i-laguerreStrictInitialState n x k i| := by
        simp only [integral_const,probReal_univ,one_smul]
      _ ≤ _ := laguerreStrictInitialState_adjacent_l1 n x k
  have hnoise (m : ℕ) : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∀ t ≤ (m : ℝ≥0),
      ‖M k t ω‖ ≤ (3/4 : ℝ)^k := by
    apply ae_eventually_martingale_small_on_horizon ℱ M hMm hMc hM2 (m : ℝ≥0)
      (8*(n : ℝ)^3*m) (by positivity)
    intro k t ht
    calc
      _ ≤ 4*n*t*(∫ ω, ∑ i, |X (k+1) 0 ω i-X k 0 ω i| ∂P) := henergy k t
      _ ≤ 4*n*t*(2*(n : ℝ)^2*(1/16 : ℝ)^k) := mul_le_mul_of_nonneg_left (hD0 k) (by positivity)
      _ = 8*(n : ℝ)^3*t*(1/16 : ℝ)^k := by ring
      _ ≤ 8*(n : ℝ)^3*m*(1/4 : ℝ)^k := by
        gcongr
        · exact ht
        · norm_num
  have hinc (m : ℕ) (i : Fin n) : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∀ t ≤ (m : ℝ≥0),
      ‖X (k+2) t ω i-X (k+1) t ω i‖ ≤ 2*(3/4 : ℝ)^k := by
    filter_upwards [hnoise m,ae_all_iff.mpr hpath,ae_all_iff.mpr hX0] with ω hn hp h0
    have hadj : ∀ᶠ k in atTop, ∀ t ≤ (m : ℝ≥0),
        ‖X (k+1) t ω i-X k t ω i‖ ≤ 2*(3/4 : ℝ)^k := by
      filter_upwards [hn,eventually_laguerre_strict_initial_rate n] with k hk hrate t ht
      rw [Real.norm_eq_abs]
      calc
        _ ≤ ∑ j, |X (k+1) t ω j-X k t ω j| := Finset.single_le_sum
          (fun j _ => abs_nonneg (X (k+1) t ω j-X k t ω j)) (Finset.mem_univ i)
        _ ≤ (∑ j, |X (k+1) 0 ω j-X k 0 ω j|)+M k t ω := hp k t
        _ = (∑ j, |laguerreStrictInitialState n x (k+1) j-laguerreStrictInitialState n x k j|)+M k t ω := by
          rw [h0 (k+1),h0 k]
        _ ≤ 2*(n : ℝ)^2*(1/16 : ℝ)^k+M k t ω :=
          add_le_add (laguerreStrictInitialState_adjacent_l1 n x k) le_rfl
        _ ≤ 2*(n : ℝ)^2*(1/16 : ℝ)^k+‖M k t ω‖ :=
          add_le_add le_rfl (by simpa only [Real.norm_eq_abs] using le_abs_self (M k t ω))
        _ ≤ _ := by linarith only [hrate,hk t ht]
    obtain ⟨K,hK⟩ := eventually_atTop.mp hadj
    apply eventually_atTop.mpr
    refine ⟨K,?_⟩
    intro k hk t ht
    have h := hK (k+1) (hk.trans (Nat.le_succ k)) t ht
    simp only [Nat.add_assoc,Nat.reduceAdd] at h
    apply h.trans
    rw [pow_succ]
    nlinarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3/4) k]
  let Y := vectorPicardGlobalLimit X
  have hcommon := vectorPicardGlobalLimit_common_paths n X hXc hinc
  have hYa : StronglyAdapted ℱ Y := vectorPicardGlobalLimit_stronglyAdapted ℱ n X hXa
  have hY0 : Y 0 =ᵐ[P] fun _ω : Ω => x := by
    filter_upwards [hcommon,ae_all_iff.mpr hX0] with ω hc h0
    have ht : Tendsto (fun k => X k 0 ω) atTop (𝓝 x) :=
      (tendsto_laguerreStrictInitialState n x).congr' (Eventually.of_forall fun k => (h0 k).symm)
    exact tendsto_nhds_unique (hc.2 0) ht
  refine ⟨Y,rfl,hYa,hY0,?_,hinc⟩
  filter_upwards [hcommon,ae_all_iff.mpr hXstate] with ω hc hs
  refine ⟨hc.1,?_⟩
  intro t
  have hi (i : Fin n) := ((continuous_apply i).tendsto _).comp (hc.2 t)
  refine ⟨(fun i => isClosed_Ici.mem_of_tendsto (hi i) (Eventually.of_forall fun k => (hs k t).1 i)),?_,hc.2 t⟩
  intro i j hij
  exact le_of_tendsto_of_tendsto (hi i) (hi j) (Eventually.of_forall fun k => (hs k t).2 hij)

end LaguerreGeneral.Internal
