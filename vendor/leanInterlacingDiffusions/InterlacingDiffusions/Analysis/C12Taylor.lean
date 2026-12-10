module

public import InterlacingDiffusions.Analysis.C12Jets
public import LaguerreEvolution.Internal.VectorTaylorMeshPath
public import LaguerreEvolution.Internal.VectorItoTaylorRemainder
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! The anisotropic Taylor step: time is only differentiated once; the spatial
quadratic estimate is uniform in the time parameter on compact rectangles. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology BigOperators NNReal

namespace InterlacingDiffusions.Analysis
namespace C12Jets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : ℝ → E → ℝ} (J : C12Jets F)

noncomputable def spatialRemainder (t : ℝ) (x y : E) : ℝ :=
  F t y - F t x - J.space t x (y - x) -
    (1 / 2 : ℝ) * J.hessian t x (y - x) (y - x)

lemma spatial_second_order_mean (t : ℝ) (x y : E) :
    ∃ s ∈ Ioo (0 : ℝ) 1,
      F t y - F t x - J.space t x (y - x) =
        (1 / 2 : ℝ) * J.hessian t (x + s • (y - x)) (y - x) (y - x) := by
  simpa only [J.space_eq_fderiv, J.hessian_eq_fderiv] using
    LaguerreGeneral.Internal.vector_taylor_second_order_mean (F t) (J.contDiff_space t) x y

set_option backward.isDefEq.respectTransparency false in
/-- The space Taylor estimate is uniform in time; only spatial convexity is used. -/
lemma spatialRemainder_uniform (A : Set ℝ) (K : Set E)
    (hA : IsCompact A) (hK : IsCompact K) (hconv : Convex ℝ K)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ A, ∀ x ∈ K, ∀ y ∈ K, dist x y < δ →
      ‖J.spatialRemainder t x y‖ ≤ ε * ‖y - x‖ ^ 2 := by
  have hu : UniformContinuousOn (Function.uncurry J.hessian) (A ×ˢ K) :=
    (hA.prod hK).uniformContinuousOn_of_continuous J.continuous_hessian.continuousOn
  obtain ⟨δ, hδ, hm⟩ := (Metric.uniformContinuousOn_iff (f := Function.uncurry J.hessian)).mp hu (2 * ε) (by positivity)
  refine ⟨δ, hδ, ?_⟩
  intro t ht x hx y hy hxy
  obtain ⟨s, hs, he⟩ := J.spatial_second_order_mean t x y
  let z := x + s • (y - x)
  have hz : z ∈ K := by
    have hz' := hconv hx hy (sub_nonneg.mpr hs.2.le) hs.1.le (sub_add_cancel 1 s)
    convert hz' using 1; module
  have hzx : dist z x < δ := by
    rw [dist_eq_norm]
    have hz' : z - x = s • (y - x) := by dsimp [z]; abel
    rw [hz', norm_smul, Real.norm_eq_abs, abs_of_pos hs.1]
    calc
      s * ‖y - x‖ ≤ ‖y - x‖ := mul_le_of_le_one_left (norm_nonneg _) hs.2.le
      _ < δ := by simpa only [dist_eq_norm, norm_sub_rev] using hxy
  have hmod : ‖J.hessian t z - J.hessian t x‖ ≤ 2 * ε := by
    have hm' := hm (t, z) ⟨ht, hz⟩ (t, x) ⟨ht, hx⟩ (by simpa using hzx)
    change dist (J.hessian t z) (J.hessian t x) < 2 * ε at hm'
    rw [dist_eq_norm (J.hessian t z) (J.hessian t x)] at hm'
    exact hm'.le
  have hr : J.spatialRemainder t x y = (1 / 2 : ℝ) *
      (J.hessian t z - J.hessian t x) (y - x) (y - x) := by
    dsimp only [spatialRemainder]
    rw [he]
    simp only [sub_apply]
    ring
  rw [hr, norm_mul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc
    _ ≤ (1 / 2 : ℝ) * (‖J.hessian t z - J.hessian t x‖ * ‖y - x‖ * ‖y - x‖) := by
      gcongr
      exact ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)))
    _ ≤ (1 / 2 : ℝ) * (2 * ε * ‖y - x‖ * ‖y - x‖) := by gcongr
    _ = _ := by ring

noncomputable def timeRemainder (s t : ℝ) (x y : E) : ℝ :=
  F t y - F s y - J.time s x * (t - s)

set_option backward.isDefEq.respectTransparency false in
lemma timeRemainder_bound (s t : ℝ) (x y : E) (hst : s ≤ t) (ε : ℝ)
    (hmod : ∀ r ∈ Icc s t, ‖J.time r y - J.time s x‖ ≤ ε) :
    ‖J.timeRemainder s t x y‖ ≤ ε * (t - s) := by
  have hd (r : ℝ) : HasDerivAt (fun r => F r y - J.time s x * r)
      (J.time r y - J.time s x) r :=
    by
      convert (J.hasDerivAt_time r y).sub ((hasDerivAt_id r).const_mul (J.time s x)) using 1
      · ext r; rfl
      · simp only [mul_one]
  have hb := (convex_Icc s t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ => (hd r).hasDerivWithinAt) hmod (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst)
  convert hb using 1
  · congr 1
    dsimp only [timeRemainder]
    ring
  · rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)]

/-- Uniform first-order time error with simultaneous small spatial increments. -/
lemma timeRemainder_uniform (A : Set ℝ) (K : Set E)
    (hA : IsCompact A) (hK : IsCompact K) (hconv : Convex ℝ A)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ A, ∀ t ∈ A, ∀ x ∈ K, ∀ y ∈ K,
      s ≤ t → dist s t < δ → dist x y < δ →
        ‖J.timeRemainder s t x y‖ ≤ ε * (t - s) := by
  have hu : UniformContinuousOn (Function.uncurry J.time) (A ×ˢ K) :=
    (hA.prod hK).uniformContinuousOn_of_continuous J.continuous_time.continuousOn
  obtain ⟨δ, hδ, hm⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  refine ⟨δ, hδ, ?_⟩
  intro s hs t ht x hx y hy hst hdt hdxy
  apply J.timeRemainder_bound s t x y hst ε
  intro r hr
  have hrA : r ∈ A := (hconv.ordConnected.out hs ht hr)
  have hdr : dist r s < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.1)]
    have hh : t - s < δ := by simpa [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hst)] using hdt
    linarith [hr.2]
  have hm' := hm (r, y) ⟨hrA, hy⟩ (s, x) ⟨hs, hx⟩ (by
    simpa only [Prod.dist_eq, max_lt_iff, dist_comm y x] using And.intro hdr hdxy)
  exact (show ‖J.time r y - J.time s x‖ < ε by simpa [dist_eq_norm] using hm').le

/-- The increment is split at (s,y), avoiding all mixed derivatives. -/
lemma increment_split (s t : ℝ) (x y : E) :
    F t y - F s x = J.time s x * (t - s) + J.space s x (y - x) +
      (1 / 2 : ℝ) * J.hessian s x (y - x) (y - x) +
        (J.timeRemainder s t x y + J.spatialRemainder s x y) := by
  dsimp only [timeRemainder, spatialRemainder]
  ring

noncomputable def meshRemainder (u : ℕ → ℝ) (v : ℕ → E) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N,
    (J.timeRemainder (u k) (u (k + 1)) (v k) (v (k + 1)) +
      J.spatialRemainder (u k) (v k) (v (k + 1)))

lemma meshRemainder_continuous :
    Continuous (fun p : (ℝ × E) × (ℝ × E) =>
      J.timeRemainder p.1.1 p.2.1 p.1.2 p.2.2 + J.spatialRemainder p.1.1 p.1.2 p.2.2) := by
  have htx : Continuous (fun p : (ℝ × E) × (ℝ × E) => (p.1.1, p.1.2)) := continuous_fst
  have hty : Continuous (fun p : (ℝ × E) × (ℝ × E) => (p.2.1, p.2.2)) := continuous_snd
  have hsy : Continuous (fun p : (ℝ × E) × (ℝ × E) => (p.1.1, p.2.2)) :=
    continuous_fst.fst.prodMk continuous_snd.snd
  have hv : Continuous (fun p : (ℝ × E) × (ℝ × E) => p.2.2 - p.1.2) :=
    continuous_snd.snd.sub continuous_fst.snd
  exact ((((J.continuous_value.comp hty).sub (J.continuous_value.comp hsy)).sub
    ((J.continuous_time.comp htx).mul (continuous_snd.fst.sub continuous_fst.fst))).add
    ((((J.continuous_value.comp hsy).sub (J.continuous_value.comp htx)).sub
      ((J.continuous_space.comp htx).clm_apply hv)).sub
        (continuous_const.mul (((J.continuous_hessian.comp htx).clm_apply hv).clm_apply hv))))

section Coordinates
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {G : ℝ → (ι → ℝ) → ℝ} (L : C12Jets G)

lemma mesh_identity (u : ℕ → ℝ) (v : ℕ → ι → ℝ) (N : ℕ) :
    G (u N) (v N) - G (u 0) (v 0) =
      (∑ k ∈ Finset.range N, L.time (u k) (v k) * (u (k + 1) - u k)) +
      (∑ k ∈ Finset.range N, ∑ i, (v (k + 1) i - v k i) * L.partial i (u k) (v k)) +
      (1 / 2 : ℝ) * (∑ k ∈ Finset.range N, ∑ i, ∑ j,
        (v (k + 1) i - v k i) * (v (k + 1) j - v k j) * L.secondPartial i j (u k) (v k)) +
      L.meshRemainder u v N := by
  rw [← Finset.sum_range_sub (fun k => G (u k) (v k)) N]
  simp only [meshRemainder, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [L.increment_split, LaguerreGeneral.Internal.finite_vector_linear_expansion,
    LaguerreGeneral.Internal.finite_vector_bilinear_expansion]
  simp only [«partial», secondPartial, Pi.sub_apply, Finset.mul_sum]

omit [DecidableEq ι] in
open LaguerreGeneral.Internal in
lemma meshRemainder_uniform_eventually_bound {Ω : Type*}
    (X : ℝ≥0 → Ω → ι → ℝ) (T : ℝ≥0) (ω : Ω)
    (hc : Continuous (fun t => X t ω)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      ‖L.meshRemainder (fun k => (uniformItoTime T n k : ℝ))
          (fun k => X (uniformItoTime T n k) ω) (n + 1)‖ ≤
        ε * ((T : ℝ) + ∑ k ∈ Finset.range (n + 1), ∑ i,
          (X (uniformItoTime T n (k + 1)) ω i - X (uniformItoTime T n k) ω i) ^ 2) := by
  classical
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_bound_of_continuousOn hc.continuousOn
  let K : Set (ι → ℝ) := Metric.closedBall 0 C
  have hx (n k : ℕ) (hk : k ≤ n + 1) : X (uniformItoTime T n k) ω ∈ K := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hC _ ⟨bot_le, uniformItoTime_le T n k hk⟩
  have ht (n k : ℕ) (hk : k ≤ n + 1) : (uniformItoTime T n k : ℝ) ∈ Icc 0 (T : ℝ) :=
    ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.mpr (uniformItoTime_le T n k hk)⟩
  obtain ⟨δs, hδs, hbs⟩ := L.spatialRemainder_uniform (Icc 0 (T : ℝ)) K
    isCompact_Icc (isCompact_closedBall _ _) (convex_closedBall _ _) ε hε
  obtain ⟨δt, hδt, hbt⟩ := L.timeRemainder_uniform (Icc 0 (T : ℝ)) K
    isCompact_Icc (isCompact_closedBall _ _) (convex_Icc _ _) ε hε
  have hw : Tendsto (fun n : ℕ => (T : ℝ) / (n + 1)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  filter_upwards [uniform_vector_path_increments_small X T ω hc δs hδs,
    uniform_vector_path_increments_small X T ω hc δt hδt,
    hw.eventually (gt_mem_nhds hδt)] with n hns hnt hnstep
  have hstep (k : ℕ) :
      (uniformItoTime T n (k + 1) : ℝ) - (uniformItoTime T n k : ℝ) = (T : ℝ) / (n + 1) := by
    rw [uniformItoTime_next]
    ring
  have hstepdist (k : ℕ) :
      dist (uniformItoTime T n k : ℝ) (uniformItoTime T n (k + 1) : ℝ) < δt := by
    rw [dist_comm, Real.dist_eq, hstep, abs_of_nonneg (by positivity : 0 ≤ (T : ℝ) / (n + 1))]
    exact hnstep
  have hsumtime : (∑ k ∈ Finset.range (n + 1),
      ((uniformItoTime T n (k + 1) : ℝ) - (uniformItoTime T n k : ℝ))) = T := by
    simpa only [uniformItoTime_last, uniformItoTime_zero, NNReal.coe_zero, sub_zero] using
      Finset.sum_range_sub (fun k => (uniformItoTime T n k : ℝ)) (n + 1)
  calc
    _ ≤ ∑ k ∈ Finset.range (n + 1),
        (‖L.timeRemainder (uniformItoTime T n k) (uniformItoTime T n (k + 1))
          (X (uniformItoTime T n k) ω) (X (uniformItoTime T n (k + 1)) ω)‖ +
        ‖L.spatialRemainder (uniformItoTime T n k)
          (X (uniformItoTime T n k) ω) (X (uniformItoTime T n (k + 1)) ω)‖) := by
      exact (norm_sum_le ..).trans (Finset.sum_le_sum fun k _ => norm_add_le _ _)
    _ ≤ ∑ k ∈ Finset.range (n + 1),
        (ε * ((uniformItoTime T n (k + 1) : ℝ) - (uniformItoTime T n k : ℝ)) +
          ε * ∑ i, (X (uniformItoTime T n (k + 1)) ω i - X (uniformItoTime T n k) ω i) ^ 2) := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' := Finset.mem_range.mp hk
      have hk1 : k + 1 ≤ n + 1 := Nat.succ_le_of_lt hk'
      apply add_le_add
      · exact hbt _ (ht n k hk'.le) _ (ht n (k + 1) hk1) _ (hx n k hk'.le) _ (hx n (k + 1) hk1)
          (NNReal.coe_le_coe.mpr (uniformItoTime_mono T n (Nat.le_succ k))) (hstepdist k) (hnt k hk')
      · exact (hbs _ (ht n k hk'.le) _ (hx n k hk'.le) _ (hx n (k + 1) hk1) (hns k hk')).trans
          (mul_le_mul_of_nonneg_left (finite_vector_norm_sq_le _) hε.le)
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsumtime, mul_add]

omit [DecidableEq ι] in
open LaguerreGeneral.Internal in
lemma meshRemainder_tendsto_of_quadratic_tendsto {Ω : Type*}
    (X : ℝ≥0 → Ω → ι → ℝ) (T : ℝ≥0) (ω : Ω)
    (hc : Continuous (fun t => X t ω)) (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (q : ℝ) (hq : Tendsto (fun n => ∑ k ∈ Finset.range (φ n + 1), ∑ i,
      (X (uniformItoTime T (φ n) (k + 1)) ω i - X (uniformItoTime T (φ n) k) ω i) ^ 2)
      atTop (nhds q)) :
    Tendsto (fun n => L.meshRemainder (fun k => (uniformItoTime T (φ n) k : ℝ))
      (fun k => X (uniformItoTime T (φ n) k) ω) (φ n + 1)) atTop (nhds 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let M : ℝ := (T : ℝ) + |q| + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hqM : q < M - T := by dsimp [M]; linarith only [le_abs_self q]
  have hr := hφ.eventually
    (L.meshRemainder_uniform_eventually_bound X T ω hc (ε / (2 * M)) (by positivity))
  filter_upwards [hr, hq.eventually (gt_mem_nhds hqM)] with n hn hqn
  rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs]
  calc
    _ ≤ ε / (2 * M) * _ := hn
    _ ≤ ε / (2 * M) * M := mul_le_mul_of_nonneg_left (by linarith only [hqn]) (by positivity)
    _ = ε / 2 := by field_simp
    _ < ε := by linarith only [hε]

omit [DecidableEq ι] in
open LaguerreGeneral.Internal in
lemma meshRemainder_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P]
    (X : ℝ≥0 → Ω → ι → ℝ) (hXm : ∀ t, StronglyMeasurable (X t))
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (T : ℝ≥0) (q : Ω → ℝ)
    (hQ : TendstoInMeasure P (fun n ω => ∑ k ∈ Finset.range (n + 1), ∑ i,
      (X (uniformItoTime T n (k + 1)) ω i - X (uniformItoTime T n k) ω i) ^ 2) atTop q) :
    TendstoInMeasure P (fun n ω => L.meshRemainder (fun k => (uniformItoTime T n k : ℝ))
      (fun k => X (uniformItoTime T n k) ω) (n + 1)) atTop (fun _ => 0) := by
  have hm (n : ℕ) : StronglyMeasurable (fun ω => L.meshRemainder
      (fun k => (uniformItoTime T n k : ℝ)) (fun k => X (uniformItoTime T n k) ω) (n + 1)) := by
    apply Finset.stronglyMeasurable_fun_sum
    intro k _
    exact L.meshRemainder_continuous.comp_stronglyMeasurable
      ((stronglyMeasurable_const.prodMk (hXm _)).prodMk
        (stronglyMeasurable_const.prodMk (hXm _)))
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (hm n).aestronglyMeasurable)).mpr
  intro ns hns
  obtain ⟨φ, hφ, hQa⟩ := (hQ.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [hQa, hXc] with ω hQω hc
  exact L.meshRemainder_tendsto_of_quadratic_tendsto X T ω hc (ns ∘ φ)
    (hns.comp hφ).tendsto_atTop (q ω) hQω

end Coordinates

end C12Jets
end InterlacingDiffusions.Analysis
