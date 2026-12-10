module

public import HuaPickrell.AdditivePaths
public import HuaPickrell.FiniteInvariant
public import LaguerreEvolution.Internal.VectorPicardGlobalLimit
public import LaguerreEvolution.Internal.LaguerreStrictInitialApproximation
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! Common-noise coincident-start limits for the additive Hua–Pickrell equation.
The canonical adapted limsup construction is reused from the pinned Laguerre
library; the weighted reciprocal estimates below use the actual HP drift. -/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace HuaPickrell.CoincidentStarts
open LaguerreGeneral.Internal
set_option backward.isDefEq.respectTransparency false

noncomputable def strictApprox {n : ℕ} (x : Chamber n) (k : ℕ) : Chamber n :=
  ⟨laguerreStrictInitialState n x.val k,
    (laguerreStrictInitialState_strictMono n x.val x.property k).monotone⟩

lemma strictApprox_strict {n : ℕ} (x : Chamber n) (k : ℕ) : Strict (strictApprox x k) :=
  laguerreStrictInitialState_strictMono n x.val x.property k

lemma strictApprox_tendsto {n : ℕ} (x : Chamber n) :
    Tendsto (strictApprox x) atTop (𝓝 x) :=
  tendsto_subtype_rng.mpr (tendsto_laguerreStrictInitialState n x.val)

lemma initial_energy_le {n : ℕ} (x : Chamber n) (k m : ℕ) (hkm : k ≤ m) :
    (∑ i, ((strictApprox x k).val i - (strictApprox x m).val i) ^ 2) ≤
      (n : ℝ) ^ 3 * ((1 / 16 : ℝ) ^ k) ^ 2 := by
  have hδ : 0 ≤ (1 / 16 : ℝ) ^ k - (1 / 16 : ℝ) ^ m :=
    sub_nonneg.mpr (pow_le_pow_of_le_one (by norm_num) (by norm_num) hkm)
  have hδle : (1 / 16 : ℝ) ^ k - (1 / 16 : ℝ) ^ m ≤ (1 / 16 : ℝ) ^ k :=
    sub_le_self _ (by positivity)
  calc
    _ ≤ ∑ _i : Fin n, ((n : ℝ) * (1 / 16 : ℝ) ^ k) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      have hi : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
      have hin : (i.val : ℝ) ≤ n := by exact_mod_cast i.isLt.le
      have hdiff : (strictApprox x k).val i - (strictApprox x m).val i =
          ((1 / 16 : ℝ) ^ k - (1 / 16 : ℝ) ^ m) * i.val := by
        unfold strictApprox laguerreStrictInitialState
        ring
      rw [hdiff]
      apply pow_le_pow_left₀ (mul_nonneg hδ hi)
      exact (mul_le_mul hδle hin hi (by positivity)).trans_eq (mul_comm _ _)
    _ = _ := by simp; ring

/-- Synchronous comparison directly for the additive solution contract. -/
theorem synchronous (s : ℂ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      (D : BrownianBasis n Ω μ) {x y : Chamber n} {X Y : Time → Ω → Chamber n},
      IsAdditiveHPSolution s D x X → IsAdditiveHPSolution s D y Y →
      ∀ᵐ ω ∂μ, ∀ t : Time, (∑ i, ((X t ω).val i - (Y t ω).val i) ^ 2) ≤
        (∑ i, (x.val i - y.val i) ^ 2) * Real.exp (C * (t : ℝ)) := by
  obtain ⟨C, hC, hcmp⟩ := additiveParticleDrift_synchronous s n
  refine ⟨C, hC, ?_⟩
  intro Ω _ μ _ D x y X Y hX hY
  filter_upwards [hX.initial, hY.initial, hX.continuous, hY.continuous,
    hX.driftIntegrable, hY.driftIntegrable, hX.equation, hY.equation, hX.strict, hY.strict]
    with ω hx0 hy0 hxc hyc hxi hyi hxe hye hxs hys
  have heq (t : Time) (i : Fin n) : (X t ω).val i - (Y t ω).val i =
      (X 0 ω).val i - (Y 0 ω).val i + ∫ r in (0 : ℝ)..(t : ℝ),
        additiveParticleDrift s i (X r.toNNReal ω) - additiveParticleDrift s i (Y r.toNNReal ω) := by
    rw [hx0, hy0, intervalIntegral.integral_sub (hxi t i) (hyi t i),
      intervalIntegral.integral_of_le t.coe_nonneg, intervalIntegral.integral_of_le t.coe_nonneg]
    linarith only [hxe t i, hye t i]
  have h := hcmp (fun t => X t ω) (fun t => Y t ω) hxc hyc (hxs.and hys)
    (fun t i => (hxi t i).sub (hyi t i)) heq
  simpa only [hx0, hy0] using h

lemma coordinate_pair_bound {n : ℕ} (x : Chamber n) (C : ℝ) (hC : 0 ≤ C)
    (X : ℕ → Time → Chamber n)
    (hcmp : ∀ k m (t : Time), (∑ i, ((X k t).val i - (X m t).val i) ^ 2) ≤
      (∑ i, ((strictApprox x k).val i - (strictApprox x m).val i) ^ 2) * Real.exp (C * (t : ℝ)))
    (T : Time) (k m : ℕ) (hkm : k ≤ m) (i : Fin n) (t : Time) (ht : t ≤ T) :
    ‖(X k t).val i - (X m t).val i‖ ≤
      Real.sqrt ((n : ℝ) ^ 3 * Real.exp (C * (T : ℝ))) * (1 / 16 : ℝ) ^ k := by
  have hsq : ((X k t).val i - (X m t).val i) ^ 2 ≤
      ((n : ℝ) ^ 3 * Real.exp (C * (T : ℝ))) * ((1 / 16 : ℝ) ^ k) ^ 2 := by
    calc
      _ ≤ ∑ j, ((X k t).val j - (X m t).val j) ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      _ ≤ _ := hcmp k m t
      _ ≤ ((n : ℝ) ^ 3 * ((1 / 16 : ℝ) ^ k) ^ 2) * Real.exp (C * (t : ℝ)) :=
        mul_le_mul_of_nonneg_right (initial_energy_le x k m hkm) (Real.exp_pos _).le
      _ ≤ ((n : ℝ) ^ 3 * ((1 / 16 : ℝ) ^ k) ^ 2) * Real.exp (C * (T : ℝ)) := by
        gcongr
      _ = _ := by ring
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤
    Real.sqrt ((n : ℝ) ^ 3 * Real.exp (C * (T : ℝ))) * (1 / 16 : ℝ) ^ k)).mp
  rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (by positivity)]
  exact hsq

lemma eventually_geometric_increments (B : ℝ) :
    ∀ᶠ k : ℕ in atTop, B * (1 / 16 : ℝ) ^ k ≤ 2 * (3 / 4 : ℝ) ^ k := by
  have ht : Tendsto (fun k : ℕ => B * (1 / 12 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 12)
        (by norm_num : (1 / 12 : ℝ) < 1)).const_mul B
  filter_upwards [(tendsto_order.mp ht).2 2 (by norm_num)] with k hk
  have he : (1 / 16 : ℝ) ^ k = (1 / 12 : ℝ) ^ k * (3 / 4 : ℝ) ^ k := by
    rw [← mul_pow]
    norm_num
  rw [he, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hk.le (by positivity)

/-- Strict solutions on one prescribed Brownian basis have a canonical strongly
adapted continuous chamber limit at every tied initial point. The bound is uniform
on every finite horizon; no completed-filtration modification is used. -/
theorem exists_common_noise_limit {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (s : ℂ) (D : BrownianBasis n Ω μ)
    (x : Chamber n) (X : ℕ → Time → Ω → Chamber n)
    (hX : ∀ k, IsAdditiveHPSolution s D (strictApprox x k) (X k)) :
    ∃ (C : ℝ) (Y : Time → Ω → Chamber n), 0 ≤ C ∧
      StronglyAdapted D.filtration Y ∧ (Y 0 =ᵐ[μ] fun _ => x) ∧
      ∀ᵐ ω ∂μ, Continuous (fun t => Y t ω) ∧
        (∀ t, Tendsto (fun k => X k t ω) atTop (𝓝 (Y t ω))) ∧
        ∀ (T : Time) k (i : Fin n) (t : Time), t ≤ T →
          ‖(X k t ω).val i - (Y t ω).val i‖ ≤
            Real.sqrt ((n : ℝ) ^ 3 * Real.exp (C * (T : ℝ))) * (1 / 16 : ℝ) ^ k := by
  classical
  obtain ⟨C, hC, hsync⟩ := synchronous s n
  have hcmp : ∀ᵐ ω ∂μ, ∀ k m (t : Time),
      (∑ i, ((X k t ω).val i - (X m t ω).val i) ^ 2) ≤
        (∑ i, ((strictApprox x k).val i - (strictApprox x m).val i) ^ 2) * Real.exp (C * (t : ℝ)) :=
    ae_all_iff.mpr fun k => ae_all_iff.mpr fun m => hsync D (hX k) (hX m)
  let V : ℕ → Time → Ω → Fin n → ℝ := fun k t ω => (X k t ω).val
  have hVa : ∀ k, StronglyAdapted D.filtration (V k) := fun k t =>
    continuous_subtype_val.comp_stronglyMeasurable ((hX k).adapted t)
  have hVc : ∀ k, ∀ᵐ ω ∂μ, Continuous (fun t => V k t ω) :=
    fun k => (hX k).continuous.mono fun _ hc => continuous_subtype_val.comp hc
  have hinc (m : ℕ) (i : Fin n) : ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, ∀ t ≤ (m : Time),
      ‖V (k + 2) t ω i - V (k + 1) t ω i‖ ≤ 2 * (3 / 4 : ℝ) ^ k := by
    filter_upwards [hcmp] with ω hω
    filter_upwards [eventually_geometric_increments
      (Real.sqrt ((n : ℝ) ^ 3 * Real.exp (C * (m : Time))))] with k hk
    intro t ht
    have hb := coordinate_pair_bound x C hC (fun k t => X k t ω) hω
      (m : Time) (k + 1) (k + 2) (by omega) i t ht
    have hp : (1 / 16 : ℝ) ^ (k + 1) ≤ (1 / 16 : ℝ) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)
    rw [norm_sub_rev]
    exact hb.trans ((mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg _)).trans hk)
  let Z := vectorPicardGlobalLimit V
  have hZa : StronglyAdapted D.filtration Z := vectorPicardGlobalLimit_stronglyAdapted D.filtration n V hVa
  have hcommon := vectorPicardGlobalLimit_common_paths n V hVc hinc
  let r : (Fin n → ℝ) → Chamber n :=
    Function.extend (Subtype.val : Chamber n → Fin n → ℝ) id (fun _ => x)
  have hr : Measurable r :=
    (measurableEmbedding_chamber_val n).measurable_extend measurable_id measurable_const
  have hrRow (y : Chamber n) : r y.val = y :=
    (measurableEmbedding_chamber_val n).injective.extend_apply _ _ _
  let Y := fun t ω => r (Z t ω)
  have hYa : StronglyAdapted D.filtration Y := fun t => by
    let _ : MeasurableSpace Ω := D.filtration t
    exact (hr.comp (hZa t).measurable).stronglyMeasurable
  have hYcommon : ∀ᵐ ω ∂μ, Continuous (fun t => Y t ω) ∧
      (∀ t, Tendsto (fun k => X k t ω) atTop (𝓝 (Y t ω))) ∧
      ∀ t, (Y t ω).val = Z t ω := by
    filter_upwards [hcommon] with ω hω
    have hmono (t : Time) : Monotone (Z t ω) := by
      intro i j hij
      exact le_of_tendsto_of_tendsto (((continuous_apply i).tendsto _).comp (hω.2 t))
        (((continuous_apply j).tendsto _).comp (hω.2 t))
        (Eventually.of_forall fun k => (X k t ω).property hij)
    have hval (t : Time) : (Y t ω).val = Z t ω := by
      let z : Chamber n := ⟨Z t ω, hmono t⟩
      exact congrArg Subtype.val (hrRow z)
    refine ⟨?_, ?_, hval⟩
    · apply Topology.IsEmbedding.subtypeVal.continuous_iff.mpr
      change Continuous (fun t => (Y t ω).val)
      simpa only [hval] using hω.1
    · intro t
      apply tendsto_subtype_rng.mpr
      rw [hval]
      exact hω.2 t
  have hY0 : Y 0 =ᵐ[μ] fun _ => x := by
    filter_upwards [hYcommon, ae_all_iff.mpr (fun k => (hX k).initial)] with ω hω h₀
    have hs : Tendsto (fun k => X k 0 ω) atTop (𝓝 x) :=
      (strictApprox_tendsto x).congr' (Eventually.of_forall fun k => (h₀ k).symm)
    exact tendsto_nhds_unique (hω.2.1 0) hs
  refine ⟨C, Y, hC, hYa, hY0, ?_⟩
  filter_upwards [hYcommon, hcmp] with ω hω hcmpω
  refine ⟨hω.1, hω.2.1, ?_⟩
  intro T k i t ht
  have hlim : Tendsto (fun m => ‖(X k t ω).val i - (X m t ω).val i‖) atTop
      (𝓝 ‖(X k t ω).val i - (Y t ω).val i‖) :=
    (tendsto_const_nhds.sub (((continuous_apply i).comp continuous_subtype_val).continuousAt.tendsto.comp
      (hω.2.1 t))).norm
  apply le_of_tendsto hlim
  exact eventually_atTop.mpr ⟨k, fun m hm => coordinate_pair_bound x C hC
    (fun k t => X k t ω) hcmpω T k m hm i t ht⟩

/-- Extended inverse-gap cost. Collisions have infinite cost, rather than the
real reciprocal convention `0⁻¹ = 0`. -/
noncomputable def gapCost {n : ℕ} (y : Chamber n) : ℝ≥0∞ :=
  ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (ENNReal.ofReal |y.val i - y.val j|)⁻¹

lemma continuous_gapCost (n : ℕ) : Continuous (@gapCost n) := by
  classical
  unfold gapCost
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  exact (ENNReal.continuous_ofReal.comp (((continuous_apply i).comp continuous_subtype_val).sub
    ((continuous_apply j).comp continuous_subtype_val)).abs).inv

lemma gapCost_eq_ofReal {n : ℕ} (y : Chamber n) (hy : Strict y) :
    gapCost y = ENNReal.ofReal (∑ i : Fin n, ∑ j : Fin n, 1 / |y.val i - y.val j|) := by
  classical
  unfold gapCost
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => by positivity))]
  apply Finset.sum_congr rfl
  intro i _
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity)]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  simp only [sub_self, abs_zero, div_zero, ENNReal.ofReal_zero, add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  have hne : y.val i - y.val j ≠ 0 := sub_ne_zero.mpr
    (hy.injective.ne (Finset.ne_of_mem_erase hj).symm)
  simpa only [one_div] using (ENNReal.ofReal_inv_of_pos (abs_pos.mpr hne)).symm

lemma strict_of_gapCost_lt_top {n : ℕ} {y : Chamber n} (hy : gapCost y < ∞) : Strict y := by
  classical
  intro i j hij
  apply lt_of_le_of_ne (y.property hij.le)
  intro heq
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.ne.symm, Finset.mem_univ _⟩
  have hterm : (ENNReal.ofReal |y.val i - y.val j|)⁻¹ ≤ gapCost y := by
    unfold gapCost
    apply le_trans (Finset.single_le_sum (f := fun j =>
      (ENNReal.ofReal |y.val i - y.val j|)⁻¹) (fun k _ => bot_le) hj)
    exact Finset.single_le_sum (f := fun i => ∑ j ∈ Finset.univ.erase i,
      (ENNReal.ofReal |y.val i - y.val j|)⁻¹) (fun k _ => bot_le) (Finset.mem_univ i)
  simp only [heq, sub_self, abs_zero, ENNReal.ofReal_zero, ENNReal.inv_zero] at hterm
  exact (not_le_of_gt hy) hterm

lemma gapCost_lt_top_iff {n : ℕ} (y : Chamber n) : gapCost y < ∞ ↔ Strict y := by
  constructor
  · exact strict_of_gapCost_lt_top
  · intro hy
    rw [gapCost_eq_ofReal y hy]
    exact ENNReal.ofReal_lt_top

/-- Pathwise Fatou estimate, applicable to each fixed noise sample. -/
theorem gapCost_lintegral_le_of_tendsto {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {n : ℕ} {X : ℕ → α → Chamber n} {Y : α → Chamber n}
    (hX : ∀ k, Measurable (X k))
    (hlim : ∀ᵐ a ∂ν, Tendsto (fun k => X k a) atTop (𝓝 (Y a)))
    {B : ℝ≥0∞} (hbound : ∀ k, ∫⁻ a, gapCost (X k a) ∂ν ≤ B) :
    ∫⁻ a, gapCost (Y a) ∂ν ≤ B := by
  calc
    _ = ∫⁻ a, liminf (fun k => gapCost (X k a)) atTop ∂ν :=
      lintegral_congr_ae (hlim.mono fun a ha =>
        ((continuous_gapCost n).continuousAt.tendsto.comp ha).liminf_eq.symm)
    _ ≤ liminf (fun k => ∫⁻ a, gapCost (X k a) ∂ν) atTop :=
      lintegral_liminf_le (fun k => (continuous_gapCost n).measurable.comp (hX k))
    _ ≤ B := liminf_le_of_frequently_le' (Eventually.of_forall hbound).frequently

/-- Finite extended inverse-gap occupation forces strictness almost everywhere. -/
theorem ae_strict_of_gapCost_integral_lt_top {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {n : ℕ} {Y : α → Chamber n} (hY : Measurable Y)
    (hfinite : ∫⁻ a, gapCost (Y a) ∂ν < ∞) : ∀ᵐ a ∂ν, Strict (Y a) :=
  (ae_lt_top ((continuous_gapCost n).measurable.comp hY) hfinite.ne).mono
    fun _ ha => strict_of_gapCost_lt_top ha

noncomputable def invGapSum {n : ℕ} (y : Chamber n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, 1 / |y.val i - y.val j|

lemma invGapSum_nonneg {n : ℕ} (y : Chamber n) : 0 ≤ invGapSum y := by
  unfold invGapSum
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity

lemma measurable_invGapSum (n : ℕ) : Measurable (@invGapSum n) := by
  unfold invGapSum
  apply Finset.measurable_sum
  intro i _
  apply Finset.measurable_sum
  intro j _
  exact measurable_const.div ((((continuous_apply i).comp continuous_subtype_val).sub
    ((continuous_apply j).comp continuous_subtype_val)).abs.measurable)

noncomputable def weightedReciprocal {n : ℕ} (y : Chamber n) : ℝ :=
  ∑ i : Fin n, (i.val : ℝ) * reciprocalDrift i y.val

noncomputable def weightedRemainder (s : ℂ) {n : ℕ} (y : Chamber n) : ℝ :=
  ∑ i : Fin n, (i.val : ℝ) * lampertiRemainder s n i y.val

lemma continuous_weightedRemainder (s : ℂ) (n : ℕ) :
    Continuous (@weightedRemainder s n) := by
  classical
  apply continuous_finsetSum
  intro i _
  obtain ⟨C, hC⟩ := exists_lipschitz_lampertiRemainder s n i
  exact continuous_const.mul (hC.continuous.comp continuous_subtype_val)

lemma exists_bound_weightedRemainder (s : ℂ) (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : Chamber n, |weightedRemainder s y| ≤ M := by
  classical
  choose M hM using exists_bound_lampertiRemainder s n
  refine ⟨∑ i : Fin n, (i.val : ℝ) * |M i|, by positivity, ?_⟩
  intro y
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left ((hM i y.val).trans (le_abs_self _)) (Nat.cast_nonneg _)

lemma intervalIntegrable_remainder {n : ℕ} {X : Time → Chamber n}
    (s : ℂ) (hX : Continuous X) (i : Fin n) (a b : ℝ) :
    IntervalIntegrable (fun r : ℝ => lampertiRemainder s n i (X r.toNNReal).val) volume a b := by
  obtain ⟨C, hC⟩ := exists_lipschitz_lampertiRemainder s n i
  exact (hC.continuous.comp (continuous_subtype_val.comp
    (hX.comp continuous_real_toNNReal))).intervalIntegrable a b

lemma intervalIntegrable_weightedReciprocal {n : ℕ} {X : Time → Chamber n}
    (s : ℂ) (hX : Continuous X) (t : Time)
    (hb : ∀ i, IntervalIntegrable (fun r : ℝ => additiveParticleDrift s i (X r.toNNReal))
      volume 0 (t : ℝ)) :
    IntervalIntegrable (fun r : ℝ => weightedReciprocal (X r.toNNReal)) volume 0 (t : ℝ) := by
  classical
  have hi (i : Fin n) : IntervalIntegrable (fun r : ℝ =>
      (i.val : ℝ) * reciprocalDrift i (X r.toNNReal).val) volume 0 (t : ℝ) := by
    have hrec := (hb i).sub (intervalIntegrable_remainder s hX i 0 t)
    simp only [additiveParticleDrift, add_sub_cancel_right] at hrec
    exact hrec.const_mul _
  convert IntervalIntegrable.sum Finset.univ (fun i _ => hi i) using 1
  ext r
  simp [weightedReciprocal]

/-- The positive index-weighted singular drift controls every reciprocal gap. -/
lemma integrableOn_invGapSum_of_additive {n : ℕ} {X : Time → Chamber n}
    (s : ℂ) (hX : Continuous X) (t : Time)
    (hb : ∀ i, IntervalIntegrable (fun r : ℝ => additiveParticleDrift s i (X r.toNNReal))
      volume 0 (t : ℝ))
    (hs : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Strict (X r.toNNReal)) :
    IntegrableOn (fun r : ℝ => invGapSum (X r.toNNReal)) (Ioc 0 (t : ℝ)) volume := by
  have hw := intervalIntegrable_weightedReciprocal s hX t hb
  have hwi : IntegrableOn (fun r : ℝ => weightedReciprocal (X r.toNNReal))
      (Ioc 0 (t : ℝ)) volume := hw.1
  apply hwi.mono' ((measurable_invGapSum n).comp
    (hX.comp continuous_real_toNNReal).measurable).aestronglyMeasurable
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioi_self :
    Ioc (0 : ℝ) (t : ℝ) ⊆ Ioi 0) hs] with r hr
  change ‖invGapSum (X r.toNNReal)‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (invGapSum_nonneg _)]
  exact sum_invAbsGap_le_weighted_reciprocal _ hr

noncomputable def weightedDisplacement {n : ℕ} (X : Time → Chamber n)
    (W : Time → Fin n → ℝ) (t : Time) : ℝ :=
  ∑ i : Fin n, (i.val : ℝ) * ((X t).val i - (X 0).val i - (W t i - W 0 i))

/-- Exact index-weighted equation, before the one-sided gap estimate. -/
theorem weightedReciprocal_integral_eq {n : ℕ} {X : Time → Chamber n}
    (s : ℂ) (hX : Continuous X) (W : Time → Fin n → ℝ) (t : Time)
    (hb : ∀ i, IntervalIntegrable (fun r : ℝ => additiveParticleDrift s i (X r.toNNReal))
      volume 0 (t : ℝ))
    (heq : ∀ i, (X t).val i = (X 0).val i + (W t i - W 0 i) +
      ∫ r in Ioc (0 : ℝ) (t : ℝ), additiveParticleDrift s i (X r.toNNReal)) :
    (∫ r in Ioc (0 : ℝ) (t : ℝ), weightedReciprocal (X r.toNNReal)) =
      weightedDisplacement X W t -
        ∫ r in Ioc (0 : ℝ) (t : ℝ), weightedRemainder s (X r.toNNReal) := by
  classical
  let ν := volume.restrict (Ioc (0 : ℝ) (t : ℝ))
  have hR (i : Fin n) : Integrable (fun r : ℝ =>
      lampertiRemainder s n i (X r.toNNReal).val) ν :=
    (intervalIntegrable_remainder s hX i 0 t).1
  have hS (i : Fin n) : Integrable (fun r : ℝ => reciprocalDrift i (X r.toNNReal).val) ν := by
    have h := (hb i).sub (intervalIntegrable_remainder s hX i 0 t)
    simp only [additiveParticleDrift, add_sub_cancel_right] at h
    exact h.1
  have hEq (i : Fin n) : (∫ r, reciprocalDrift i (X r.toNNReal).val ∂ν) =
      (X t).val i - (X 0).val i - (W t i - W 0 i) -
        ∫ r, lampertiRemainder s n i (X r.toNNReal).val ∂ν := by
    have h := heq i
    change (X t).val i = (X 0).val i + (W t i - W 0 i) +
      ∫ r, reciprocalDrift i (X r.toNNReal).val +
        lampertiRemainder s n i (X r.toNNReal).val ∂ν at h
    rw [integral_add (hS i) (hR i)] at h
    linarith
  change (∫ r, (∑ i : Fin n, (i.val : ℝ) * reciprocalDrift i (X r.toNNReal).val) ∂ν) =
    weightedDisplacement X W t -
      ∫ r, (∑ i : Fin n, (i.val : ℝ) * lampertiRemainder s n i (X r.toNNReal).val) ∂ν
  rw [integral_finsetSum _ (fun i _ => (hS i).const_mul _),
    integral_finsetSum _ (fun i _ => (hR i).const_mul _)]
  simp_rw [integral_const_mul, hEq, mul_sub]
  simp only [weightedDisplacement, mul_sub, Finset.sum_sub_distrib]

/-- Pathwise inverse-gap budget from the common additive driving path. -/
theorem invGapSum_integral_le {n : ℕ} {X : Time → Chamber n}
    (s : ℂ) (hX : Continuous X) (W : Time → Fin n → ℝ) (t : Time)
    (hb : ∀ i, IntervalIntegrable (fun r : ℝ => additiveParticleDrift s i (X r.toNNReal))
      volume 0 (t : ℝ))
    (heq : ∀ i, (X t).val i = (X 0).val i + (W t i - W 0 i) +
      ∫ r in Ioc (0 : ℝ) (t : ℝ), additiveParticleDrift s i (X r.toNNReal))
    (hs : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Strict (X r.toNNReal))
    {M : ℝ} (hM : ∀ y : Chamber n, |weightedRemainder s y| ≤ M) :
    (∫ r in Ioc (0 : ℝ) (t : ℝ), invGapSum (X r.toNNReal)) ≤
      weightedDisplacement X W t + M * (t : ℝ) := by
  have hInt := integrableOn_invGapSum_of_additive s hX t hb hs
  have hRec := (intervalIntegrable_weightedReciprocal s hX t hb).1
  have hle : (∫ r in Ioc (0 : ℝ) (t : ℝ), invGapSum (X r.toNNReal)) ≤
      ∫ r in Ioc (0 : ℝ) (t : ℝ), weightedReciprocal (X r.toNNReal) := by
    apply integral_mono_ae hInt hRec
    exact (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hs).mono
      fun r hr => sum_invAbsGap_le_weighted_reciprocal _ hr
  rw [weightedReciprocal_integral_eq s hX W t hb heq] at hle
  have hR := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
    (b := (t : ℝ)) (f := fun r : ℝ => weightedRemainder s (X r.toNNReal))
    (fun r _ => (show ‖weightedRemainder s (X r.toNNReal)‖ ≤ M from hM _))
  rw [intervalIntegral.integral_of_le t.coe_nonneg] at hR
  simp only [sub_zero, abs_of_nonneg t.coe_nonneg, Real.norm_eq_abs] at hR
  linarith [(neg_le_abs (∫ r in Ioc (0 : ℝ) (t : ℝ), weightedRemainder s (X r.toNNReal)))]

lemma ofReal_invGapSum_le_gapCost {n : ℕ} (y : Chamber n) :
    ENNReal.ofReal (invGapSum y) ≤ gapCost y := by
  by_cases hy : Strict y
  · exact le_of_eq (gapCost_eq_ofReal y hy).symm
  · have htop : gapCost y = ∞ := eq_top_iff.mpr
      (le_of_not_gt fun h => hy (strict_of_gapCost_lt_top h))
    simp [htop]

lemma integrable_invGapSum_of_gapCost_lt_top {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {n : ℕ} {Y : α → Chamber n} (hY : Measurable Y)
    (hfinite : ∫⁻ a, gapCost (Y a) ∂ν < ∞) : Integrable (fun a => invGapSum (Y a)) ν := by
  apply (lintegral_ofReal_ne_top_iff_integrable
    ((measurable_invGapSum n).comp hY).aestronglyMeasurable
    (Eventually.of_forall fun a => invGapSum_nonneg (Y a))).mp
  exact ((lintegral_mono fun a => ofReal_invGapSum_le_gapCost (Y a)).trans_lt hfinite).ne

lemma tendsto_weightedDisplacement {n : ℕ} {X : ℕ → Time → Chamber n} {Y : Time → Chamber n}
    (W : Time → Fin n → ℝ) (t : Time)
    (hlim : ∀ u : Time, Tendsto (fun k => X k u) atTop (𝓝 (Y u))) :
    Tendsto (fun k => weightedDisplacement (X k) W t) atTop
      (𝓝 (weightedDisplacement Y W t)) := by
  unfold weightedDisplacement
  apply tendsto_finsetSum
  intro i _
  have ht := (((continuous_apply i).comp continuous_subtype_val).continuousAt.tendsto.comp (hlim t))
  have h₀ := (((continuous_apply i).comp continuous_subtype_val).continuousAt.tendsto.comp (hlim 0))
  exact ((ht.sub h₀).sub tendsto_const_nhds).const_mul _

/-- Fatou preserves the exact weighted near-zero budget. No strictness of the
limit is assumed in this argument. -/
theorem gapCost_lintegral_le_budget {n : ℕ} {X : ℕ → Time → Chamber n} {Y : Time → Chamber n}
    (s : ℂ) (hX : ∀ k, Continuous (X k)) (W : Time → Fin n → ℝ) (t : Time)
    (hlim : ∀ u : Time, Tendsto (fun k => X k u) atTop (𝓝 (Y u)))
    (hb : ∀ k i, IntervalIntegrable (fun r : ℝ => additiveParticleDrift s i (X k r.toNNReal))
      volume 0 (t : ℝ))
    (heq : ∀ k i, (X k t).val i = (X k 0).val i + (W t i - W 0 i) +
      ∫ r in Ioc (0 : ℝ) (t : ℝ), additiveParticleDrift s i (X k r.toNNReal))
    (hs : ∀ k, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Strict (X k r.toNNReal))
    {M : ℝ} (hM : ∀ y : Chamber n, |weightedRemainder s y| ≤ M) :
    (∫⁻ r in Ioc (0 : ℝ) (t : ℝ), gapCost (Y r.toNNReal)) ≤
      ENNReal.ofReal (weightedDisplacement Y W t + M * (t : ℝ)) := by
  let ν := volume.restrict (Ioc (0 : ℝ) (t : ℝ))
  have hbound (k : ℕ) : (∫⁻ r, gapCost (X k r.toNNReal) ∂ν) ≤
      ENNReal.ofReal (weightedDisplacement (X k) W t + M * (t : ℝ)) := by
    have hInt := integrableOn_invGapSum_of_additive s (hX k) t (hb k) (hs k)
    have hCost : (∫⁻ r, gapCost (X k r.toNNReal) ∂ν) =
        ∫⁻ r, ENNReal.ofReal (invGapSum (X k r.toNNReal)) ∂ν := by
      apply lintegral_congr_ae
      exact (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self (hs k)).mono
        fun r hr => gapCost_eq_ofReal _ hr
    rw [hCost, ← ofReal_integral_eq_lintegral_ofReal hInt
      (Eventually.of_forall fun r => invGapSum_nonneg (X k r.toNNReal))]
    exact ENNReal.ofReal_le_ofReal (invGapSum_integral_le s (hX k) W t (hb k) (heq k) (hs k) hM)
  have hFatou : (∫⁻ r, gapCost (Y r.toNNReal) ∂ν) ≤
      liminf (fun k => ∫⁻ r, gapCost (X k r.toNNReal) ∂ν) atTop := by
    calc
      _ = ∫⁻ r, liminf (fun k => gapCost (X k r.toNNReal)) atTop ∂ν := by
        apply lintegral_congr
        intro r
        exact ((continuous_gapCost n).continuousAt.tendsto.comp (hlim r.toNNReal)).liminf_eq.symm
      _ ≤ _ := lintegral_liminf_le (fun k =>
        (continuous_gapCost n).measurable.comp ((hX k).comp continuous_real_toNNReal).measurable)
  apply hFatou.trans
  have hl := (tendsto_weightedDisplacement W t hlim).add_const (M * (t : ℝ))
  have hle := liminf_le_liminf (f := atTop) (Eventually.of_forall hbound)
  exact hle.trans_eq (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hl).liminf_eq

lemma abs_reciprocalDrift_le {n : ℕ} (y : Chamber n) (i : Fin n) :
    |reciprocalDrift i y.val| ≤ 2 * invGapSum y := by
  classical
  have hrow : (∑ j ∈ Finset.univ.erase i, 1 / |y.val i - y.val j|) =
      ∑ j : Fin n, 1 / |y.val i - y.val j| := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp
  calc
    _ ≤ ∑ j ∈ Finset.univ.erase i, |2 / (y.val i - y.val j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = 2 * ∑ j ∈ Finset.univ.erase i, 1 / |y.val i - y.val j| := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp [div_eq_mul_inv]
    _ ≤ 2 * invGapSum y := by
      rw [hrow]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Finset.single_le_sum (f := fun i => ∑ j : Fin n, 1 / |y.val i - y.val j|)
        (fun j _ => Finset.sum_nonneg fun k _ => by positivity) (Finset.mem_univ i)

lemma measurable_reciprocalDrift (n : ℕ) (i : Fin n) :
    Measurable (fun y : Chamber n => reciprocalDrift i y.val) := by
  unfold reciprocalDrift
  apply Finset.measurable_sum
  intro j _
  exact measurable_const.div ((((continuous_apply i).comp continuous_subtype_val).sub
    ((continuous_apply j).comp continuous_subtype_val)).measurable)

lemma intervalIntegrable_additive_of_gapCost {n : ℕ} {Y : Time → Chamber n}
    (s : ℂ) (hY : Continuous Y) (t : Time)
    (hfinite : ∫⁻ r in Ioc (0 : ℝ) (t : ℝ), gapCost (Y r.toNNReal) < ∞) (i : Fin n) :
    IntervalIntegrable (fun r : ℝ => additiveParticleDrift s i (Y r.toNNReal)) volume 0 t := by
  have hmeas := (hY.comp continuous_real_toNNReal).measurable
  have hInv := integrable_invGapSum_of_gapCost_lt_top hmeas hfinite
  have hRec : IntegrableOn (fun r : ℝ => reciprocalDrift i (Y r.toNNReal).val)
      (Ioc 0 (t : ℝ)) volume := by
    apply (hInv.const_mul 2).mono'
      ((measurable_reciprocalDrift n i).comp hmeas).aestronglyMeasurable
    exact Eventually.of_forall fun r => abs_reciprocalDrift_le (Y r.toNNReal) i
  have hR := intervalIntegrable_remainder s hY i 0 t
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).mpr
  exact hRec.add hR.1

/-- Closed starts have finite reciprocal occupation and locally integrable drift
once obtained as the common-noise limit of strict solutions. -/
theorem limit_occupation_and_drift {n : ℕ} {X : ℕ → Time → Chamber n} {Y : Time → Chamber n}
    (s : ℂ) (hX : ∀ k, Continuous (X k)) (hY : Continuous Y) (W : Time → Fin n → ℝ)
    (hlim : ∀ u : Time, Tendsto (fun k => X k u) atTop (𝓝 (Y u)))
    (hb : ∀ k (t : Time) i, IntervalIntegrable
      (fun r : ℝ => additiveParticleDrift s i (X k r.toNNReal)) volume 0 (t : ℝ))
    (heq : ∀ k (t : Time) i, (X k t).val i = (X k 0).val i + (W t i - W 0 i) +
      ∫ r in Ioc (0 : ℝ) (t : ℝ), additiveParticleDrift s i (X k r.toNNReal))
    (hs : ∀ k, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Strict (X k r.toNNReal)) :
    (∀ t : Time, ∫⁻ r in Ioc (0 : ℝ) (t : ℝ), gapCost (Y r.toNNReal) < ∞) ∧
    (∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Strict (Y r.toNNReal)) ∧
    ∀ (t : Time) i, IntervalIntegrable
      (fun r : ℝ => additiveParticleDrift s i (Y r.toNNReal)) volume 0 (t : ℝ) := by
  obtain ⟨M, _, hM⟩ := exists_bound_weightedRemainder s n
  have hfinite (t : Time) : ∫⁻ r in Ioc (0 : ℝ) (t : ℝ), gapCost (Y r.toNNReal) < ∞ :=
    (gapCost_lintegral_le_budget s hX W t hlim (fun k i => hb k t i)
      (fun k i => heq k t i) hs hM).trans_lt ENNReal.ofReal_lt_top
  refine ⟨hfinite, ?_, fun t i => intervalIntegrable_additive_of_gapCost s hY t (hfinite t) i⟩
  have hall : ∀ k : ℕ, ∀ᵐ r ∂volume, r ∈ Ioc (0 : ℝ) (k : ℝ) → Strict (Y r.toNNReal) := by
    intro k
    apply (ae_restrict_iff' measurableSet_Ioc).mp
    exact ae_strict_of_gapCost_integral_lt_top (hY.comp continuous_real_toNNReal).measurable
      (hfinite (k : Time))
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  filter_upwards [ae_all_iff.mpr hall] with r hr hrpos
  obtain ⟨k, hk⟩ := exists_nat_gt r
  exact hr k ⟨hrpos, hk.le⟩

/-- Coordinate uniform convergence on each compact time interval. -/
def CompactUniformCoordinates {n : ℕ} (X : ℕ → Time → Chamber n) (Y : Time → Chamber n) : Prop :=
  ∀ (T : Time) (ε : ℝ), 0 < ε → ∀ᶠ k in atTop, ∀ (t : Time), t ≤ T →
    ∀ i : Fin n, ‖(X k t).val i - (Y t).val i‖ < ε

lemma compactUniformCoordinates_of_geometric {n : ℕ} {X : ℕ → Time → Chamber n}
    {Y : Time → Chamber n} {C : ℝ}
    (hbound : ∀ (T : Time) k (i : Fin n) (t : Time), t ≤ T →
      ‖(X k t).val i - (Y t).val i‖ ≤
        Real.sqrt ((n : ℝ) ^ 3 * Real.exp (C * (T : ℝ))) * (1 / 16 : ℝ) ^ k) :
    CompactUniformCoordinates X Y := by
  intro T ε hε
  have hzero : Tendsto (fun k => Real.sqrt ((n : ℝ) ^ 3 * Real.exp (C * (T : ℝ))) *
      (1 / 16 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 16)
      (by norm_num : (1 / 16 : ℝ) < 1)).const_mul
        (Real.sqrt ((n : ℝ) ^ 3 * Real.exp (C * (T : ℝ))))
  filter_upwards [hzero.eventually (gt_mem_nhds hε)] with k hk t ht i
  exact (hbound T k i t ht).trans_lt hk

lemma exists_gap_lower_bound {n : ℕ} {Y : Time → Chamber n} (hY : Continuous Y)
    {a b : Time} (hab : a ≤ b) (hs : ∀ t ∈ Icc a b, Strict (Y t))
    {i j : Fin n} (hij : i ≠ j) :
    ∃ d : ℝ, 0 < d ∧ ∀ t ∈ Icc a b, d ≤ |(Y t).val i - (Y t).val j| := by
  let f : Time → ℝ := fun t => |(Y t).val i - (Y t).val j|
  have hf : Continuous f := (((continuous_apply i).comp continuous_subtype_val).comp hY).sub
    (((continuous_apply j).comp continuous_subtype_val).comp hY) |>.abs
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hf.continuousOn
  refine ⟨f t, abs_pos.mpr (sub_ne_zero.mpr ((hs t ht).injective.ne hij)), ?_⟩
  intro u hu
  exact hmin hu

/-- Local dominated convergence of a single reciprocal term. Only strictness
of the limit on this one compact interval is needed. -/
lemma reciprocal_term_integral_tendsto {n : ℕ} {X : ℕ → Time → Chamber n}
    {Y : Time → Chamber n} (hX : ∀ k, Continuous (X k)) (hY : Continuous Y)
    (hlim : ∀ t, Tendsto (fun k => X k t) atTop (𝓝 (Y t)))
    (hunif : CompactUniformCoordinates X Y) {a b : Time} (hab : a ≤ b)
    (hs : ∀ t ∈ Icc a b, Strict (Y t)) (i j : Fin n) (hij : i ≠ j) :
    Tendsto (fun k => ∫ r in (a : ℝ)..(b : ℝ),
      2 / ((X k r.toNNReal).val i - (X k r.toNNReal).val j)) atTop
      (𝓝 (∫ r in (a : ℝ)..(b : ℝ), 2 / ((Y r.toNNReal).val i - (Y r.toNNReal).val j))) := by
  obtain ⟨d, hd, hsep⟩ := exists_gap_lower_bound hY hab hs hij
  have hreal (r : ℝ) (hr : r ∈ Set.uIoc (a : ℝ) (b : ℝ)) : r.toNNReal ∈ Icc a b := by
    rw [uIoc_of_le (show (a : ℝ) ≤ (b : ℝ) from hab)] at hr
    constructor
    · apply NNReal.coe_le_coe.mp
      rw [Real.coe_toNNReal _ (a.coe_nonneg.trans hr.1.le)]
      exact hr.1.le
    · apply NNReal.coe_le_coe.mp
      rw [Real.coe_toNNReal _ (a.coe_nonneg.trans hr.1.le)]
      exact hr.2
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 4 / d)
  · apply Eventually.of_forall
    intro k
    have hi := (((continuous_apply i).comp continuous_subtype_val).comp
      ((hX k).comp continuous_real_toNNReal)).measurable
    have hj := (((continuous_apply j).comp continuous_subtype_val).comp
      ((hX k).comp continuous_real_toNNReal)).measurable
    exact (measurable_const.div (hi.sub hj)).aestronglyMeasurable
  · filter_upwards [hunif b (d / 4) (by positivity)] with k hk
    exact Eventually.of_forall fun r hr => by
      have hrt := hreal r hr
      have hi := hk r.toNNReal hrt.2 i
      have hj := hk r.toNNReal hrt.2 j
      have herr : |((Y r.toNNReal).val i - (Y r.toNNReal).val j) -
          ((X k r.toNNReal).val i - (X k r.toNNReal).val j)| < d / 2 := by
        have h := abs_add_le ((Y r.toNNReal).val i - (X k r.toNNReal).val i)
          (-((Y r.toNNReal).val j - (X k r.toNNReal).val j))
        rw [abs_neg, abs_sub_comm ((Y r.toNNReal).val i), abs_sub_comm ((Y r.toNNReal).val j)] at h
        simp only [Real.norm_eq_abs] at hi hj
        convert h.trans_lt (add_lt_add hi hj) using 1 <;> ring_nf
      have hlower : d / 2 ≤ |(X k r.toNNReal).val i - (X k r.toNNReal).val j| := by
        have htri := abs_sub_le ((Y r.toNNReal).val i - (Y r.toNNReal).val j)
          ((X k r.toNNReal).val i - (X k r.toNNReal).val j) 0
        simp only [sub_zero] at htri
        have hsep' := hsep r.toNNReal hrt
        linarith
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc
        _ ≤ 2 / (d / 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hlower
        _ = 4 / d := by ring
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun r hr => by
      have hi := (((continuous_apply i).comp continuous_subtype_val).continuousAt.tendsto.comp
        (hlim r.toNNReal))
      have hj := (((continuous_apply j).comp continuous_subtype_val).continuousAt.tendsto.comp
        (hlim r.toNNReal))
      exact tendsto_const_nhds.div (hi.sub hj)
        (sub_ne_zero.mpr ((hs r.toNNReal (hreal r hr)).injective.ne hij))

lemma abs_pair_le_invGapSum {n : ℕ} (y : Chamber n) (i j : Fin n) :
    |2 / (y.val i - y.val j)| ≤ 2 * invGapSum y := by
  have h₁ : 1 / |y.val i - y.val j| ≤ ∑ j : Fin n, 1 / |y.val i - y.val j| :=
    Finset.single_le_sum (f := fun j : Fin n => 1 / |y.val i - y.val j|)
      (fun k _ => by positivity) (Finset.mem_univ j)
  have h₂ : (∑ j : Fin n, 1 / |y.val i - y.val j|) ≤ invGapSum y :=
    Finset.single_le_sum (f := fun i => ∑ j : Fin n, 1 / |y.val i - y.val j|)
      (fun k _ => Finset.sum_nonneg fun j _ => by positivity) (Finset.mem_univ i)
  calc
    _ = 2 * (1 / |y.val i - y.val j|) := by rw [abs_div]; norm_num; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h₁.trans h₂) (by norm_num)

lemma intervalIntegrable_pair_of_additive {n : ℕ} {X : Time → Chamber n}
    (s : ℂ) (hX : Continuous X) (t : Time)
    (hb : ∀ i, IntervalIntegrable (fun r : ℝ => additiveParticleDrift s i (X r.toNNReal))
      volume 0 (t : ℝ))
    (hs : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Strict (X r.toNNReal)) (i j : Fin n) :
    IntervalIntegrable (fun r : ℝ => 2 / ((X r.toNNReal).val i - (X r.toNNReal).val j))
      volume 0 (t : ℝ) := by
  have hInv := integrableOn_invGapSum_of_additive s hX t hb hs
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).mpr
  apply (hInv.const_mul 2).mono'
  · exact (measurable_const.div ((((continuous_apply i).comp continuous_subtype_val).comp
      (hX.comp continuous_real_toNNReal)).measurable.sub
        ((((continuous_apply j).comp continuous_subtype_val).comp
          (hX.comp continuous_real_toNNReal)).measurable))).aestronglyMeasurable
  · exact Eventually.of_forall fun r => abs_pair_le_invGapSum (X r.toNNReal) i j

lemma toNNReal_mem_Icc {a b : Time} {r : ℝ} (hr : r ∈ Icc (a : ℝ) (b : ℝ)) :
    r.toNNReal ∈ Icc a b := by
  constructor <;> apply NNReal.coe_le_coe.mp <;>
    rw [Real.coe_toNNReal _ (a.coe_nonneg.trans hr.1)]
  · exact hr.1
  · exact hr.2

lemma intervalIntegrable_pair_of_strict_interval {n : ℕ} {Y : Time → Chamber n}
    (hY : Continuous Y) {a b : Time} (hab : a ≤ b)
    (hs : ∀ t ∈ Icc a b, Strict (Y t)) (i j : Fin n) (hij : i ≠ j) :
    IntervalIntegrable (fun r : ℝ => 2 / ((Y r.toNNReal).val i - (Y r.toNNReal).val j))
      volume (a : ℝ) (b : ℝ) := by
  apply ContinuousOn.intervalIntegrable_of_Icc (show (a : ℝ) ≤ (b : ℝ) from hab)
  apply continuousOn_const.div
    (((((continuous_apply i).comp continuous_subtype_val).comp
      (hY.comp continuous_real_toNNReal)).sub
      (((continuous_apply j).comp continuous_subtype_val).comp
        (hY.comp continuous_real_toNNReal))).continuousOn)
  intro r hr
  exact sub_ne_zero.mpr ((hs r.toNNReal (toNNReal_mem_Icc hr)).injective.ne hij)

lemma remainder_integral_tendsto {n : ℕ} {X : ℕ → Time → Chamber n} {Y : Time → Chamber n}
    (s : ℂ) (hX : ∀ k, Continuous (X k))
    (hlim : ∀ t, Tendsto (fun k => X k t) atTop (𝓝 (Y t))) (a b : Time) (i : Fin n) :
    Tendsto (fun k => ∫ r in (a : ℝ)..(b : ℝ), lampertiRemainder s n i (X k r.toNNReal).val)
      atTop (𝓝 (∫ r in (a : ℝ)..(b : ℝ), lampertiRemainder s n i (Y r.toNNReal).val)) := by
  obtain ⟨M, hM⟩ := exists_bound_lampertiRemainder s n i
  obtain ⟨C, hC⟩ := exists_lipschitz_lampertiRemainder s n i
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M)
  · exact Eventually.of_forall fun k => (hC.continuous.comp (continuous_subtype_val.comp
      ((hX k).comp continuous_real_toNNReal))).aestronglyMeasurable
  · exact Eventually.of_forall fun k => Eventually.of_forall fun r _ => hM _
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun r _ => (hC.continuous.comp continuous_subtype_val).continuousAt.tendsto.comp
      (hlim r.toNNReal)

/-- Local drift convergence is valid on each strict compact interval. -/
theorem additive_integral_tendsto_on_strict_interval {n : ℕ} {X : ℕ → Time → Chamber n}
    {Y : Time → Chamber n} (s : ℂ) (hX : ∀ k, Continuous (X k)) (hY : Continuous Y)
    (hlim : ∀ t, Tendsto (fun k => X k t) atTop (𝓝 (Y t)))
    (hunif : CompactUniformCoordinates X Y)
    (hb : ∀ k (t : Time) i, IntervalIntegrable
      (fun r : ℝ => additiveParticleDrift s i (X k r.toNNReal)) volume 0 (t : ℝ))
    (hsX : ∀ k, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Strict (X k r.toNNReal))
    {a b : Time} (hab : a ≤ b) (hs : ∀ t ∈ Icc a b, Strict (Y t)) (i : Fin n) :
    Tendsto (fun k => ∫ r in (a : ℝ)..(b : ℝ), additiveParticleDrift s i (X k r.toNNReal)) atTop
      (𝓝 (∫ r in (a : ℝ)..(b : ℝ), additiveParticleDrift s i (Y r.toNNReal))) := by
  classical
  have hXi (k : ℕ) (j : Fin n) : IntervalIntegrable
      (fun r : ℝ => 2 / ((X k r.toNNReal).val i - (X k r.toNNReal).val j))
      volume (a : ℝ) (b : ℝ) := by
    apply (intervalIntegrable_pair_of_additive s (hX k) b (hb k b) (hsX k) i j).mono_set
    rw [uIcc_of_le (show (a : ℝ) ≤ (b : ℝ) from hab), uIcc_of_le b.coe_nonneg]
    exact Icc_subset_Icc a.coe_nonneg le_rfl
  have hYi (j : Fin n) (hj : j ∈ Finset.univ.erase i) :=
    intervalIntegrable_pair_of_strict_interval hY hab hs i j (Finset.ne_of_mem_erase hj).symm
  have hsum := tendsto_finsetSum (s := Finset.univ.erase i) (fun j hj =>
    reciprocal_term_integral_tendsto hX hY hlim hunif hab hs i j (Finset.ne_of_mem_erase hj).symm)
  have hrec : Tendsto (fun k => ∫ r in (a : ℝ)..(b : ℝ), reciprocalDrift i (X k r.toNNReal).val) atTop
      (𝓝 (∫ r in (a : ℝ)..(b : ℝ), reciprocalDrift i (Y r.toNNReal).val)) := by
    simpa only [reciprocalDrift, intervalIntegral.integral_finsetSum (fun j _ => hXi _ j),
      intervalIntegral.integral_finsetSum (fun j hj => hYi j hj)] using hsum
  have hrecX (k : ℕ) : IntervalIntegrable (fun r : ℝ => reciprocalDrift i (X k r.toNNReal).val)
      volume (a : ℝ) (b : ℝ) := by
    have h := IntervalIntegrable.sum (Finset.univ.erase i) (fun j _ => hXi k j)
    convert h using 1
    ext r
    simp [reciprocalDrift]
  have hrecY : IntervalIntegrable (fun r : ℝ => reciprocalDrift i (Y r.toNNReal).val)
      volume (a : ℝ) (b : ℝ) := by
    have h := IntervalIntegrable.sum (Finset.univ.erase i) hYi
    convert h using 1
    ext r
    simp [reciprocalDrift]
  have h := hrec.add (remainder_integral_tendsto s hX hlim a b i)
  simpa only [additiveParticleDrift,
    intervalIntegral.integral_add (hrecX _) (intervalIntegrable_remainder s (hX _) i a b),
    intervalIntegral.integral_add hrecY (intervalIntegrable_remainder s hY i a b)] using h

/-- The common-noise limit solves the equation on every closed interval on
which its own path is strictly ordered. This does not assert entrance. -/
theorem equation_on_strict_interval {n : ℕ} {X : ℕ → Time → Chamber n}
    {Y : Time → Chamber n} (s : ℂ) (hX : ∀ k, Continuous (X k)) (hY : Continuous Y)
    (W : Time → Fin n → ℝ)
    (hlim : ∀ t, Tendsto (fun k => X k t) atTop (𝓝 (Y t)))
    (hunif : CompactUniformCoordinates X Y)
    (hb : ∀ k (t : Time) i, IntervalIntegrable
      (fun r : ℝ => additiveParticleDrift s i (X k r.toNNReal)) volume 0 (t : ℝ))
    (heq : ∀ k (t : Time) i, (X k t).val i = (X k 0).val i + (W t i - W 0 i) +
      ∫ r in Ioc (0 : ℝ) (t : ℝ), additiveParticleDrift s i (X k r.toNNReal))
    (hsX : ∀ k, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Strict (X k r.toNNReal))
    {a b : Time} (hab : a ≤ b) (hs : ∀ t ∈ Icc a b, Strict (Y t)) (i : Fin n) :
    (Y b).val i = (Y a).val i + (W b i - W a i) +
      ∫ r in Ioc (a : ℝ) (b : ℝ), additiveParticleDrift s i (Y r.toNNReal) := by
  have hEq (k : ℕ) : (X k b).val i = (X k a).val i + (W b i - W a i) +
      ∫ r in (a : ℝ)..(b : ℝ), additiveParticleDrift s i (X k r.toNNReal) := by
    have hA := heq k a i
    have hB := heq k b i
    rw [← intervalIntegral.integral_of_le a.coe_nonneg] at hA
    rw [← intervalIntegral.integral_of_le b.coe_nonneg] at hB
    have hI := intervalIntegral.integral_add_adjacent_intervals
      (hb k a i) ((hb k a i).symm.trans (hb k b i))
    linarith
  have hleft := (((continuous_apply i).comp continuous_subtype_val).continuousAt.tendsto.comp (hlim b))
  have hright := ((((continuous_apply i).comp continuous_subtype_val).continuousAt.tendsto.comp (hlim a)).add_const
    (W b i - W a i)).add
      (additive_integral_tendsto_on_strict_interval s hX hY hlim hunif hb hsX hab hs i)
  rw [intervalIntegral.integral_of_le (show (a : ℝ) ≤ (b : ℝ) from hab)] at hright
  exact tendsto_nhds_unique hleft (hright.congr' (Eventually.of_forall fun k => (hEq k).symm))

/-- The actual adapted tied-start limit, before the no-collision bridge upgrades
its almost-everywhere entrance to entrance at every positive time. -/
structure IsAdditiveEntranceCandidate {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (s : ℂ) (D : BrownianBasis n Ω μ)
    (x : Chamber n) (Y : Time → Ω → Chamber n) : Prop where
  initial : Y 0 =ᵐ[μ] fun _ => x
  adapted : StronglyAdapted D.filtration Y
  continuous : ∀ᵐ ω ∂μ, Continuous (fun t => Y t ω)
  driftIntegrable : ∀ᵐ ω ∂μ, ∀ (t : Time) i, IntervalIntegrable
    (fun r : ℝ => additiveParticleDrift s i (Y r.toNNReal ω)) volume 0 (t : ℝ)
  strict : ∀ᵐ ω ∂μ, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Strict (Y r.toNNReal ω)
  gapOccupation : ∀ᵐ ω ∂μ, ∀ t : Time,
    ∫⁻ r in Ioc (0 : ℝ) (t : ℝ), gapCost (Y r.toNNReal ω) < ∞
  localEquation : ∀ᵐ ω ∂μ, ∀ (a b : Time), a ≤ b →
    (∀ t ∈ Icc a b, Strict (Y t ω)) → ∀ i,
      (Y b ω).val i = (Y a ω).val i + Real.sqrt 2 * (D.B i b ω - D.B i a ω) +
        ∫ r in Ioc (a : ℝ) (b : ℝ), additiveParticleDrift s i (Y r.toNNReal ω)

/-- A common-basis family of strict deterministic starts yields an actual
adapted entrance candidate, including all strict-interval equations on one event. -/
theorem exists_entranceCandidate_of_strict_family {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (s : ℂ) (D : BrownianBasis n Ω μ)
    (x : Chamber n) (X : ℕ → Time → Ω → Chamber n)
    (hX : ∀ k, IsAdditiveHPSolution s D (strictApprox x k) (X k)) :
    ∃ Y : Time → Ω → Chamber n, IsAdditiveEntranceCandidate s D x Y ∧
      (∀ᵐ ω ∂μ, (∀ t, Tendsto (fun k => X k t ω) atTop (𝓝 (Y t ω))) ∧
        CompactUniformCoordinates (fun k t => X k t ω) (fun t => Y t ω)) := by
  obtain ⟨C, Y, hC, hYa, hY₀, hlim⟩ := exists_common_noise_limit s D x X hX
  have hpaths : ∀ᵐ ω ∂μ, Continuous (fun t => Y t ω) ∧
      (∀ t : Time, ∫⁻ r in Ioc (0 : ℝ) (t : ℝ), gapCost (Y r.toNNReal ω) < ∞) ∧
      (∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Strict (Y r.toNNReal ω)) ∧
      (∀ (t : Time) i, IntervalIntegrable
        (fun r : ℝ => additiveParticleDrift s i (Y r.toNNReal ω)) volume 0 (t : ℝ)) ∧
      (∀ (a b : Time), a ≤ b → (∀ t ∈ Icc a b, Strict (Y t ω)) → ∀ i,
        (Y b ω).val i = (Y a ω).val i + Real.sqrt 2 * (D.B i b ω - D.B i a ω) +
          ∫ r in Ioc (a : ℝ) (b : ℝ), additiveParticleDrift s i (Y r.toNNReal ω)) ∧
      (∀ t, Tendsto (fun k => X k t ω) atTop (𝓝 (Y t ω))) ∧
        CompactUniformCoordinates (fun k t => X k t ω) (fun t => Y t ω) := by
    filter_upwards [hlim, ae_all_iff.mpr (fun k => (hX k).initial),
      ae_all_iff.mpr (fun k => (hX k).continuous),
      ae_all_iff.mpr (fun k => (hX k).driftIntegrable),
      ae_all_iff.mpr (fun k => (hX k).equation), ae_all_iff.mpr (fun k => (hX k).strict)]
      with ω hY hx₀ hxc hxb hxe hxs
    let W : Time → Fin n → ℝ := fun t i => Real.sqrt 2 * D.B i t ω
    have heq (k : ℕ) (t : Time) (i : Fin n) :
        (X k t ω).val i = (X k 0 ω).val i + (W t i - W 0 i) +
          ∫ r in Ioc (0 : ℝ) (t : ℝ), additiveParticleDrift s i (X k r.toNNReal ω) := by
      rw [hx₀ k]
      simpa only [W, mul_sub] using hxe k t i
    have hunif := compactUniformCoordinates_of_geometric hY.2.2
    obtain ⟨hfinite, hstrict, hdrift⟩ := limit_occupation_and_drift s hxc hY.1 W hY.2.1 hxb heq hxs
    refine ⟨hY.1, hfinite, hstrict, hdrift, ?_, hY.2.1, hunif⟩
    intro a b hab hs i
    simpa only [W, mul_sub] using equation_on_strict_interval s hxc hY.1 W hY.2.1 hunif
      hxb heq hxs hab hs i
  refine ⟨Y, ⟨hY₀, hYa, hpaths.mono (fun _ h => h.1),
    hpaths.mono (fun _ h => h.2.2.2.1), hpaths.mono (fun _ h => h.2.2.1),
    hpaths.mono (fun _ h => h.2.1), hpaths.mono (fun _ h => h.2.2.2.2.1)⟩,
    hpaths.mono (fun _ h => h.2.2.2.2.2)⟩

/-- Generic monotone-set integral adapter, following the pinned
`JacobiCoordinateEquationAfterEntrance.integral_Ioc_reciprocal_left_tendsto`.
Only Mathlib integration is needed here; no Jacobi coefficient assumption enters. -/
lemma integral_Ioc_reciprocal_left_tendsto (f : ℝ → ℝ) (t : Time)
    (hf : IntegrableOn f (Ioc (0 : ℝ) (t : ℝ))) :
    Tendsto (fun m : ℕ => ∫ u in Ioc (1 / ((m : ℝ) + 1)) (t : ℝ), f u) atTop
      (𝓝 (∫ u in Ioc (0 : ℝ) (t : ℝ), f u)) := by
  have hunion : (⋃ m : ℕ, Ioc (1 / ((m : ℝ) + 1)) (t : ℝ)) = Ioc (0 : ℝ) (t : ℝ) := by
    ext u
    constructor
    · intro hu
      obtain ⟨m, hm⟩ := mem_iUnion.mp hu
      exact ⟨(by positivity : 0 < 1 / ((m : ℝ) + 1)).trans hm.1, hm.2⟩
    · intro hu
      obtain ⟨m, hm⟩ := eventually_atTop.mp
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hu.1))
      exact mem_iUnion.mpr ⟨m, hm m le_rfl, hu.2⟩
  have hmono : Monotone (fun m : ℕ => Ioc (1 / ((m : ℝ) + 1)) (t : ℝ)) := by
    intro m k hmk
    apply Ioc_subset_Ioc_left
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right hmk 1
  have hlim := tendsto_setIntegral_of_monotone (μ := volume)
    (fun _m : ℕ => measurableSet_Ioc) hmono (by rwa [hunion])
  simpa only [hunion] using hlim

/-- Local positive-time equations extend through time zero once the actual
drift is locally integrable there. -/
theorem equation_from_positive_intervals {n : ℕ} {Y : Time → Chamber n}
    (s : ℂ) (hY : Continuous Y) (W : Time → Fin n → ℝ) (hW : Continuous W)
    (hb : ∀ (t : Time) i, IntervalIntegrable
      (fun r : ℝ => additiveParticleDrift s i (Y r.toNNReal)) volume 0 (t : ℝ))
    (heq : ∀ (a b : Time), 0 < a → a ≤ b → ∀ i,
      (Y b).val i = (Y a).val i + (W b i - W a i) +
        ∫ r in Ioc (a : ℝ) (b : ℝ), additiveParticleDrift s i (Y r.toNNReal)) :
    ∀ (t : Time) i, (Y t).val i = (Y 0).val i + (W t i - W 0 i) +
      ∫ r in Ioc (0 : ℝ) (t : ℝ), additiveParticleDrift s i (Y r.toNNReal) := by
  have hr : Tendsto (fun m : ℕ => 1 / ((m : Time) + 1)) atTop (𝓝 0) := by
    apply NNReal.tendsto_coe.mp
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  intro t i
  by_cases ht : t = 0
  · simp [ht]
  have htp : 0 < t := lt_of_le_of_ne (show 0 ≤ t from bot_le) (Ne.symm ht)
  have he : ∀ᶠ m : ℕ in atTop, (Y t).val i = (Y (1 / ((m : Time) + 1))).val i +
      (W t i - W (1 / ((m : Time) + 1)) i) +
        ∫ u in Ioc (1 / ((m : ℝ) + 1)) (t : ℝ), additiveParticleDrift s i (Y u.toNNReal) := by
    filter_upwards [hr.eventually (gt_mem_nhds htp)] with m hm
    simpa using heq (1 / ((m : Time) + 1)) t (by positivity) hm.le i
  have hYlim := (((continuous_apply i).comp continuous_subtype_val).comp hY).continuousAt.tendsto.comp hr
  have hWlim := ((continuous_apply i).comp hW).continuousAt.tendsto.comp hr
  have hIlim := integral_Ioc_reciprocal_left_tendsto
    (fun r : ℝ => additiveParticleDrift s i (Y r.toNNReal)) t (hb t i).1
  exact tendsto_nhds_unique tendsto_const_nhds
    (((hYlim.add (tendsto_const_nhds.sub hWlim)).add hIlim).congr' (he.mono fun _ h => h.symm))

/-- The only remaining entrance input is all-positive-time strictness. All
adaptation and singular drift passage have already been constructed. -/
theorem IsAdditiveEntranceCandidate.to_solution_of_strict_positive {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {s : ℂ} {D : BrownianBasis n Ω μ} {x : Chamber n} {Y : Time → Ω → Chamber n}
    (hY : IsAdditiveEntranceCandidate s D x Y)
    (hstrict : ∀ᵐ ω ∂μ, ∀ t : Time, 0 < t → Strict (Y t ω)) :
    IsAdditiveHPSolution s D x Y := by
  refine ⟨hY.initial, hY.adapted, hY.continuous, hY.driftIntegrable, ?_, hY.strict⟩
  filter_upwards [hY.initial, hY.continuous, hY.driftIntegrable, hY.localEquation, hstrict,
    ae_all_iff.mpr (fun i => (D.brownian i).cont)] with ω h₀ hc hb he hs hB
  let W : Time → Fin n → ℝ := fun t i => Real.sqrt 2 * D.B i t ω
  have hW : Continuous W := continuous_pi fun i => continuous_const.mul (hB i)
  have heq (a b : Time) (ha : 0 < a) (hab : a ≤ b) (i : Fin n) :
      (Y b ω).val i = (Y a ω).val i + (W b i - W a i) +
        ∫ r in Ioc (a : ℝ) (b : ℝ), additiveParticleDrift s i (Y r.toNNReal ω) := by
    simpa only [W, mul_sub] using he a b hab (fun t ht => hs t (ha.trans_le ht.1)) i
  have h := equation_from_positive_intervals s hc W hW hb heq
  intro t i
  simpa only [h₀, W, mul_sub] using h t i

/-- Exact conditional integration theorem for a supplied common basis. -/
theorem exists_additive_solution_of_entrance_bridge {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (s : ℂ) (D : BrownianBasis n Ω μ) (x : Chamber n)
    (hstrictExists : ∀ y : Chamber n, Strict y →
      ∃ X : Time → Ω → Chamber n, IsAdditiveHPSolution s D y X)
    (hentrance : ∀ Y : Time → Ω → Chamber n, IsAdditiveEntranceCandidate s D x Y →
      ∀ᵐ ω ∂μ, ∀ t : Time, 0 < t → Strict (Y t ω)) :
    ∃ Y : Time → Ω → Chamber n, IsAdditiveHPSolution s D x Y ∧
      ∀ᵐ ω ∂μ, ∀ t : Time, 0 < t → Strict (Y t ω) := by
  choose X hX using fun k => hstrictExists (strictApprox x k) (strictApprox_strict x k)
  obtain ⟨Y, hY, _⟩ := exists_entranceCandidate_of_strict_family s D x X hX
  have hs := hentrance Y hY
  exact ⟨Y, hY.to_solution_of_strict_positive hs, hs⟩

/-- A uniformly convergent sequence of continuous scalar paths, all starting
at zero, has a common time-zero modulus. -/
lemma uniform_small_time_of_uniform_limit {F : ℕ → Time → ℝ} {G : Time → ℝ}
    (hF : ∀ k, Continuous (F k)) (hG : Continuous G)
    (hF₀ : ∀ k, F k 0 = 0) (hG₀ : G 0 = 0)
    (hunif : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ t : Time, t ≤ 1 → |F k t - G t| < ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ (t : Time) in 𝓝 (0 : Time), ∀ k, |F k t| < ε := by
  intro ε hε
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hunif (ε / 2) (by positivity))
  have hfinite : ∀ᶠ (t : Time) in 𝓝 (0 : Time), ∀ k ∈ Finset.range K, |F k t| < ε := by
    apply (eventually_all_finset _).mpr
    intro k _
    have h := ((hF k).abs.tendsto (0 : Time))
    rw [hF₀ k, abs_zero] at h
    exact h.eventually (gt_mem_nhds hε)
  have hGsmall := ((hG.abs.continuousAt.tendsto).eventually
    (show {z : ℝ | z < ε / 2} ∈ 𝓝 |G 0| by rw [hG₀, abs_zero]; exact gt_mem_nhds (by positivity)))
  filter_upwards [hfinite, hGsmall, (gt_mem_nhds (by norm_num : (0 : Time) < 1))] with t ht hGt htone k
  rcases lt_or_ge k K with hk | hk
  · exact ht k (Finset.mem_range.mpr hk)
  · have htri : |F k t| ≤ |F k t - G t| + |G t| := by
      simpa only [sub_add_cancel] using abs_add_le (F k t - G t) (G t)
    linarith [hK k hk t htone.le]

lemma weightedDisplacement_difference_bound {n : ℕ} {X Y : Time → Chamber n}
    (W : Time → Fin n → ℝ) (t : Time) {B : ℝ}
    (ht : ∀ i : Fin n, |(X t).val i - (Y t).val i| ≤ B)
    (h₀ : ∀ i : Fin n, |(X 0).val i - (Y 0).val i| ≤ B) :
    |weightedDisplacement X W t - weightedDisplacement Y W t| ≤
      (2 * ∑ i : Fin n, (i.val : ℝ)) * B := by
  classical
  have hid : weightedDisplacement X W t - weightedDisplacement Y W t =
      ∑ i : Fin n, (i.val : ℝ) * (((X t).val i - (Y t).val i) -
        ((X 0).val i - (Y 0).val i)) := by
    unfold weightedDisplacement
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hid]
  calc
    _ ≤ ∑ i : Fin n, |(i.val : ℝ) * (((X t).val i - (Y t).val i) -
        ((X 0).val i - (Y 0).val i))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, (i.val : ℝ) * (B + B) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact (abs_sub _ _).trans (add_le_add (ht i) (h₀ i))
    _ = _ := by rw [← Finset.sum_mul]; ring

/-- Uniform near-zero singular occupation follows from compact uniform path
convergence and the exact positive weighted budget. -/
theorem uniform_small_time_invGapSum {n : ℕ} {X : ℕ → Time → Chamber n} {Y : Time → Chamber n}
    (s : ℂ) (hX : ∀ k, Continuous (X k)) (hY : Continuous Y)
    (W : Time → Fin n → ℝ) (hW : Continuous W) (hunif : CompactUniformCoordinates X Y)
    (hb : ∀ k (t : Time) i, IntervalIntegrable
      (fun r : ℝ => additiveParticleDrift s i (X k r.toNNReal)) volume 0 (t : ℝ))
    (heq : ∀ k (t : Time) i, (X k t).val i = (X k 0).val i + (W t i - W 0 i) +
      ∫ r in Ioc (0 : ℝ) (t : ℝ), additiveParticleDrift s i (X k r.toNNReal))
    (hs : ∀ k, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Strict (X k r.toNNReal)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ (t : Time) in 𝓝 (0 : Time), ∀ k,
      (∫ r in Ioc (0 : ℝ) (t : ℝ), invGapSum (X k r.toNNReal)) < ε := by
  classical
  let A : ℝ := 2 * ∑ i : Fin n, (i.val : ℝ)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hcont (Z : Time → Chamber n) (hZ : Continuous Z) :
      Continuous (weightedDisplacement Z W) := by
    apply continuous_finsetSum
    intro i _
    exact continuous_const.mul (((((continuous_apply i).comp continuous_subtype_val).comp hZ).sub
      continuous_const).sub (((continuous_apply i).comp hW).sub continuous_const))
  have hdispUnif : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ t : Time, t ≤ 1 →
      |weightedDisplacement (X k) W t - weightedDisplacement Y W t| < ε := by
    intro ε hε
    have hden : 0 < A + 1 := by linarith
    filter_upwards [hunif 1 (ε / (A + 1)) (by positivity)] with k hk t ht
    have hbound := weightedDisplacement_difference_bound W t
      (fun i => (show |(X k t).val i - (Y t).val i| < ε / (A + 1) from hk t ht i).le)
      (fun i => (show |(X k 0).val i - (Y 0).val i| < ε / (A + 1) from hk 0 (by simp) i).le)
    apply hbound.trans_lt
    change A * (ε / (A + 1)) < ε
    rw [← mul_div_assoc, div_lt_iff₀ hden]
    nlinarith
  have hdispSmall : ∀ ε : ℝ, 0 < ε → ∀ᶠ (t : Time) in 𝓝 (0 : Time), ∀ k,
      |weightedDisplacement (X k) W t| < ε := uniform_small_time_of_uniform_limit
    (fun k => hcont (X k) (hX k)) (hcont Y hY)
    (fun k => by simp [weightedDisplacement]) (by simp [weightedDisplacement]) hdispUnif
  obtain ⟨M, _, hM⟩ := exists_bound_weightedRemainder s n
  intro ε hε
  have hMt : Tendsto (fun t : Time => M * (t : ℝ)) (𝓝 0) (𝓝 0) := by
    simpa only [NNReal.coe_zero, mul_zero] using
      (NNReal.continuous_coe.continuousAt.tendsto.const_mul M :
        Tendsto (fun t : Time => M * (t : ℝ)) (𝓝 0) (𝓝 (M * (0 : Time))))
  have hDsmall : ∀ᶠ (t : Time) in 𝓝 (0 : Time), ∀ k, |weightedDisplacement (X k) W t| < ε / 2 :=
    hdispSmall (ε / 2) (by positivity)
  have hMsmall : ∀ᶠ (t : Time) in 𝓝 (0 : Time), M * (t : ℝ) < ε / 2 :=
    hMt.eventually (gt_mem_nhds (by positivity : 0 < ε / 2))
  filter_upwards [hDsmall, hMsmall] with t ht hMt' k
  have hle := invGapSum_integral_le s (hX k) W t (hb k t) (heq k t) (hs k) hM
  exact hle.trans_lt (by linarith [le_abs_self (weightedDisplacement (X k) W t), ht k])

lemma integral_abs_additive_le {n : ℕ} {X : Time → Chamber n} (s : ℂ)
    (hX : Continuous X) (t : Time)
    (hb : ∀ i, IntervalIntegrable (fun r : ℝ => additiveParticleDrift s i (X r.toNNReal))
      volume 0 (t : ℝ))
    (hs : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Strict (X r.toNNReal))
    (i : Fin n) {L : ℝ} (hL : ∀ y, |lampertiRemainder s n i y| ≤ L) :
    (∫ r in Ioc (0 : ℝ) (t : ℝ), |additiveParticleDrift s i (X r.toNNReal)|) ≤
      2 * (∫ r in Ioc (0 : ℝ) (t : ℝ), invGapSum (X r.toNNReal)) + L * (t : ℝ) := by
  have hInv := integrableOn_invGapSum_of_additive s hX t hb hs
  have hconst : IntegrableOn (fun _ : ℝ => L) (Ioc (0 : ℝ) (t : ℝ)) volume :=
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => L) volume 0 (t : ℝ)).1
  have hbound := (hInv.const_mul 2).add hconst
  have habs : IntegrableOn (fun r : ℝ => |additiveParticleDrift s i (X r.toNNReal)|)
      (Ioc (0 : ℝ) (t : ℝ)) volume := (hb i).1.abs
  calc
    _ ≤ ∫ r in Ioc (0 : ℝ) (t : ℝ), 2 * invGapSum (X r.toNNReal) + L := by
      apply integral_mono_ae habs hbound
      exact Eventually.of_forall fun r => (abs_add_le _ _).trans
        (add_le_add (abs_reciprocalDrift_le (X r.toNNReal) i) (hL _))
    _ = _ := by
      rw [integral_add (hInv.const_mul 2) hconst, integral_const_mul,
        setIntegral_const, Real.volume_real_Ioc_of_le t.coe_nonneg, sub_zero, smul_eq_mul, mul_comm (t : ℝ) L]

/-- Uniform local absolute drift control for the strict approximating family,
with the actual HP singular and remainder terms. -/
theorem uniform_small_time_abs_drift {n : ℕ} {X : ℕ → Time → Chamber n} {Y : Time → Chamber n}
    (s : ℂ) (hX : ∀ k, Continuous (X k)) (hY : Continuous Y)
    (W : Time → Fin n → ℝ) (hW : Continuous W) (hunif : CompactUniformCoordinates X Y)
    (hb : ∀ k (t : Time) i, IntervalIntegrable
      (fun r : ℝ => additiveParticleDrift s i (X k r.toNNReal)) volume 0 (t : ℝ))
    (heq : ∀ k (t : Time) i, (X k t).val i = (X k 0).val i + (W t i - W 0 i) +
      ∫ r in Ioc (0 : ℝ) (t : ℝ), additiveParticleDrift s i (X k r.toNNReal))
    (hs : ∀ k, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Strict (X k r.toNNReal)) (i : Fin n) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ (t : Time) in 𝓝 (0 : Time), ∀ k,
      (∫ r in Ioc (0 : ℝ) (t : ℝ), |additiveParticleDrift s i (X k r.toNNReal)|) < ε := by
  have hnear := uniform_small_time_invGapSum s hX hY W hW hunif hb heq hs
  obtain ⟨L, hL⟩ := exists_bound_lampertiRemainder s n i
  intro ε hε
  have hLt : Tendsto (fun t : Time => L * (t : ℝ)) (𝓝 (0 : Time)) (𝓝 (0 : ℝ)) := by
    simpa only [NNReal.coe_zero, mul_zero] using
      (NNReal.continuous_coe.tendsto (0 : Time)).const_mul L
  have hLsmall : ∀ᶠ (t : Time) in 𝓝 (0 : Time), L * (t : ℝ) < ε / 2 :=
    hLt.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hnear (ε / 4) (by positivity), hLsmall] with t ht hLt' k
  have hle := integral_abs_additive_le s (hX k) t (hb k t) (hs k) i hL
  exact hle.trans_lt (by linarith [ht k])

universe u

/-- Strict deterministic-start strong existence on every supplied Brownian basis.
This input includes no coincident-start assertion. -/
def StrictAdditiveExistenceInput : Prop :=
  ∀ (s : ℂ) (n : ℕ), 0 < n →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (D : BrownianBasis n Ω μ) (x : Chamber n), Strict x →
        ∃ X : Time → Ω → Chamber n, IsAdditiveHPSolution s D x X

/-- The remaining no-collision/restart bridge, with the constructed candidate's
adaptedness, integrability and strict-interval equations made available. -/
def CandidateEntranceInput : Prop :=
  ∀ (s : ℂ) (n : ℕ), 0 < n →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (D : BrownianBasis n Ω μ) (x : Chamber n) (Y : Time → Ω → Chamber n),
      IsAdditiveEntranceCandidate s D x Y →
        ∀ᵐ ω ∂μ, ∀ t : Time, 0 < t → Strict (Y t ω)

 
theorem additiveSingularStartInput_of_strict_and_candidateEntrance
    (hstrict : StrictAdditiveExistenceInput.{u}) (hentrance : CandidateEntranceInput.{u}) :
    AdditiveSingularStartInput.{u} := by
  intro s n hn Ω _ μ _ D x
  exact exists_additive_solution_of_entrance_bridge s D x
    (hstrict s n hn Ω μ D) (hentrance s n hn Ω μ D x)

 
theorem singularStartInput_of_strict_and_candidateEntrance
    (hstrict : StrictAdditiveExistenceInput.{u}) (hentrance : CandidateEntranceInput.{u}) :
    SingularStartInput.{u} :=
  singularStartInput_iff_additive.mpr
    (additiveSingularStartInput_of_strict_and_candidateEntrance hstrict hentrance)

end HuaPickrell.CoincidentStarts
