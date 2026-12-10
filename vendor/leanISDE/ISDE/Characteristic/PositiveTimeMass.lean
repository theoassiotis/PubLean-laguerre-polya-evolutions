import ISDE.Characteristic.EnhancedDrift
import ISDE.Characteristic.InteractionPathContinuity

/-! The deterministic mass identities (131)–(133) of arXiv:2408.00717v2.
Only the enhanced coordinate equations and the convergence of their
accumulated noise sums are used. -/

open Filter Finset MeasureTheory Set
open scoped BigOperators Interval NNReal Topology

namespace ISDE

/-- The mass carried by the first `M` particles. -/
def prefixParticleMass (M : ℕ) (a : OmegaPlus) : ℝ :=
  ∑ i ∈ range M, (particles a).val i

/-- The interaction across the cut between the first `M` particles and
the remaining particles. -/
noncomputable def prefixCrossTailInteraction (M : ℕ) (a : OmegaPlus) : ℝ :=
  ∑ i ∈ range M, ∑' j, interaction (particles a).val i (j + M)

private theorem interaction_swap_eq_neg (x : ℕ → ℝ) (i j : ℕ) :
    interaction x j i = -interaction x i j := by
  by_cases h : j = i
  · subst j
    simp [interaction]
  · simp only [interaction, ite_eq_right h, ite_eq_right (Ne.symm h)]
    rw [show x j - x i = -(x i - x j) by ring, div_neg, mul_comm (x j) (x i)]

private theorem sum_prefix_interaction_cancel (x : ℕ → ℝ) (M : ℕ) :
    (∑ i ∈ range M, ∑ j ∈ range M, interaction x i j) = 0 := by
  have h : (∑ i ∈ range M, ∑ j ∈ range M, interaction x i j) =
      -(∑ i ∈ range M, ∑ j ∈ range M, interaction x i j) := by
    calc
      _ = ∑ j ∈ range M, ∑ i ∈ range M, interaction x i j := Finset.sum_comm
      _ = _ := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j _
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => interaction_swap_eq_neg x j i
  linarith only [h]

/-- Absolute summability allows each row to be split at `M`. The finite
interactions internal to the prefix cancel by antisymmetry. -/
theorem sum_tsum_interaction_eq_prefixCrossTail (M : ℕ) (a : OmegaPlus)
    (h : ∀ i < M, 0 < (particles a).val i) :
    (∑ i ∈ range M, ∑' j, interaction (particles a).val i j) =
      prefixCrossTailInteraction M a := by
  let x := (particles a).val
  have hsplit (i : ℕ) (hi : i ∈ range M) :
      (∑' j, interaction x i j) = (∑ j ∈ range M, interaction x i j) +
        ∑' j, interaction x i (j + M) :=
    ((summable_interaction_of_positive a i (h i (mem_range.mp hi))).sum_add_tsum_nat_add M).symm
  change (∑ i ∈ range M, ∑' j, interaction x i j) = ∑ i ∈ range M, ∑' j, interaction x i (j + M)
  rw [sum_congr rfl hsplit, sum_add_distrib, sum_prefix_interaction_cancel, zero_add]

theorem prefixCrossTailInteraction_nonneg (M : ℕ) (a : OmegaPlus) (ha : IsStrict (particles a)) :
    0 ≤ prefixCrossTailInteraction M a := by
  apply sum_nonneg
  intro i hi
  apply tsum_nonneg
  intro j
  have hij : i < j + M := (mem_range.mp hi).trans_le (Nat.le_add_left M j)
  rw [interaction, ite_eq_right hij.ne.symm]
  exact div_nonneg (mul_nonneg (ha.2 i).le (ha.2 _).le) (sub_nonneg.mpr (ha.1 hij).le)

theorem sum_enhancedParticleDrift_eq (η : ℝ) (M : ℕ) (a : OmegaPlus) (ha : IsStrict (particles a)) :
    (∑ i ∈ range M, enhancedParticleDrift η i a) =
      -(η / 2) * prefixParticleMass M a + (M : ℝ) * excessParticleMass a +
        prefixCrossTailInteraction M a := by
  simp only [enhancedParticleDrift, enhancedInteraction, sum_add_distrib, sum_const, card_range,
    nsmul_eq_mul, ← Finset.mul_sum, prefixParticleMass,
    sum_tsum_interaction_eq_prefixCrossTail M a (fun i _ => ha.2 i), add_assoc]

private theorem continuous_particleCoordinate (i : ℕ) :
    Continuous (fun a : OmegaPlus => (particles a).val i) :=
  (continuous_apply i).comp (continuous_subtype_val.comp continuous_particles)

theorem continuous_prefixParticleMass (M : ℕ) : Continuous (prefixParticleMass M) :=
  continuous_finsetSum _ fun i _ => continuous_particleCoordinate i

theorem prefixParticleMass_nonneg (M : ℕ) (a : OmegaPlus) : 0 ≤ prefixParticleMass M a :=
  sum_nonneg fun i _ => (particles a).property.2 i

theorem prefixParticleMass_le_gamma (M : ℕ) (a : OmegaPlus) : prefixParticleMass M a ≤ (gamma a : ℝ) :=
  a.property M

theorem tendsto_prefixParticleMass (a : OmegaPlus) :
    Tendsto (fun M => prefixParticleMass M a) atTop (𝓝 (mass (particles a))) :=
  (summable_particles a).hasSum.tendsto_sum_nat

theorem measurable_particleMass : Measurable (fun a : OmegaPlus => mass (particles a)) :=
  measurable_of_tendsto_metrizable (fun M => (continuous_prefixParticleMass M).measurable)
    (tendsto_pi_nhds.mpr tendsto_prefixParticleMass)

theorem excessParticleMass_nonneg (a : OmegaPlus) : 0 ≤ excessParticleMass a :=
  sub_nonneg.mpr (mass_le_gamma a)

private theorem particleMass_nonneg (a : OmegaPlus) : 0 ≤ mass (particles a) :=
  tsum_nonneg (particles a).property.2

theorem excessParticleMass_le_gamma (a : OmegaPlus) : excessParticleMass a ≤ (gamma a : ℝ) :=
  sub_le_self _ (particleMass_nonneg a)

theorem measurable_excessParticleMass : Measurable excessParticleMass :=
  (measurable_coe_nnreal_real.comp continuous_gamma.measurable).sub measurable_particleMass

theorem continuous_enhancedInteraction_path (p : Path OmegaPlus)
    (hp : ∀ t, IsStrict (particles (p t))) (i : ℕ) :
    Continuous (fun t => enhancedInteraction (p t) i) := by
  rw [← continuousOn_univ]
  exact (continuousOn_enhancedInteraction i).comp p.continuous.continuousOn
    (fun t _ => ⟨(hp t).2 i, fun j hji h => hji ((hp t).1.injective h)⟩)

theorem continuous_enhancedParticleDrift_path (η : ℝ) (i : ℕ) (p : Path OmegaPlus)
    (hp : ∀ t, IsStrict (particles (p t))) :
    Continuous (fun t => enhancedParticleDrift η i (p t)) :=
  ((continuous_particleCoordinate i).comp p.continuous).const_mul _ |>.add
    (continuous_enhancedInteraction_path p hp i)

/-- Time integral in the physical clock, using the real Lebesgue interval. -/
noncomputable def massTimeIntegral (f : Time → ℝ) (t : Time) : ℝ :=
  ∫ s in (0 : ℝ)..(t : ℝ), f s.toNNReal

private theorem continuous_time_gamma (p : Path OmegaPlus) :
    Continuous (fun s : ℝ => (gamma (p s.toNNReal) : ℝ)) :=
  (NNReal.continuous_coe.comp continuous_gamma).comp (p.continuous.comp continuous_real_toNNReal)

private theorem intervalIntegrable_of_le_pathGamma (p : Path OmegaPlus) {f : OmegaPlus → ℝ}
    (hm : Measurable f) (h₀ : ∀ a, 0 ≤ f a) (hγ : ∀ a, f a ≤ (gamma a : ℝ)) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ => f (p s.toNNReal)) volume a b := by
  apply ((continuous_time_gamma p).intervalIntegrable a b).mono_fun'
    (hm.comp (p.continuous.comp continuous_real_toNNReal).measurable).aestronglyMeasurable
  exact Eventually.of_forall fun s => by
    change ‖f (p s.toNNReal)‖ ≤ (gamma (p s.toNNReal) : ℝ)
    rw [Real.norm_of_nonneg (h₀ (p s.toNNReal))]
    exact hγ (p s.toNNReal)

theorem intervalIntegrable_particleMass (p : Path OmegaPlus) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ => mass (particles (p s.toNNReal))) volume a b :=
  intervalIntegrable_of_le_pathGamma p measurable_particleMass particleMass_nonneg mass_le_gamma a b

theorem intervalIntegrable_excessParticleMass (p : Path OmegaPlus) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ => excessParticleMass (p s.toNNReal)) volume a b :=
  intervalIntegrable_of_le_pathGamma p measurable_excessParticleMass
    excessParticleMass_nonneg excessParticleMass_le_gamma a b

theorem intervalIntegrable_prefixParticleMass (p : Path OmegaPlus) (M : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ => prefixParticleMass M (p s.toNNReal)) volume a b :=
  ((continuous_prefixParticleMass M).comp (p.continuous.comp continuous_real_toNNReal)).intervalIntegrable a b

theorem tendsto_massTimeIntegral_prefixParticleMass (p : Path OmegaPlus) (t : Time) :
    Tendsto (fun M => massTimeIntegral (fun s => prefixParticleMass M (p s)) t) atTop
      (𝓝 (massTimeIntegral (fun s => mass (particles (p s))) t)) := by
  unfold massTimeIntegral
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun s : ℝ => (gamma (p s.toNNReal) : ℝ))
  · exact Eventually.of_forall fun M =>
      ((continuous_prefixParticleMass M).comp (p.continuous.comp continuous_real_toNNReal)).aestronglyMeasurable
  · exact Eventually.of_forall fun M => Eventually.of_forall fun s _ => by
      rw [Real.norm_of_nonneg (prefixParticleMass_nonneg M (p s.toNNReal))]
      exact prefixParticleMass_le_gamma M (p s.toNNReal)
  · exact (continuous_time_gamma p).intervalIntegrable _ _
  · exact Eventually.of_forall fun s _ => tendsto_prefixParticleMass (p s.toNNReal)

theorem intervalIntegrable_prefixCrossTailInteraction (p : Path OmegaPlus)
    (hp : ∀ t, IsStrict (particles (p t))) (M : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ => prefixCrossTailInteraction M (p s.toNNReal)) volume a b := by
  have hsum : Continuous (fun s : ℝ => ∑ i ∈ range M, enhancedParticleDrift 0 i (p s.toNNReal)) :=
    continuous_finsetSum _ fun i _ => (continuous_enhancedParticleDrift_path 0 i p hp).comp continuous_real_toNNReal
  have h := (hsum.intervalIntegrable a b).sub ((intervalIntegrable_excessParticleMass p a b).const_mul (M : ℝ))
  convert h using 1
  funext s
  rw [sum_enhancedParticleDrift_eq 0 M _ (hp s.toNNReal)]
  simp

theorem monotone_massTimeIntegral_prefixCrossTailInteraction (p : Path OmegaPlus)
    (hp : ∀ t, IsStrict (particles (p t))) (M : ℕ) :
    Monotone (massTimeIntegral (fun s => prefixCrossTailInteraction M (p s))) := by
  intro s t hst
  unfold massTimeIntegral
  have h := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_prefixCrossTailInteraction p hp M 0 (s:ℝ))
    (intervalIntegrable_prefixCrossTailInteraction p hp M (s:ℝ) (t:ℝ))
  rw [← h]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg_of_forall
    (NNReal.coe_le_coe.mpr hst) (fun r => prefixCrossTailInteraction_nonneg M _ (hp r.toNNReal)))

/-- Summing the enhanced coordinate equation gives the finite mass balance
with `M` copies of the surplus and the uncancelled cross tail. -/
theorem prefixParticleMass_balance (η : ℝ) (p : Path OmegaPlus) (hp : ∀ t, IsStrict (particles (p t)))
    (J : ℕ → Time → ℝ)
    (hJ : ∀ i t, (particles (p t)).val i = (particles (p 0)).val i + J i t +
      massTimeIntegral (fun s => enhancedParticleDrift η i (p s)) t) (M : ℕ) (t : Time) :
    prefixParticleMass M (p t) = prefixParticleMass M (p 0) + (∑ i ∈ range M, J i t) +
      (-(η / 2) * massTimeIntegral (fun s => prefixParticleMass M (p s)) t +
        (M : ℝ) * massTimeIntegral (fun s => excessParticleMass (p s)) t +
        massTimeIntegral (fun s => prefixCrossTailInteraction M (p s)) t) := by
  have hI (i : ℕ) : IntervalIntegrable (fun s : ℝ => enhancedParticleDrift η i (p s.toNNReal)) volume 0 (t:ℝ) :=
    ((continuous_enhancedParticleDrift_path η i p hp).comp continuous_real_toNNReal).intervalIntegrable _ _
  have hP := (intervalIntegrable_prefixParticleMass p M 0 (t:ℝ)).const_mul (-(η/2))
  have hE := (intervalIntegrable_excessParticleMass p 0 (t:ℝ)).const_mul (M : ℝ)
  have hC := intervalIntegrable_prefixCrossTailInteraction p hp M 0 (t:ℝ)
  calc
    _ = ∑ i ∈ range M, ((particles (p 0)).val i + J i t +
          massTimeIntegral (fun s => enhancedParticleDrift η i (p s)) t) :=
      sum_congr rfl fun i _ => hJ i t
    _ = _ := by
      simp only [sum_add_distrib, prefixParticleMass]
      change (∑ i ∈ range M, (particles (p 0)).val i) + (∑ i ∈ range M, J i t) + _ = _
      congr 1
      unfold massTimeIntegral
      rw [← intervalIntegral.integral_finsetSum (fun i _ => hI i)]
      simp_rw [sum_enhancedParticleDrift_eq η M _ (hp _)]
      rw [intervalIntegral.integral_add (hP.add hE) hC, intervalIntegral.integral_add hP hE,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      rfl

/-- The surplus integral is zero as soon as the prefix noise is
sublinear along some sequence of growing prefixes. -/
theorem massTimeIntegral_excessParticleMass_eq_zero (η : ℝ) (p : Path OmegaPlus)
    (hp : ∀ t, IsStrict (particles (p t))) (J : ℕ → Time → ℝ)
    (hJ : ∀ i t, (particles (p t)).val i = (particles (p 0)).val i + J i t +
      massTimeIntegral (fun s => enhancedParticleDrift η i (p s)) t)
    (K : ℕ → ℕ) (hK : Tendsto K atTop atTop) (t : Time)
    (hsmall : Tendsto (fun n => (∑ i ∈ range (K n), J i t) / (K n : ℝ)) atTop (𝓝 0)) :
    massTimeIntegral (fun s => excessParticleMass (p s)) t = 0 := by
  apply le_antisymm _ (intervalIntegral.integral_nonneg_of_forall t.coe_nonneg
    (fun s => excessParticleMass_nonneg (p s.toNNReal)))
  have hKreal : Tendsto (fun n => (K n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hK
  have hP := (tendsto_prefixParticleMass (p t)).comp hK
  have hI := ((tendsto_massTimeIntegral_prefixParticleMass p t).comp hK).const_mul (η / 2)
  have hT := ((hP.add hI).div_atTop hKreal).sub hsmall
  rw [sub_zero] at hT
  apply ge_of_tendsto hT
  filter_upwards [hKreal.eventually_gt_atTop 0] with n hn
  obtain h := prefixParticleMass_balance η p hp J hJ (K n) t
  have hC : 0 ≤ massTimeIntegral (fun s => prefixCrossTailInteraction (K n) (p s)) t :=
    intervalIntegral.integral_nonneg_of_forall t.coe_nonneg
      (fun s => prefixCrossTailInteraction_nonneg _ _ (hp s.toNNReal))
  have hA : 0 ≤ prefixParticleMass (K n) (p 0) := prefixParticleMass_nonneg _ _
  rw [← sub_div, le_div_iff₀ hn]
  change massTimeIntegral (fun s => excessParticleMass (p s)) t * (K n : ℝ) ≤
    prefixParticleMass (K n) (p t) + (η / 2) *
      massTimeIntegral (fun s => prefixParticleMass (K n) (p s)) t - (∑ i ∈ range (K n), J i t)
  linarith only [h, hC, hA]

theorem ae_massIsExact_restrict_Ioc_of_surplus_zero (p : Path OmegaPlus) (t : Time)
    (h : massTimeIntegral (fun s => excessParticleMass (p s)) t = 0) :
    ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (t:ℝ)), MassIsExact (p r.toNNReal) := by
  have he := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae t.coe_nonneg
    (Eventually.of_forall fun r : ℝ => excessParticleMass_nonneg (p r.toNNReal))
    (intervalIntegrable_excessParticleMass p 0 (t:ℝ))).mp h
  exact he.mono fun r hr => (sub_eq_zero.mp hr).symm

theorem intervalIntegrable_infiniteDrift_of_strict_path (η : ℝ) (i : ℕ) (p : Path OmegaPlus)
    (hp : ∀ t, IsStrict (particles (p t))) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ => infiniteDrift η i (particles (p s.toNNReal))) volume a b := by
  have hE : IntervalIntegrable (fun s : ℝ => enhancedParticleDrift η i (p s.toNNReal)) volume a b :=
    ((continuous_enhancedParticleDrift_path η i p hp).comp continuous_real_toNNReal).intervalIntegrable a b
  convert hE.sub (intervalIntegrable_excessParticleMass p a b) using 1
  funext s
  rw [enhancedParticleDrift_eq_infiniteDrift_add_excess, add_sub_cancel_right]

/-- Removing the integrated surplus gives the literal drift in (13),
including on integration intervals with initial endpoint zero. -/
theorem massTimeIntegral_enhancedParticleDrift_eq_infiniteDrift (η : ℝ) (i : ℕ) (p : Path OmegaPlus)
    (hp : ∀ t, IsStrict (particles (p t))) (t : Time)
    (h : massTimeIntegral (fun s => excessParticleMass (p s)) t = 0) :
    massTimeIntegral (fun s => enhancedParticleDrift η i (p s)) t =
      massTimeIntegral (fun s => infiniteDrift η i (particles (p s))) t := by
  unfold massTimeIntegral at h ⊢
  simp_rw [enhancedParticleDrift_eq_infiniteDrift_add_excess]
  rw [intervalIntegral.integral_add (intervalIntegrable_infiniteDrift_of_strict_path η i p hp _ _)
    (intervalIntegrable_excessParticleMass p _ _), h, add_zero]

/-- A continuous term plus a nondecreasing term cannot fall below a
continuous pointwise upper bound at positive time if it agrees with that
bound almost everywhere. Use good times approaching from the left. -/
theorem eq_at_positive_of_ae_eq_of_continuous_add_monotone
    (c v g : Time → ℝ) (hc : Continuous c) (hv : Monotone v) (hg : Continuous g)
    (hle : ∀ t, c t + v t ≤ g t)
    (hae : ∀ t : Time, ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (t:ℝ)),
      c r.toNNReal + v r.toNNReal = g r.toNNReal) :
    ∀ t > 0, c t + v t = g t := by
  intro t ht
  apply le_antisymm (hle t)
  by_contra! h
  have hct : Continuous (fun r : ℝ => g r.toNNReal - c r.toNNReal) :=
    (hg.sub hc).comp continuous_real_toNNReal
  have hvlt : v t < g (t:ℝ).toNNReal - c (t:ℝ).toNNReal := by
    simpa using (lt_sub_iff_add_lt'.mpr h)
  have hnear : {r : ℝ | v t < g r.toNNReal - c r.toNNReal} ∈ 𝓝 (t:ℝ) :=
    (hct.tendsto _).eventually (lt_mem_nhds hvlt)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hnear
  let a := max 0 ((t : ℝ) - ε)
  have ha : a < (t : ℝ) := max_lt (NNReal.coe_lt_coe.mpr ht) (sub_lt_self _ hε)
  have hsub : Ioo a (t : ℝ) ⊆ Ioc (0 : ℝ) (t : ℝ) :=
    fun r hr => ⟨(le_max_left _ _).trans_lt hr.1, hr.2.le⟩
  have hV : volume (Ioo a (t : ℝ)) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr ha)).ne'
  let : NeBot (ae (volume.restrict (Ioo a (t : ℝ)))) := ae_restrict_neBot.mpr hV
  have hmem : ∀ᵐ r ∂volume.restrict (Ioo a (t : ℝ)), r ∈ Ioo a (t : ℝ) :=
    self_mem_ae_restrict measurableSet_Ioo
  obtain ⟨r, hr, he⟩ := (hmem.and
    (ae_restrict_of_ae_restrict_of_subset hsub (hae t))).exists
  have hrt : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hr.2.le
  have hdist : r ∈ Metric.ball (t:ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hr.2)]
    have hleft := (le_max_right (0:ℝ) ((t:ℝ)-ε)).trans_lt hr.1
    linarith only [hleft]
  have hlt := hball hdist
  change v t < g r.toNNReal - c r.toNNReal at hlt
  linarith only [hlt, he, hv hrt]

/-- Given the enhanced coordinate equations and a subsequential
continuous limit of accumulated noise, the surplus integrates to zero
and the enhancement is exact at every positive time. -/
theorem massIsExact_positive_of_enhancedParticleEquations (η : ℝ) (p : Path OmegaPlus)
    (hp : ∀ t, IsStrict (particles (p t))) (J : ℕ → Time → ℝ)
    (hJ : ∀ i t, (particles (p t)).val i = (particles (p 0)).val i + J i t +
      massTimeIntegral (fun s => enhancedParticleDrift η i (p s)) t)
    (K : ℕ → ℕ) (hK : Tendsto K atTop atTop) (U : Path ℝ)
    (hU : ∀ t, Tendsto (fun n => ∑ i ∈ range (K n), J i t) atTop (𝓝 (U t))) :
    (∀ t, massTimeIntegral (fun s => excessParticleMass (p s)) t = 0) ∧
      (∀ t > 0, MassIsExact (p t)) := by
  have hKreal : Tendsto (fun n => (K n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hK
  have hzero (t : Time) : massTimeIntegral (fun s => excessParticleMass (p s)) t = 0 :=
    massTimeIntegral_excessParticleMass_eq_zero η p hp J hJ K hK t ((hU t).div_atTop hKreal)
  refine ⟨hzero, ?_⟩
  let c (t : Time) := mass (particles (p 0)) + U t +
    (-(η / 2)) * massTimeIntegral (fun s => mass (particles (p s))) t
  let v (t : Time) := mass (particles (p t)) - c t
  have hc : Continuous c := (continuous_const.add U.continuous).add
    (((intervalIntegral.continuous_primitive (intervalIntegrable_particleMass p) 0).comp
      NNReal.continuous_coe).const_mul (-(η / 2)))
  have hV (t : Time) : Tendsto
      (fun n => massTimeIntegral (fun s => prefixCrossTailInteraction (K n) (p s)) t) atTop (𝓝 (v t)) := by
    have h0 := (tendsto_prefixParticleMass (p 0)).comp hK
    have ht := (tendsto_prefixParticleMass (p t)).comp hK
    have hi := ((tendsto_massTimeIntegral_prefixParticleMass p t).comp hK).const_mul (-(η / 2))
    refine (ht.sub ((h0.add (hU t)).add hi)).congr fun n => ?_
    have hb := prefixParticleMass_balance η p hp J hJ (K n) t
    rw [hzero t, mul_zero, add_zero] at hb
    change prefixParticleMass (K n) (p t) -
      (prefixParticleMass (K n) (p 0) + (∑ i ∈ range (K n), J i t) +
        (-(η / 2)) * massTimeIntegral (fun s => prefixParticleMass (K n) (p s)) t) =
      massTimeIntegral (fun s => prefixCrossTailInteraction (K n) (p s)) t
    linarith only [hb]
  have hv : Monotone v := fun s t hst => le_of_tendsto_of_tendsto' (hV s) (hV t)
    (fun n => monotone_massTimeIntegral_prefixCrossTailInteraction p hp (K n) hst)
  have hcv (t : Time) : c t + v t = mass (particles (p t)) := by dsimp [v]; ring
  have hγ : Continuous (fun t => (gamma (p t) : ℝ)) :=
    (NNReal.continuous_coe.comp continuous_gamma).comp p.continuous
  have h := eq_at_positive_of_ae_eq_of_continuous_add_monotone c v (fun t => (gamma (p t) : ℝ)) hc hv hγ
    (fun t => (hcv t).trans_le (mass_le_gamma (p t)))
    (fun t => (ae_massIsExact_restrict_Ioc_of_surplus_zero p t (hzero t)).mono fun _ hr => (hcv _).trans hr)
  intro t ht
  exact (hcv t).symm.trans (h t ht)

end ISDE
