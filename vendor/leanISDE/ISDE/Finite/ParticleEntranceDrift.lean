import ISDE.Finite.VandermondeTransform
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Integrability of the finite interaction through time zero. For a continuous
nonnegative path that is strictly ordered at positive times, summing the
coordinate equations through a prefix cancels its internal forces. The
crossing terms have one sign, so they have finite integrals at entrance. -/

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace ISDE.Finite

variable {N : ℕ}

private def lowerIndices (k : Fin N) : Finset (Fin N) := Finset.univ.filter (· ≤ k)

private def upperIndices (k : Fin N) : Finset (Fin N) := Finset.univ.filter (k < ·)

/-- The remaining force after summing the interaction over coordinates `i ≤ k`. -/
noncomputable def particleCrossInteraction (k : Fin N) (x : Fin N → ℝ) : ℝ :=
  ∑ i ∈ lowerIndices k, ∑ j ∈ upperIndices k, interaction x i j

private noncomputable def particlePrefixRegularDrift (η : ℝ) (k : Fin N) (x : Fin N → ℝ) : ℝ :=
  ∑ i ∈ lowerIndices k, (-(η/2) * x i + 1/2)

private theorem interaction_swap_eq_neg (x : Fin N → ℝ) (i j : Fin N) :
    interaction x j i = -interaction x i j := by
  by_cases hj : j = i
  · subst j
    simp [interaction]
  · simp only [interaction, ite_eq_right hj, ite_eq_right (Ne.symm hj)]
    rw [show x j-x i = -(x i-x j) by ring, div_neg, mul_comm (x j) (x i)]

private theorem interaction_nonneg_of_lt (x : Fin N → ℝ) (hS : StrictAnti x)
    (hP : ∀ i, 0 ≤ x i) {i j : Fin N} (hij : i < j) : 0 ≤ interaction x i j := by
  rw [interaction, ite_eq_right hij.ne.symm]
  exact div_nonneg (mul_nonneg (hP _) (hP _)) (sub_nonneg.mpr (hS hij).le)

private theorem sum_interaction_lowerIndices (k : Fin N) (x : Fin N → ℝ) :
    (∑ i ∈ lowerIndices k, ∑ j, interaction x i j) = particleCrossInteraction k x := by
  let L := lowerIndices k
  let U := upperIndices k
  have hPartition (i : Fin N) : (∑ j, interaction x i j) =
      (∑ j ∈ L, interaction x i j) + ∑ j ∈ U, interaction x i j := by
    symm
    simpa only [L,U,lowerIndices,upperIndices,not_le] using
      Finset.sum_filter_add_sum_filter_not Finset.univ (· ≤ k) (interaction x i)
  have hNeg (j : Fin N) : (∑ i ∈ L, interaction x i j) = -(∑ i ∈ L, interaction x j i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ => interaction_swap_eq_neg x j i)
  have hCancel : (∑ i ∈ L, ∑ j ∈ L, interaction x i j) = 0 := by
    have he : (∑ i ∈ L, ∑ j ∈ L, interaction x i j) = -(∑ i ∈ L, ∑ j ∈ L, interaction x i j) := by
      calc
        _ = ∑ j ∈ L, ∑ i ∈ L, interaction x i j := Finset.sum_comm
        _ = _ := by simp only [hNeg, Finset.sum_neg_distrib]
    linarith only [he]
  change (∑ i ∈ L, ∑ j, interaction x i j) = ∑ i ∈ L, ∑ j ∈ U, interaction x i j
  simp only [hPartition, Finset.sum_add_distrib, hCancel, zero_add]

theorem sum_unscaledInteractingDrift_prefix (η : ℝ) (k : Fin N) (x : Fin N → ℝ) :
    (∑ i ∈ lowerIndices k, unscaledInteractingDrift η x i) =
      particlePrefixRegularDrift η k x + particleCrossInteraction k x := by
  rw [← sum_interaction_lowerIndices, particlePrefixRegularDrift, ← Finset.sum_add_distrib]
  rfl

private theorem crossingInteraction_nonneg (k : Fin N) (x : Fin N → ℝ)
    (hS : StrictAnti x) (hP : ∀ i, 0 ≤ x i) : 0 ≤ particleCrossInteraction k x := by
  apply Finset.sum_nonneg
  intro i hi
  apply Finset.sum_nonneg
  intro j hj
  have hik : i ≤ k := (Finset.mem_filter.mp hi).2
  have hkj : k < j := (Finset.mem_filter.mp hj).2
  exact interaction_nonneg_of_lt x hS hP (hik.trans_lt hkj)

private theorem interaction_continuousOn_of_strict_on_positive
    (X : ℝ≥0 → Fin N → ℝ) (hX : Continuous X) (hS : ∀ t > 0, StrictAnti (X t)) (i j : Fin N) :
    ContinuousOn (fun r : ℝ => interaction (X r.toNNReal) i j) (Ioi 0) := by
  have h (i : Fin N) : Continuous (fun r : ℝ => X r.toNNReal i) :=
    ((continuous_apply i).comp hX).comp continuous_real_toNNReal
  by_cases hj : j = i
  · simpa only [interaction, ite_eq_left hj] using
      (continuous_const.continuousOn : ContinuousOn (fun _ : ℝ => (0:ℝ)) (Ioi 0))
  · simp only [interaction, ite_eq_right hj]
    exact ((h i).mul (h j)).continuousOn.div ((h i).sub (h j)).continuousOn fun r hr =>
      sub_ne_zero.mpr fun he => hj ((hS r.toNNReal (Real.toNNReal_pos.mpr hr)).injective he).symm

private theorem crossingInteraction_continuousOn_of_strict_on_positive
    (X : ℝ≥0 → Fin N → ℝ) (hX : Continuous X) (hS : ∀ t > 0, StrictAnti (X t)) (k : Fin N) :
    ContinuousOn (fun r : ℝ => particleCrossInteraction k (X r.toNNReal)) (Ioi 0) := by
  apply continuousOn_finsetSum _ fun i _ => ?_
  exact continuousOn_finsetSum _ fun j _ => interaction_continuousOn_of_strict_on_positive X hX hS i j

set_option maxHeartbeats 1000000 in
/-- A continuous primitive for the nonnegative crossing force extends its
integrability back to time zero. The displayed identity is only assumed for
strictly positive lower endpoints. -/
theorem integrableOn_particleCrossInteraction_of_positiveTime_eq
    (X : ℝ≥0 → Fin N → ℝ) (hX : Continuous X) (hS : ∀ t > 0, StrictAnti (X t))
    (hP : ∀ t i, 0 ≤ X t i) (k : Fin N) (J : ℝ≥0 → ℝ) (hJ : Continuous J)
    (hEq : ∀ s t : ℝ≥0, 0 < s → s ≤ t →
      (∫ r in Ioc (s:ℝ) (t:ℝ), particleCrossInteraction k (X r.toNNReal)) = J t - J s)
    (T : ℝ≥0) : IntegrableOn (fun r : ℝ => particleCrossInteraction k (X r.toNNReal)) (Ioc 0 (T:ℝ)) := by
  by_cases hT : T = 0
  · subst T
    simp
  let a (n : ℕ) := (T:ℝ) * (1/((n:ℝ)+1))
  let F (r : ℝ) := particleCrossInteraction k (X r.toNNReal)
  have ha0 (n : ℕ) : 0 < a n := mul_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hT)) (by positivity)
  have haT (n : ℕ) : a n ≤ (T:ℝ) := by
    apply mul_le_of_le_one_right T.coe_nonneg
    apply (div_le_iff₀ (by positivity)).mpr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have haR (n : ℕ) : ((a n).toNNReal:ℝ) = a n := Real.coe_toNNReal _ (ha0 n).le
  have hFint (n : ℕ) : IntegrableOn F (Ioc (a n) (T:ℝ)) := by
    refine ((crossingInteraction_continuousOn_of_strict_on_positive X hX hS k).mono
      (fun r hr => (ha0 n).trans_le (mem_Icc.mp hr).1)).intervalIntegrable_of_Icc (haT n) |>.1
  have haLim : Tendsto a atTop (𝓝 0) := by
    simpa only [a,mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (T:ℝ)
  obtain ⟨C,hC⟩ := (isCompact_Icc.image hJ.norm (s := Icc (0:ℝ≥0) T)).bddAbove
  have hb (s : ℝ≥0) (hs : s ≤ T) : ‖J s‖ ≤ C := hC (mem_image_of_mem _ ⟨zero_le,hs⟩)
  apply integrableOn_Ioc_of_intervalIntegral_norm_bounded_left hFint haLim (I := 2*C)
  apply Eventually.of_forall
  intro n
  have hn : ∀ᵐ r ∂(volume.restrict (Ioc (a n) (T:ℝ))), ‖F r‖ = F r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    apply Real.norm_of_nonneg
    have hpos : 0 < r.toNNReal := Real.toNNReal_pos.mpr ((ha0 n).trans hr.1)
    exact crossingInteraction_nonneg k _ (hS _ hpos) (hP _)
  rw [integral_congr_ae hn]
  have hPos : 0 < (a n).toNNReal := Real.toNNReal_pos.mpr (ha0 n)
  have hLe : (a n).toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe).mpr (haT n)
  have he := hEq (a n).toNNReal T hPos hLe
  rw [haR n] at he
  change (∫ r in Ioc (a n) (T:ℝ), F r) = _ at he
  rw [he]
  calc
    _ ≤ ‖J T - J (a n).toNNReal‖ := le_abs_self _
    _ ≤ ‖J T‖ + ‖J (a n).toNNReal‖ := norm_sub_le _ _
    _ ≤ 2*C := by linarith only [hb T le_rfl, hb (a n).toNNReal hLe]

private theorem continuousOn_unscaledInteractingDrift_of_strict_on_positive (η : ℝ)
    (X : ℝ≥0 → Fin N → ℝ) (hX : Continuous X) (hS : ∀ t > 0, StrictAnti (X t)) (i : Fin N) :
    ContinuousOn (fun r : ℝ => unscaledInteractingDrift η (X r.toNNReal) i) (Ioi 0) := by
  apply ContinuousOn.add
  · exact (((((continuous_apply i).comp hX).comp continuous_real_toNNReal).const_mul _).add
      continuous_const).continuousOn
  · exact continuousOn_finsetSum _ fun j _ => interaction_continuousOn_of_strict_on_positive X hX hS i j

private theorem continuous_particlePrefixRegularDrift (η : ℝ) (k : Fin N) :
    Continuous (particlePrefixRegularDrift η k) := by
  apply continuous_finsetSum
  intro i _
  exact ((continuous_apply i : Continuous (fun x : Fin N → ℝ => x i)).const_mul (-(η/2))).add
    (continuous_const (y := (1/2:ℝ)))

set_option maxHeartbeats 1200000 in
/-- Integrability of every pair force through zero is a consequence of the
coordinate equation on positive-time prefixes with a continuous noise term. -/
theorem integrableOn_interaction_of_positiveTime_equation (η : ℝ)
    (X J : ℝ≥0 → Fin N → ℝ) (hX : Continuous X) (hJ : Continuous J)
    (hS : ∀ t > 0, StrictAnti (X t)) (hP : ∀ t i, 0 ≤ X t i)
    (hEq : ∀ (s t : ℝ≥0) (i : Fin N), 0 < s → s ≤ t →
      X t i = X s i + (∫ r in Ioc (s:ℝ) (t:ℝ), unscaledInteractingDrift η (X r.toNNReal) i) +
        (J t i - J s i)) (i j : Fin N) (T : ℝ≥0) :
    IntegrableOn (fun r : ℝ => interaction (X r.toNNReal) i j) (Ioc 0 (T:ℝ)) := by
  let V (k : Fin N) (r : ℝ) := particlePrefixRegularDrift η k (X r.toNNReal)
  let A (k : Fin N) (u : ℝ≥0) := ∑ i ∈ lowerIndices k, (X u i - J u i)
  let R (k : Fin N) (u : ℝ≥0) := A k u - ∫ r in (0:ℝ)..(u:ℝ), V k r
  have hV (k : Fin N) : Continuous (V k) :=
    (continuous_particlePrefixRegularDrift η k).comp (hX.comp continuous_real_toNNReal)
  have hR (k : Fin N) : Continuous (R k) := by
    apply Continuous.sub
    · exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp (hX.sub hJ)
    · exact (intervalIntegral.continuous_primitive (fun a b => (hV k).intervalIntegrable a b) 0).comp
        continuous_subtype_val
  have hRC (k : Fin N) (s t : ℝ≥0) (hs : 0 < s) (hst : s ≤ t) :
      (∫ r in Ioc (s:ℝ) (t:ℝ), particleCrossInteraction k (X r.toNNReal)) = R k t - R k s := by
    have hp (r : ℝ) (hr : r ∈ Icc (s:ℝ) (t:ℝ)) : r ∈ Ioi (0:ℝ) := (NNReal.coe_pos.mpr hs).trans_le hr.1
    have hst' : (s:ℝ) ≤ (t:ℝ) := NNReal.coe_le_coe.mpr hst
    have hInt (i : Fin N) : IntegrableOn (fun r : ℝ => unscaledInteractingDrift η (X r.toNNReal) i)
        (Ioc (s:ℝ) (t:ℝ)) :=
      (ContinuousOn.intervalIntegrable_of_Icc hst'
        ((continuousOn_unscaledInteractingDrift_of_strict_on_positive η X hX hS i).mono hp)).1
    have hCrossInt : IntegrableOn (fun r : ℝ => particleCrossInteraction k (X r.toNNReal))
        (Ioc (s:ℝ) (t:ℝ)) :=
      (ContinuousOn.intervalIntegrable_of_Icc hst'
        ((crossingInteraction_continuousOn_of_strict_on_positive X hX hS k).mono hp)).1
    have he : A k t - A k s = ∑ i ∈ lowerIndices k,
        ∫ r in Ioc (s:ℝ) (t:ℝ), unscaledInteractingDrift η (X r.toNNReal) i := by
      unfold A
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      linarith only [hEq s t i hs hst]
    rw [← integral_finsetSum _ (fun i _ => hInt i)] at he
    simp_rw [sum_unscaledInteractingDrift_prefix] at he
    change A k t - A k s = ∫ r in Ioc (s:ℝ) (t:ℝ), (V k r + particleCrossInteraction k (X r.toNNReal)) at he
    rw [integral_add ((hV k).intervalIntegrable (s:ℝ) (t:ℝ)).1 hCrossInt] at he
    have hReg := intervalIntegral.integral_add_adjacent_intervals
      ((hV k).intervalIntegrable (μ := volume) (0:ℝ) (s:ℝ))
      ((hV k).intervalIntegrable (μ := volume) (s:ℝ) (t:ℝ))
    rw [intervalIntegral.integral_of_le hst'] at hReg
    dsimp only [R]
    linarith only [he,hReg]
  have hCross (k : Fin N) := integrableOn_particleCrossInteraction_of_positiveTime_eq
    X hX hS hP k (R k) (hR k) (hRC k) T
  have hPair (a b : Fin N) (hab : a < b) :
      IntegrableOn (fun r : ℝ => interaction (X r.toNNReal) a b) (Ioc (0:ℝ) (T:ℝ)) := by
    have hXm (i : Fin N) : Measurable (fun r : ℝ => X r.toNNReal i) :=
      (((continuous_apply i).comp hX).comp continuous_real_toNNReal).measurable
    have hPm : Measurable (fun r : ℝ => interaction (X r.toNNReal) a b) := by
      simp only [interaction, ite_eq_right hab.ne.symm]
      exact ((hXm a).mul (hXm b)).div ((hXm a).sub (hXm b))
    apply (hCross a).mono' hPm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    let z := X r.toNNReal
    have hs : StrictAnti z := hS _ (Real.toNNReal_pos.mpr hr.1)
    have hz : ∀ i, 0 ≤ z i := hP _
    have hn (u v : Fin N) (hu : u ∈ lowerIndices a) (hv : v ∈ upperIndices a) :
        0 ≤ interaction z u v := interaction_nonneg_of_lt z hs hz
      ((Finset.mem_filter.mp hu).2.trans_lt (Finset.mem_filter.mp hv).2)
    have ha : a ∈ lowerIndices a := by simp [lowerIndices]
    have hb : b ∈ upperIndices a := by simp [upperIndices,hab]
    change ‖interaction z a b‖ ≤ particleCrossInteraction a z
    rw [Real.norm_of_nonneg (interaction_nonneg_of_lt z hs hz hab)]
    calc
      _ ≤ ∑ v ∈ upperIndices a, interaction z a v := Finset.single_le_sum (fun v hv => hn a v ha hv) hb
      _ ≤ _ := Finset.single_le_sum (fun u hu => Finset.sum_nonneg fun v hv => hn u v hu hv) ha
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hPair i j hij
  · simp [interaction]
  · exact (hPair j i hji).neg.congr (Eventually.of_forall fun r => (interaction_swap_eq_neg _ j i).symm)

set_option maxHeartbeats 1200000 in
/-- The positive-time equations determine the literal coordinate equation
through a continuous nonnegative entrance, with locally integrable drift. -/
theorem unscaledParticleEquation_from_positive_times (η : ℝ)
    (X J : ℝ≥0 → Fin N → ℝ) (hX : Continuous X) (hJ : Continuous J)
    (hS : ∀ t > 0, StrictAnti (X t)) (hP : ∀ t i, 0 ≤ X t i)
    (hEq : ∀ (s t : ℝ≥0) (i : Fin N), 0 < s → s ≤ t →
      X t i = X s i + (∫ r in Ioc (s:ℝ) (t:ℝ), unscaledInteractingDrift η (X r.toNNReal) i) +
        (J t i - J s i)) :
    (∀ (i : Fin N) (a b : ℝ), IntervalIntegrable
      (fun r : ℝ => unscaledInteractingDrift η (X r.toNNReal) i) volume a b) ∧
    ∀ (t : ℝ≥0) (i : Fin N),
      X t i = X 0 i + (∫ r in Ioc (0:ℝ) (t:ℝ), unscaledInteractingDrift η (X r.toNNReal) i) +
        (J t i - J 0 i) := by
  let f (i : Fin N) (r : ℝ) := unscaledInteractingDrift η (X r.toNNReal) i
  have hIoc (i : Fin N) (T : ℝ≥0) : IntegrableOn (f i) (Ioc (0:ℝ) (T:ℝ)) := by
    let g (r : ℝ) := -(η/2) * X r.toNNReal i + 1/2
    have hg : Continuous g :=
      (((continuous_apply i).comp (hX.comp continuous_real_toNNReal)).const_mul _).add continuous_const
    have hSum : IntegrableOn (fun r : ℝ => ∑ j, interaction (X r.toNNReal) i j) (Ioc (0:ℝ) (T:ℝ)) :=
      integrable_finsetSum _ (fun j _ => integrableOn_interaction_of_positiveTime_equation η X J hX hJ hS hP hEq i j T)
    exact ((hg.intervalIntegrable (0:ℝ) (T:ℝ)).1).add hSum
  have hI₀ (i : Fin N) (b : ℝ) : IntervalIntegrable (f i) volume 0 b := by
    by_cases hb : 0 ≤ b
    · have hh := hIoc i b.toNNReal
      rw [Real.coe_toNNReal _ hb] at hh
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr hh
    · have hb₀ : b ≤ 0 := le_of_lt (not_le.mp hb)
      apply IntervalIntegrable.symm
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb₀]
      have hConst : IntegrableOn (fun _ : ℝ => f i 0) (Ioc b 0) :=
        (continuous_const.intervalIntegrable b 0).1
      apply hConst.congr
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      simp only [f, Real.toNNReal_eq_zero.mpr hr.2, Real.toNNReal_zero]
  have hInt (i : Fin N) (a b : ℝ) : IntervalIntegrable (f i) volume a b :=
    (hI₀ i a).symm.trans (hI₀ i b)
  refine ⟨hInt, ?_⟩
  intro t i
  by_cases ht : t = 0
  · subst t
    simp
  let G (s : ℝ≥0) := X s i - J s i - ∫ r in (0:ℝ)..(s:ℝ), f i r
  have hG : Continuous G := by
    apply Continuous.sub
    · exact (continuous_apply i).comp (hX.sub hJ)
    · exact (intervalIntegral.continuous_primitive (hInt i) 0).comp continuous_subtype_val
  have hClosed : IsClosed {s | G s = G t} := isClosed_eq hG continuous_const
  have hSub : Ioc (0:ℝ≥0) t ⊆ {s | G s = G t} := by
    intro s hs
    have hst : (s:ℝ) ≤ (t:ℝ) := NNReal.coe_le_coe.mpr hs.2
    have he : X t i = X s i + (∫ r in Ioc (s:ℝ) (t:ℝ), f i r) + (J t i - J s i) := hEq s t i hs.1 hs.2
    rw [← intervalIntegral.integral_of_le hst] at he
    have hAdd := intervalIntegral.integral_add_adjacent_intervals (hI₀ i (s:ℝ)) (hInt i (s:ℝ) (t:ℝ))
    change G s = G t
    dsimp only [G]
    linarith only [he,hAdd]
  have hzero : (0:ℝ≥0) ∈ closure (Ioc (0:ℝ≥0) t) := by
    rw [closure_Ioc (Ne.symm ht)]
    exact ⟨zero_le,zero_le⟩
  have hEq₀ : G 0 = G t := closure_minimal hSub hClosed hzero
  simp only [G, NNReal.coe_zero, intervalIntegral.integral_same, sub_zero] at hEq₀
  change X t i = X 0 i + (∫ r in Ioc (0:ℝ) (t:ℝ), f i r) + (J t i - J 0 i)
  rw [← intervalIntegral.integral_of_le t.coe_nonneg]
  linarith only [hEq₀]

end ISDE.Finite
