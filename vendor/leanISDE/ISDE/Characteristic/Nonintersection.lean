import ISDE.Characteristic.ParticleLogExitLaw
import ISDE.Characteristic.CrossGapExit
import ISDE.Characteristic.StoppedExitLimit
import ISDE.StateApprox

/-! Strict finite approximations and the common path law used for
the nonintersection induction of Theorem 4.3. -/

open Filter MeasureTheory Set
open scoped Topology NNReal

namespace ISDE

private theorem ae_scaledPathLaw_coordinate_positive {η : ℝ} (F : FiniteSystem η)
    (n : ℕ) (x : WFin (n+1)) (hx : StrictAnti x.val ∧ ∀ i, 0 < x.val i) (i : Fin (n+1)) :
    ∀ᵐ p ∂(scaledPathLaw F n x).toMeasure, ∀ t, 0 < particleCoordinatePath i.val p t := by
  rw [scaledPathLaw, ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff measurable_embedPath.aemeasurable
    ((continuous_particleCoordinatePath i.val).measurable measurableSet_path_positive)).2
  filter_upwards [(F.spec n x).1] with p hp t
  have h := (hp.2.2 hx t).2 i
  change 0 < pad (p t) i.val
  simpa only [pad, dite_eq_left i.isLt] using h

private noncomputable def initialRelativeGap (i : ℕ) (a : OmegaPlus) : ℝ :=
  if i = 0 then 1 else 1 - (particles a).val i / (particles a).val (i-1)

private theorem initialRelativeGap_pos (a : OmegaPlus) (ha : IsStrict (particles a)) (i : ℕ) :
    0 < initialRelativeGap i a := by
  by_cases hi : i = 0
  · simp [initialRelativeGap, hi]
  · rw [initialRelativeGap, ite_eq_right hi]
    exact sub_pos.mpr ((div_lt_one (ha.2 (i-1))).mpr (ha.1 (by omega)))

private theorem continuousAt_initialRelativeGap (a : OmegaPlus) (ha : IsStrict (particles a)) (i : ℕ) :
    ContinuousAt (initialRelativeGap i) a := by
  by_cases hi : i = 0
  · have he : initialRelativeGap i = fun _ => 1 := by
      funext b
      simp [initialRelativeGap, hi]
    rw [he]
    exact continuousAt_const
  · have he : initialRelativeGap i = fun b =>
        1 - (particles b).val i / (particles b).val (i-1) := by
      funext b
      simp [initialRelativeGap, hi]
    rw [he]
    have hc (j : ℕ) : Continuous (fun b : OmegaPlus => (particles b).val j) :=
      (continuous_apply j).comp (continuous_subtype_val.comp continuous_particles)
    exact continuousAt_const.sub ((hc i).continuousAt.div (hc _).continuousAt (ha.2 _).ne')

private theorem eventually_scaled_initial_bounds (a : OmegaPlus) (ha : IsStrict (particles a))
    (k : ℕ) {l u δ : ℝ} (hl : l < (particles a).val k) (hu : (particles a).val k < u)
    (hδ : δ < initialRelativeGap k a) :
    ∀ᶠ n in atTop, ∀ (hk : k < n+1),
      l ≤ (approximateScaled a n).val ⟨k,hk⟩ ∧
      (particles a).val k / 2 ≤ (approximateScaled a n).val ⟨k,hk⟩ ∧
      (approximateScaled a n).val ⟨k,hk⟩ ≤ u ∧
      δ ≤ finitePreviousRelativeGap ⟨k,hk⟩ (approximateScaled a n).val := by
  have hc := tendsto_embedScaled_approximateScaled a
  have hp := (((continuous_apply k).comp (continuous_subtype_val.comp continuous_particles)).tendsto a).comp hc
  have hg := (continuousAt_initialRelativeGap a ha k).tendsto.comp hc
  filter_upwards [hp.eventually_const_lt hl, hp.eventually_const_lt (half_lt_self (ha.2 k)),
    hp.eventually_lt_const hu, hg.eventually_const_lt hδ] with n hn hn' hm hb hk
  have he : (particles (embedScaled (approximateScaled a n))).val k =
      (approximateScaled a n).val ⟨k,hk⟩ := by
    change pad (approximateScaled a n) k = _
    exact dite_eq_left hk
  simp only [Function.comp_apply] at hn hn' hm hb
  rw [he] at hn hn' hm
  refine ⟨hn.le, hn'.le, hm.le, ?_⟩
  rw [finitePreviousRelativeGap_eq_padded]
  exact hb.le

private theorem eventually_scaled_initial_crossGapBound (a : OmegaPlus)
    (ha : IsStrict (particles a)) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ h : k+1 < n+1,
      crossGapBarrier ⟨k+1,h⟩ (approximateScaled a n) ≤ C := by
  let R (n : ℕ) := n + (k+1) + 1
  let x (n : ℕ) : WFin (R n) := approximateScaled a (n+(k+1))
  have hk (n : ℕ) : k+1 < R n := by dsimp [R]; omega
  have hx : Tendsto (fun n => embedScaled (x n)) atTop (𝓝 a) :=
    (tendsto_embedScaled_approximateScaled a).comp (tendsto_add_atTop_nat (k+1))
  obtain ⟨C,hC⟩ := eventually_crossGapBarrier_le_of_tendsto x hk a ha hx
    (Eventually.of_forall fun n => (approximateScaled_strict a ha (n+(k+1))).1)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hC
  refine ⟨max C 0, le_max_right _ _, eventually_atTop.mpr ⟨n₀+(k+1), fun n hn h => ?_⟩⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show k+1 ≤ n by omega)
  exact (hn₀ m (by omega)).trans (le_max_left _ _)

private def relativeGapExitEvent (k : ℕ) (δ ε : ℝ) (T : Time) : Set (Path OmegaPlus) :=
  {p | cappedDownwardHitTime T δ (previousRelativeGapPath (k+1) p) <
    cappedDownwardHitTime T ε (particleCoordinatePath k p)}

private theorem measurableSet_relativeGapExitEvent (k : ℕ) (δ ε : ℝ) (T : Time) :
    MeasurableSet (relativeGapExitEvent k δ ε T) :=
  measurableSet_lt ((measurable_cappedDownwardHitTime T δ).comp
    (measurable_previousRelativeGapPath (k+1)))
    ((measurable_cappedDownwardHitTime T ε).comp (continuous_particleCoordinatePath k).measurable)

private theorem relativeGapExitEvent_probability_le {η : ℝ} (F : FiniteSystem η)
    {n : ℕ} (x : WFin (n+1)) (hx : StrictAnti x.val ∧ ∀ i, 0 < x.val i)
    (k : ℕ) (hk : k+1 < n+1) {δ ε : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1) (hε : 0 < ε)
    (hHead : ε ≤ x.val ⟨k, (Nat.lt_succ_self k).trans hk⟩)
    (hR : crossGapBarrier ⟨k+1, hk⟩ x ≤ Real.log δ⁻¹) (T : Time) :
    (scaledPathLaw F n x).toMeasure.real (relativeGapExitEvent k δ ε T) ≤
      (crossGapBarrier ⟨k+1, hk⟩ x + ((k+1 : ℕ) : ℝ) / (2*ε) * (T:ℝ)) / Real.log δ⁻¹ := by
  let i : Fin (n+1) := ⟨k, (Nat.lt_succ_self k).trans hk⟩
  let j : Fin (n+1) := ⟨k+1, hk⟩
  let μ := (scaledPathLaw F n x).toMeasure
  let A := {p : Path OmegaPlus | ∃ s ≤ T,
    1 - (particles (p s)).val j.val / (particles (p s)).val i.val ≤ δ ∧
      ∀ r ≤ s, ε < (particles (p r)).val i.val}
  have hsub : relativeGapExitEvent k δ ε T ≤ᵐ[μ] A := by
    filter_upwards [ae_scaledPathLaw_coordinate_positive F n x hx i] with p hp he
    let G := previousRelativeGapPath (k+1) p
    let t := cappedDownwardHitTime T δ G
    change t < cappedDownwardHitTime T ε (particleCoordinatePath k p) at he
    have ht : t < T := he.trans_le (cappedDownwardHitTime_le_cap _ _ _)
    have hδt := le_level_at_cappedDownwardHitTime T δ G ht
    change previousRelativeGapPath (k+1) p t ≤ δ at hδt
    rw [previousRelativeGapPath_succ, relativeGapPath_apply_of_pos hp] at hδt
    refine ⟨t, ht.le, hδt, fun r hr => ?_⟩
    exact level_lt_before_cappedDownwardHitTime _ _ _ (hr.trans_lt he)
  have hA : μ.real (relativeGapExitEvent k δ ε T) ≤ μ.real A :=
    ENNReal.toReal_mono (measure_ne_top _ _) hsub.measure_le
  refine hA.trans (ISDE.Finite.scaledPathLaw_relativeGap_probability_le F n x hx j i ?_ ?_
    hδ hδ₁ hε hHead hR T)
  · exact Nat.lt_succ_self k
  · intro l hl
    change l.val < k+1 at hl
    exact Nat.le_of_lt_succ hl

/-- The limiting paths from a strict positive initial particle configuration
are strictly positive and strictly ordered simultaneously at all times. -/
theorem ae_strict_pointLaw_of_isScalingLimit {η : ℝ} (F : FiniteSystem η)
    {P : MarkovSemigroup OmegaPlus} (Q : PathFamily P) (hScale : IsScalingLimit F Q)
    (a : OmegaPlus) (ha : IsStrict (particles a)) :
    ∀ᵐ p ∂(pointLaw Q a).toMeasure, ∀ t, IsStrict (particles (p t)) := by
  letI := polishSpace_path OmegaPlus
  let ν (n : ℕ) := scaledPathLaw F n (approximateScaled a n)
  have hWeak : Tendsto ν atTop (𝓝 (pointLaw Q a)) :=
    (hScale a (approximateScaled a) (tendsto_embedScaled_approximateScaled a)).1
  obtain ⟨c, hν, hc, hconv⟩ := Skorokhod.exists_coupling_of_weak_tendsto ν (pointLaw Q a) hWeak
  let μ := c.toMeasure
  let W := (ℕ → Path OmegaPlus) × Path OmegaPlus
  have hwm (n : ℕ) : Measurable (fun w : W => w.1 n) :=
    (measurable_pi_apply n).comp measurable_fst
  have hνm (n : ℕ) : μ.map (fun w : W => w.1 n) = (ν n).toMeasure := by
    rw [← ProbabilityMeasure.toMeasure_map, hν n]
  have hcm : μ.map (Prod.snd : W → Path OmegaPlus) = (pointLaw Q a).toMeasure := by
    rw [← ProbabilityMeasure.toMeasure_map, hc]
  let Xn (k n : ℕ) (w : W) := particleCoordinatePath k (w.1 n)
  let X (k : ℕ) (w : W) := particleCoordinatePath k w.2
  let Gn (k n : ℕ) (w : W) := previousRelativeGapPath k (w.1 n)
  let G (k : ℕ) (w : W) := previousRelativeGapPath k w.2
  have hXm (k n : ℕ) : AEMeasurable (Xn k n) μ :=
    ((continuous_particleCoordinatePath k).measurable.comp (hwm n)).aemeasurable
  have hXmeas (k : ℕ) : AEMeasurable (X k) μ :=
    ((continuous_particleCoordinatePath k).measurable.comp measurable_snd).aemeasurable
  have hGm (k n : ℕ) : AEMeasurable (Gn k n) μ :=
    ((measurable_previousRelativeGapPath k).comp (hwm n)).aemeasurable
  have hGmeas (k : ℕ) : AEMeasurable (G k) μ :=
    ((measurable_previousRelativeGapPath k).comp measurable_snd).aemeasurable
  have hXconv (k : ℕ) : ∀ᵐ w ∂μ, Tendsto (fun n => Xn k n w) atTop (𝓝 (X k w)) :=
    hconv.mono fun _ hw => ((continuous_particleCoordinatePath k).tendsto _).comp hw
  have hFn : ∀ᵐ w ∂μ, ∀ (n : ℕ) (i : Fin (n+1)) t, 0 < Xn i.val n w t := by
    apply ae_all_iff.mpr
    intro n
    apply ae_all_iff.mpr
    intro i
    apply ae_of_ae_map (p := fun p : Path OmegaPlus => ∀ t, 0 < particleCoordinatePath i.val p t)
      (hwm n).aemeasurable
    rw [hνm n]
    exact ae_scaledPathLaw_coordinate_positive F n _ (approximateScaled_strict a ha n) i
  have hGconv (k : ℕ) (hPos : ∀ᵐ w ∂μ, ∀ t, 0 < X k w t) :
      ∀ᵐ w ∂μ, Tendsto (fun n => Gn (k+1) n w) atTop (𝓝 (G (k+1) w)) := by
    filter_upwards [hXconv k, hXconv (k+1), hPos, hFn] with w hp hq hPos hN
    have hE : ∀ᶠ n in atTop, ∀ t, 0 < Xn k n w t :=
      (eventually_ge_atTop k).mono fun n hn => hN n ⟨k, Nat.lt_succ_of_le hn⟩
    simpa only [Gn, G, previousRelativeGapPath_succ] using tendsto_relativeGapPath hp hq hPos hE
  have hPosFromGap (k : ℕ) (hGC : ∀ᵐ w ∂μ, Tendsto (fun n => Gn k n w) atTop (𝓝 (G k w)))
      (hGP : ∀ᵐ w ∂μ, ∀ t, 0 < G k w t) : ∀ᵐ w ∂μ, ∀ t, 0 < X k w t := by
    let x₀ := (particles a).val k
    let C (u δ : ℝ) (T : Time) := Real.log u - Real.log (x₀/2) +
      (|(1+η)/2| + (k:ℝ)/δ)*(T:ℝ)
    apply ae_positive_of_lowerBeforeUpperAndGap_bounds μ (Xn k) (Gn k) (X k) (G k)
        (hXm k) (hGm k) (hXmeas k) (hGmeas k) (hXconv k) hGC hGP
        (ha.2 k) (initialRelativeGap_pos a ha k) C
    intro l u δ hl hlx hxu hδ hδgap T
    filter_upwards [eventually_scaled_initial_bounds a ha k hlx hxu hδgap,
      eventually_ge_atTop k] with n hn hk
    let i : Fin (n+1) := ⟨k, Nat.lt_succ_of_le hk⟩
    let z := approximateScaled a n
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hn i.isLt
    let A := lowerParticleExitEvent k l u δ T
    have hprob : μ.real {w | lowerBeforeUpperAndGap l u δ T (Xn k n w) (Gn k n w)} = (ν n).toMeasure.real A := by
      change μ.real ((fun w : W => w.1 n) ⁻¹' A) = _
      rw [measureReal_def, measureReal_def, ← hνm n,
        Measure.map_apply (hwm n) (measurableSet_lowerParticleExitEvent _ _ _ _ _)]
    rw [hprob]
    have hd : 0 < Real.log u - Real.log l := sub_pos.mpr (Real.log_lt_log hl (hlx.trans hxu))
    have hB := lowerParticleExitEvent_probability_le η F z (approximateScaled_strict a ha n)
      i hl h₁ h₃ hδ h₄ T
    have hlog : Real.log (x₀/2) ≤ Real.log (z.val i) :=
      Real.log_le_log (half_pos (ha.2 k)) h₂
    apply (le_div_iff₀ hd).2
    change (ν n).toMeasure.real A * (Real.log u - Real.log l) ≤ C u δ T
    rw [mul_comm]
    exact hB.trans (by dsimp [C]; linarith only [hlog])
  have hPositiveNextGap (k : ℕ) (hPos : ∀ᵐ w ∂μ, ∀ t, 0 < X k w t) :
      ∀ᵐ w ∂μ, ∀ t, 0 < G (k+1) w t := by
    obtain ⟨C,hC,hInit⟩ := eventually_scaled_initial_crossGapBound a ha k
    let g₀ := Real.exp (-C)
    let B (ε : ℝ) (T : Time) := C + ((k+1 : ℕ):ℝ) / (2*ε) * (T:ℝ)
    apply ae_positive_of_gapLowerBeforeParticleLower_bounds μ
      (Xn k) (Gn (k+1)) (X k) (G (k+1)) (hXm k) (hGm (k+1)) (hXmeas k) (hGmeas (k+1))
      (hXconv k) (hGconv k hPos) hPos (ha.2 k) (Real.exp_pos (-C)) B
    intro δ ε hδ hδ₁ hδsmall hε hεx T
    have hCδ : C ≤ Real.log δ⁻¹ := by
      rw [Real.log_inv]
      have h := Real.log_le_log hδ (show δ ≤ Real.exp (-C) from hδsmall.le)
      rw [Real.log_exp] at h
      linarith
    have hlog : Real.log δ⁻¹ = |Real.log δ| := by
      rw [Real.log_inv, abs_of_neg (Real.log_neg hδ hδ₁)]
    have hlogpos : 0 < Real.log δ⁻¹ := by
      rw [hlog]
      exact abs_pos.mpr (Real.log_neg hδ hδ₁).ne
    have hStart := eventually_scaled_initial_bounds a ha k hεx
      (lt_add_one ((particles a).val k))
      (half_lt_self (initialRelativeGap_pos a ha k))
    filter_upwards [hInit,hStart,eventually_ge_atTop (k+1)] with n hI hS hn
    have hk : k+1 < n+1 := Nat.lt_succ_of_le hn
    let z := approximateScaled a n
    let A := relativeGapExitEvent k δ ε T
    have hprob : μ.real {w | gapLowerBeforeParticleLower δ ε T (Gn (k+1) n w) (Xn k n w)} =
        (ν n).toMeasure.real A := by
      change μ.real ((fun w : W => w.1 n) ⁻¹' A) = _
      rw [measureReal_def, measureReal_def, ← hνm n,
        Measure.map_apply (hwm n) (measurableSet_relativeGapExitEvent _ _ _ _)]
    rw [hprob, ← hlog]
    apply (relativeGapExitEvent_probability_le F z (approximateScaled_strict a ha n)
      k hk hδ hδ₁ hε (hS _).1 ((hI hk).trans hCδ) T).trans
    exact div_le_div_of_nonneg_right (add_le_add_left (hI hk) _) hlogpos.le
  have hInd (k : ℕ) : (∀ᵐ w ∂μ, ∀ t, 0 < X k w t) ∧
      (∀ᵐ w ∂μ, ∀ t, 0 < G (k+1) w t) := by
    induction k with
    | zero =>
      have hGC : ∀ᵐ w ∂μ, Tendsto (fun n => Gn 0 n w) atTop (𝓝 (G 0 w)) :=
        Eventually.of_forall fun w => by simp only [Gn, G, previousRelativeGapPath_zero]; exact tendsto_const_nhds
      have hGP : ∀ᵐ w ∂μ, ∀ t, 0 < G 0 w t :=
        Eventually.of_forall fun _ _ => by simp [G]
      exact ⟨hPosFromGap 0 hGC hGP, hPositiveNextGap 0 (hPosFromGap 0 hGC hGP)⟩
    | succ k ih =>
      have hp := hPosFromGap (k+1) (hGconv k ih.1) ih.2
      exact ⟨hp, hPositiveNextGap (k+1) hp⟩
  have hp (k : ℕ) : ∀ᵐ p ∂(pointLaw Q a).toMeasure, ∀ t, 0 < particleCoordinatePath k p t := by
    rw [← hcm]
    exact (ae_map_iff measurable_snd.aemeasurable
      ((continuous_particleCoordinatePath k).measurable measurableSet_path_positive)).2 (hInd k).1
  have hg (k : ℕ) : ∀ᵐ p ∂(pointLaw Q a).toMeasure, ∀ t, 0 < previousRelativeGapPath (k+1) p t := by
    rw [← hcm]
    exact (ae_map_iff measurable_snd.aemeasurable
      (measurable_previousRelativeGapPath (k+1) measurableSet_path_positive)).2 (hInd k).2
  filter_upwards [ae_all_iff.mpr hp, ae_all_iff.mpr hg] with p hp hg t
  refine ⟨strictAnti_nat_of_succ_lt (fun k => ?_), fun k => hp k t⟩
  have he := hg k t
  rwa [previousRelativeGapPath_succ, relativeGapPath_apply_of_pos (hp k),
    sub_pos, div_lt_one (hp k t)] at he

private theorem sInf_image_Icc_pos (f : Time → ℝ) (hf : Continuous f) (T : Time)
    (hp : ∀ t, 0 < f t) : 0 < sInf (f '' Icc 0 T) := by
  have hK : IsCompact (f '' Icc 0 T) := isCompact_Icc.image hf
  have hne : (f '' Icc 0 T).Nonempty := ⟨f 0, mem_image_of_mem _ ⟨le_rfl, bot_le⟩⟩
  obtain ⟨t, _, ht⟩ := hK.isClosed.csInf_mem hne hK.bddBelow
  rw [← ht]
  exact hp t

/-- Theorem 4.3, in its compact-horizon form with a positive lower
particle bound and a positive lower adjacent-gap bound. -/
theorem theorem4_3 {η : ℝ} (F : FiniteSystem η) {P : MarkovSemigroup OmegaPlus}
    (Q : PathFamily P) (hScale : IsScalingLimit F Q)
    (a : OmegaPlus) (ha : IsStrict (particles a)) :
    ∀ᵐ p ∂(pointLaw Q a).toMeasure, ∀ (T : Time) (i : ℕ),
      0 < sInf ((fun t => (particles (p t)).val i) '' Icc 0 T) ∧
      0 < sInf ((fun t => |(particles (p t)).val i - (particles (p t)).val (i+1)|) '' Icc 0 T) := by
  filter_upwards [ae_strict_pointLaw_of_isScalingLimit F Q hScale a ha] with p hp T i
  have hc (j : ℕ) : Continuous (fun t => (particles (p t)).val j) := (particleCoordinatePath j p).continuous
  refine ⟨sInf_image_Icc_pos _ (hc i) T (fun t => (hp t).2 i), ?_⟩
  apply sInf_image_Icc_pos _ ((hc i).sub (hc (i+1))).abs T
  intro t
  exact abs_pos.mpr (sub_pos.mpr ((hp t).1 (Nat.lt_succ_self i))).ne'

end ISDE
