import ISDE.Characteristic.ParticleLogExit
import ISDE.Characteristic.RelativeGapPaths
import ISDE.Theorem1_3Reduction

/-! Transfer the finite log estimate to the embedded laws and the three
capped hitting clocks of §4.1. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace ISDE

open ISDE.Finite LaguerreGeneral.Internal

/-- Label `k` reaches the lower threshold before the cap, the upper
threshold and the preceding relative-gap threshold. -/
def lowerParticleExitEvent (k : ℕ) (l u δ : ℝ) (T : Time) : Set (Path OmegaPlus) :=
  {p | cappedDownwardHitTime T l (particleCoordinatePath k p) <
    min (cappedUpwardHitTime T u (particleCoordinatePath k p))
      (cappedDownwardHitTime T δ (previousRelativeGapPath k p))}

theorem measurableSet_lowerParticleExitEvent (k : ℕ) (l u δ : ℝ) (T : Time) :
    MeasurableSet (lowerParticleExitEvent k l u δ T) :=
  measurableSet_lt ((measurable_cappedDownwardHitTime T l).comp
    (continuous_particleCoordinatePath k).measurable)
    (((measurable_cappedUpwardHitTime T u).comp
      (continuous_particleCoordinatePath k).measurable).min
      ((measurable_cappedDownwardHitTime T δ).comp (measurable_previousRelativeGapPath k)))

private def precedingIndex {N : ℕ} (i : Fin N) : Fin N :=
  ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩

/-- Relative gap below the preceding particle. Its top-label value is one. -/
noncomputable def finitePreviousRelativeGap {N : ℕ} (i : Fin N) (z : Fin N → ℝ) : ℝ :=
  if i.val = 0 then 1 else 1 - z i / z (precedingIndex i)

theorem finitePreviousRelativeGap_eq_padded {N : ℕ} (i : Fin N) (z : WFin N) :
    finitePreviousRelativeGap i z.val = if i.val = 0 then 1 else
      1 - pad z i.val / pad z (i.val - 1) := by
  have hprev : i.val - 1 < N := (precedingIndex i).isLt
  simp only [finitePreviousRelativeGap, pad, dite_eq_left i.isLt, dite_eq_left hprev,
    precedingIndex]

private theorem finitePreviousRelativeGap_le_upperGap {N : ℕ} {z : Fin N → ℝ}
    (hz : z ∈ strictPositiveFiniteChamber N) {i j : Fin N} (hj : j < i) :
    finitePreviousRelativeGap i z ≤ 1 - z i / z j := by
  have h : i.val ≠ 0 := by
    have hij : j.val < i.val := hj
    omega
  rw [finitePreviousRelativeGap, ite_eq_right h]
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_left (hz.2 i).le (hz.2 _)
  apply hz.1.antitone
  change j.val ≤ i.val - 1
  have hij : j.val < i.val := hj
  omega

private theorem finitePreviousRelativeGap_rank_mul {N : ℕ} (hN : 0 < N)
    (i : Fin N) (z : Fin N → ℝ) :
    finitePreviousRelativeGap i (fun j => (N : ℝ) * z j) = finitePreviousRelativeGap i z := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold finitePreviousRelativeGap
  split_ifs
  · rfl
  · rw [mul_div_mul_left _ _ hN']

private theorem ae_coordinate_embedUnscaledPath {N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (V : Ω → Path (WFin N))
    (X : Time → Ω → Fin N → ℝ) (hV : ∀ᵐ w ∂P, ∀ t, (V w t).val = X t w) :
    ∀ᵐ w ∂P, ∀ (i : Fin N) t,
      particleCoordinatePath i.val (embedUnscaledPath (V w)) t = X t w i / (N : ℝ) := by
  filter_upwards [hV] with w hw i t
  change pad (scaleFiniteRow (V w t)) i.val = _
  rw [pad, dite_eq_left i.isLt]
  change (V w t).val i / (N : ℝ) = _
  rw [hw]

private theorem boundedClosedExitTime_congr_sign {Ω : Type*} {f g : Time → Ω → ℝ}
    (T : Time) (w : Ω) (h : ∀ t ≤ T, f t w ≤ 0 ↔ g t w ≤ 0) :
    boundedClosedExitTime f T w = boundedClosedExitTime g T w := by
  have he : {t | t ≤ T ∧ f t w ≤ 0} = {t | t ≤ T ∧ g t w ≤ 0} := by
    ext t
    exact ⟨fun ho => ⟨ho.1, (h _ ho.1).mp ho.2⟩, fun ho => ⟨ho.1, (h _ ho.1).mpr ho.2⟩⟩
  simp only [boundedClosedExitTime, he]

/-- The probability estimate (116) and its inductive version for the exact
scaled finite law of Theorem 1.3. The threshold coordinate is within rank. -/
theorem lowerParticleExitEvent_probability_le (η : ℝ) (F : FiniteSystem η)
    {n : ℕ} (x : WFin (n + 1)) (hx : StrictAnti x.val ∧ ∀ i, 0 < x.val i)
    (i : Fin (n + 1)) {l u δ : ℝ} (hl : 0 < l) (hlx : l ≤ x.val i) (hxu : x.val i ≤ u)
    (hδ : 0 < δ) (hGap : δ ≤ finitePreviousRelativeGap i x.val) (T : Time) :
    (Real.log u - Real.log l) * (scaledPathLaw F n x).toMeasure.real
      (lowerParticleExitEvent i.val l u δ T) ≤
      Real.log u - Real.log (x.val i) + (|(1 + η) / 2| + (i.val : ℝ) / δ) * (T : ℝ) := by
  let N := n + 1
  let m : ℝ := (N : ℝ)
  have hm : 0 < m := by dsimp [m, N]; positivity
  let y := multiplyFiniteRowByRank x
  have hy : y.val ∈ strictPositiveFiniteChamber N :=
    ⟨fun j k hjk => mul_lt_mul_of_pos_left (hx.1 hjk) hm, fun j => mul_pos hm (hx.2 j)⟩
  let Q := faithfulBrownianMeasure N
  let D := faithfulFilteredBrownianBasis N
  obtain ⟨S₀, V, hV, hVX, hL⟩ := exists_closedParticleSolution_onBasis D
    (faithfulFilteredBrownianBasis_independent_paths N) η y
  have hStrict : ∀ᵐ w ∂Q, ∀ t, S₀.X t w ∈ strictPositiveFiniteChamber N := by
    filter_upwards [S₀.strict, S₀.initial] with w hs h0 t
    rcases eq_zero_or_pos t with rfl | ht
    · rw [show S₀.X 0 w = y.val from h0]
      exact hy
    · exact hs t ht
  let S : StrictParticleSolution D η ⟨y.val, hy⟩ :=
    ⟨S₀.X, S₀.adapted, S₀.continuous, hStrict, S₀.initial,
      S₀.ae_equation_from_closedStart⟩
  let G (t : Time) (w : FaithfulBrownianSpace N) := finitePreviousRelativeGap i (S.X t w) - δ
  have hGa : StronglyAdapted D.filtration G := by
    intro t
    have hZ (j : Fin N) : Measurable[D.filtration t, inferInstance] (fun w => S.X t w j) :=
      (measurable_pi_apply j).comp (S.adapted t).measurable
    have hC (r : ℝ) : Measurable[D.filtration t, inferInstance]
        (fun _ : FaithfulBrownianSpace N => r) := measurable_const
    by_cases hi : i.val = 0
    · simpa only [G, finitePreviousRelativeGap, ite_eq_left hi] using
        (hC (1 - δ)).stronglyMeasurable
    · have hh := (((hC 1).sub ((hZ i).div (hZ (precedingIndex i)))).sub (hC δ)).stronglyMeasurable
      change StronglyMeasurable[D.filtration t]
        (fun w => 1 - S.X t w i / S.X t w (precedingIndex i) - δ) at hh
      simpa only [G, finitePreviousRelativeGap, ite_eq_right hi] using hh
  have hGc : ∀ᵐ w ∂Q, Continuous (fun t => G t w) := by
    filter_upwards [S.continuous, S.strict] with w hc hs
    by_cases hi : i.val = 0
    · simpa only [G, finitePreviousRelativeGap, ite_eq_left hi] using
        (continuous_const : Continuous (fun _ : Time => 1 - δ))
    · have hfirst : Continuous (fun t => S.X t w i) := (continuous_apply i).comp hc
      have hprev : Continuous (fun t => S.X t w (precedingIndex i)) := (continuous_apply _).comp hc
      have hOne : Continuous (fun _ : Time => (1 : ℝ)) := continuous_const
      have hδc : Continuous (fun _ : Time => δ) := continuous_const
      have hh := (hOne.sub (hfirst.div hprev (fun t => ((hs t).2 _).ne'))).sub hδc
      change Continuous (fun t => 1 - S.X t w i / S.X t w (precedingIndex i) - δ) at hh
      simpa only [G, finitePreviousRelativeGap, ite_eq_right hi] using hh
  have hG0 : ∀ᵐ w ∂Q, 0 ≤ G 0 w := by
    filter_upwards [S.initial] with w hw
    change 0 ≤ finitePreviousRelativeGap i (S.X 0 w) - δ
    rw [show S.X 0 w = y.val from hw, sub_nonneg]
    change δ ≤ finitePreviousRelativeGap i (fun j => (N : ℝ) * x.val j)
    rwa [finitePreviousRelativeGap_rank_mul (Nat.succ_pos n)]
  have hG : ∀ᵐ w ∂Q, ∀ t, 0 ≤ G t w → ∀ j < i, δ ≤ 1 - S.X t w i / S.X t w j := by
    filter_upwards [S.strict] with w hw t ht j hj
    exact (sub_nonneg.mp ht).trans (finitePreviousRelativeGap_le_upperGap (hw t) hj)
  have hux : 0 < u := hl.trans_le (hlx.trans hxu)
  have hEst := S.particleLogExit_lower_bound i (mul_pos hm hl)
    (mul_le_mul_of_nonneg_left hlx hm.le) (mul_le_mul_of_nonneg_left hxu hm.le) hδ G hGa hGc hG0 hG T
  let L (w : FaithfulBrownianSpace N) := embedUnscaledPath (V w)
  have hLm : Measurable L := measurable_embedUnscaledPath.comp hV
  have hmap : Q.map L = (scaledPathLaw F n x).toMeasure := by
    rw [← scale_multiplyFiniteRowByRank (Nat.succ_pos n) x,
      scaledPathLaw_eq_finiteMatrixEmbedded_pointLaw]
    change Q.map (embedUnscaledPath ∘ V) = (finiteMatrixSpectralPathKernel η N y).map embedUnscaledPath
    rw [← Measure.map_map measurable_embedUnscaledPath hV, hL]
  have hLc : ∀ᵐ w ∂Q, ∀ (j : Fin N) t, particleCoordinatePath j.val (L w) t = S.X t w j / m :=
    ae_coordinate_embedUnscaledPath V S.X hVX
  let τ := boundedClosedExitTime (particleLogExitSensor S.X i (m*l) (m*u) G) T
  let A := lowerParticleExitEvent i.val l u δ T
  let E := {w | S.X (τ w) w i = m*l}
  have hSubset : L ⁻¹' A ≤ᵐ[Q] E := by
    filter_upwards [hLc, S.strict, S.initial] with w hw hs h0 hp
    let p := L w
    let C := particleCoordinatePath i.val p
    let R := previousRelativeGapPath i.val p
    have hR (t : Time) : G t w = R t - δ := by
      by_cases hi : i.val = 0
      · simp [G, R, previousRelativeGapPath, finitePreviousRelativeGap, hi]
      · have hPos (s : Time) : 0 < particleCoordinatePath (i.val - 1) p s := by
          change 0 < particleCoordinatePath (precedingIndex i).val p s
          rw [show particleCoordinatePath (precedingIndex i).val p s =
            S.X s w (precedingIndex i) / m from hw (precedingIndex i) s]
          exact div_pos ((hs s).2 _) hm
        change finitePreviousRelativeGap i (S.X t w) - δ = previousRelativeGapPath i.val p t - δ
        rw [previousRelativeGapPath, ite_eq_right hi, relativeGapPath_apply_of_pos hPos,
          finitePreviousRelativeGap, ite_eq_right hi]
        change 1 - S.X t w i / S.X t w (precedingIndex i) - δ =
          1 - particleCoordinatePath i.val p t / particleCoordinatePath (precedingIndex i).val p t - δ
        rw [hw i t, hw (precedingIndex i) t, div_div_div_cancel_right₀ hm.ne']
    have hLow : boundedClosedExitTime (fun t w => S.X t w i - m*l) T w =
        cappedDownwardHitTime T l C := by
      rw [← boundedClosedExitTime_eq_cappedDownwardHitTime (fun _ : FaithfulBrownianSpace N => C) T l w]
      apply boundedClosedExitTime_congr_sign
      intro t _
      change S.X t w i - m*l ≤ 0 ↔ C t - l ≤ 0
      rw [show C t = S.X t w i / m from hw i t, sub_nonpos, sub_nonpos,
        div_le_iff₀ hm, mul_comm m l]
    have hUp : boundedClosedExitTime (fun t w => m*u - S.X t w i) T w =
        cappedUpwardHitTime T u C := by
      rw [← boundedClosedExitTime_eq_cappedUpwardHitTime (fun _ : FaithfulBrownianSpace N => C) T u w]
      apply boundedClosedExitTime_congr_sign
      intro t _
      change m*u - S.X t w i ≤ 0 ↔ u - C t ≤ 0
      rw [show C t = S.X t w i / m from hw i t, sub_nonpos, sub_nonpos,
        le_div_iff₀ hm, mul_comm m u]
    have hGapClock : boundedClosedExitTime G T w = cappedDownwardHitTime T δ R := by
      rw [← boundedClosedExitTime_eq_cappedDownwardHitTime (fun _ : FaithfulBrownianSpace N => R) T δ w]
      apply boundedClosedExitTime_congr_sign
      intro t _
      exact Iff.of_eq (congrArg (fun z : ℝ => z ≤ 0) (hR t))
    have hτ : τ w = min (cappedDownwardHitTime T l C)
        (min (cappedUpwardHitTime T u C) (cappedDownwardHitTime T δ R)) := by
      change boundedClosedExitTime (fun t w => min (S.X t w i - m*l)
        (min (m*u - S.X t w i) (G t w))) T w = _
      rw [boundedClosedExitTime_minSensor, boundedClosedExitTime_minSensor, hLow, hUp, hGapClock]
    change cappedDownwardHitTime T l C <
      min (cappedUpwardHitTime T u C) (cappedDownwardHitTime T δ R) at hp
    rw [min_eq_left hp.le] at hτ
    have ht := hp.trans_le ((min_le_left _ _).trans (cappedUpwardHitTime_le_cap T u C))
    have hl₀ : l ≤ C 0 := by
      rw [show C 0 = S.X 0 w i / m from hw i 0, show S.X 0 w = y.val from h0]
      change l ≤ (m * x.val i) / m
      rwa [mul_div_cancel_left₀ _ hm.ne']
    have he := eq_level_at_cappedDownwardHitTime T l C hl₀ ht
    rw [← hτ, show C (τ w) = S.X (τ w) w i / m from hw i (τ w), div_eq_iff hm.ne',
      mul_comm] at he
    exact he
  have hPr : (scaledPathLaw F n x).toMeasure.real A ≤ Q.real E := by
    unfold Measure.real
    rw [← hmap, Measure.map_apply hLm (measurableSet_lowerParticleExitEvent _ _ _ _ _)]
    exact ENNReal.toReal_mono (measure_ne_top Q E) hSubset.measure_le
  have hCoeff : 0 ≤ Real.log u - Real.log l :=
    sub_nonneg.mpr (Real.log_le_log hl (hlx.trans hxu))
  change (Real.log u - Real.log l) * (scaledPathLaw F n x).toMeasure.real A ≤ _
  refine (mul_le_mul_of_nonneg_left hPr hCoeff).trans ?_
  change (Real.log (m*u) - Real.log (m*l)) * Q.real E ≤
    Real.log (m*u) - Real.log (m*x.val i) + (|(1+η)/2| + (i.val:ℝ)/δ)*(T:ℝ) at hEst
  rw [Real.log_mul hm.ne' hux.ne', Real.log_mul hm.ne' hl.ne',
    Real.log_mul hm.ne' (hx.2 i).ne'] at hEst
  simpa only [add_sub_add_left_eq_sub] using hEst

end ISDE
