import GLNSpde.Entire.HuaPickrellFiniteMarkedTests
import GLNSpde.Entire.HuaPickrellMarkedWeakTests
import GLNSpde.Entire.HuaPickrellMarkedBounds
import GLNSpde.Entire.HuaPickrellStoppedMarkedLimit
import GLNSpde.Entire.HuaPickrellReciprocalRawTests
import GLNSpde.Entire.HuaPickrellProposition18Contours

/-! The finite marked construction and Proposition 1.8 for the canonical
Cauchy limit. The proposition uses the direct stopped-contour proof. -/

noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology NNReal

namespace GLNSpde
open Draft

private def hpRankInverse (n : ℕ) : ℝ := ((n+1 : ℕ) : ℝ)⁻¹

private theorem tendsto_hpRankInverse : Tendsto hpRankInverse atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp
    ((tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).comp
      (tendsto_add_atTop_nat 1))

private theorem hpRankInverse_mem (n : ℕ) : hpRankInverse n ∈ Icc (0 : ℝ) 1 := by
  unfold hpRankInverse
  exact ⟨by positivity, inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n)⟩

private theorem hpMarkedResidual_zero_eq (s : ℂ) (μ : PathLaw (LP (1/2))) (hAss : assumption17 μ) :
    ∀ᵐ p ∂μ.toMeasure, ∀ i t, hpMarkedResidual s 0 i t p = huaPickrellPreExcessResidual s i t p := by
  obtain ⟨roots,hR⟩ := hAss
  filter_upwards [hR, huaPickrellPreExcessResidual_ae_spec s μ ⟨roots,hR⟩] with p hA hspec i t
  rw [(hspec i).2 t]
  change hpMarkedValue i (p t) - hpMarkedValue i (p 0) - timeIntegral (fun r => hpJetDrift s 0 i (p r)) t =
    hpMarkedValue i (p t) - hpMarkedValue i (p 0) -
      timeIntegral (fun r => hpJointPreExcessDrift s (huaPickrellReciprocalGraphPath p r) i) t
  congr 1
  apply congrArg (fun g : Time → ℝ => timeIntegral g t)
  funext r
  rw [hpJointPreExcessDrift_eq_jet_of_labels s i r (hA.1 r)]
  simp only [hpJetDrift, hpScaledDriftJet, hpReciprocalJetDrift, zero_pow (by decide : (2 : ℕ) ≠ 0),
    mul_zero, add_zero, sub_zero, zero_mul, mul_one]
  rfl

private theorem hpMarkedBracket_zero_eq (i j : ZeroIndex) (t : Time) (p : Path (LP (1/2))) :
    hpMarkedBracket 0 i j t p = huaPickrellReciprocalBracket i j t p := by
  simp [hpMarkedBracket, huaPickrellReciprocalBracket, hpMarkedValue, huaPickrellReciprocalParticlePath,
    huaPickrellReciprocalGraphPath]

private theorem exists_hpMarkedGoodLevels (s : ℂ) (f : LP (1/2))
    (hAss : assumption17 (huaPickrellISDEEntireFamily s f)) (i j : ZeroIndex) :
    ∃ d : ℕ → ℝ, (∀ n, 0 < d n ∧ d n < hpMarkedPairMargin i j f) ∧
      StrictAnti d ∧ Tendsto d atTop (𝓝 0) ∧
      ∀ᵐ p ∂(huaPickrellISDEEntireFamily s f).toMeasure, ∀ n : ℕ,
        ContinuousAt (ISDE.cappedDownwardHitTime (n : Time) (d n)) (hpMarkedPairMarginPath i j p) := by
  let μ := huaPickrellISDEEntireFamily s f
  have hPos : 0 < hpMarkedPairMargin i j f := by
    obtain ⟨roots,hR⟩ := hAss
    have hA : ∀ᵐ p ∂μ.toMeasure, 0 < hpMarkedPairMargin i j f := by
      filter_upwards [hR, huaPickrellISDEEntireFamily_startsAt s f] with p hp h0
      rw [← h0]
      exact hpMarkedPairMargin_pos_of_labels (hp.1 0) i j
    exact hA.exists.choose_spec
  obtain ⟨a,_,ha,haAnti,_,haLim,_,haGood⟩ := ISDE.exists_good_cappedHitTime_sequences μ.toMeasure
    (hpMarkedPairMarginPath i j) (continuous_hpMarkedPairMarginPath i j).measurable.aemeasurable (fun n : ℕ => (n : Time))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (haLim.eventually_lt_const hPos)
  let d (n : ℕ) := a (n+N)
  refine ⟨d, fun n => ⟨(ha (n+N)).1, hN _ (Nat.le_add_left _ _)⟩,
    haAnti.comp_strictMono (fun _ _ h => Nat.add_lt_add_right h N), ?_, ?_⟩
  · exact haLim.comp (tendsto_atTop_mono (fun n : ℕ => Nat.le_add_right n N) tendsto_id)
  · exact haGood.mono fun p hp n => (hp (n+N) n).1

set_option maxHeartbeats 1600000 in
/-- The actual canonical compact-open limit satisfies (70) on the
original joint path law, whenever Assumption 1.7 applies. -/
theorem huaPickrellCanonical_preExcessWeakEquation (s : ℂ) (f : LP (1/2))
    (hAss : assumption17 (huaPickrellISDEEntireFamily s f)) :
    huaPickrellReciprocalPreExcessWeakEquation s (huaPickrellISDEEntireFamily s f) := by
  classical
  let μ := huaPickrellISDEEntireFamily s f
  obtain ⟨a,ha,haP⟩ := exists_huaPickrellStrictPolynomialApproximation f
  let ν (n : ℕ) := finiteSignedPolynomialLaw (huaPickrellISDEFinitePointLaw s n (a n))
  have hν : Tendsto ν atTop (𝓝 μ) := tendsto_huaPickrellISDEPolynomialPaths s f a haP
  have hStart := (huaPickrell_initialPolynomial_tendsto_iff f a).mp haP
  choose d hd hAnti hLim hGood using exists_hpMarkedGoodLevels s f hAss
  have hTests (i j : ZeroIndex) (m : ℕ) :
      hpRawPastTests μ.toMeasure (hpStoppedMarkedResidual s 0 i i j (m : Time) (d i j m)) ∧
        hpRawPastTests μ.toMeasure (hpStoppedMarkedCompensated s 0 i j (m : Time) (d i j m)) := by
    let T : Time := m
    let l := d i j m
    have hInit : ∀ᶠ n in atTop, l ≤ hpMarkedPairMargin i j (finiteSignedPolynomial (n+1) (a n)) :=
      (((continuous_hpMarkedPairMargin i j).continuousAt.tendsto.comp hStart).eventually_const_lt (hd i j m).2).mono
        fun _ h => h.le
    have hRank (k : ZeroIndex) : ∀ᶠ n in atTop, k.elim id id < n+1 :=
      (eventually_ge_atTop (k.elim id id)).mono fun _ hn => Nat.lt_succ_of_le hn
    have hDistinct : ∀ᶠ n in atTop, hpFiniteMarkedRowIndex n i = hpFiniteMarkedRowIndex n j ↔ i = j := by
      by_cases he : i = j
      · subst j
        exact Eventually.of_forall fun _ => ⟨fun _ => rfl, fun _ => rfl⟩
      · exact (eventually_ne_hpFiniteMarkedRowIndex he).mono fun _ hn => ⟨fun h => (hn h).elim, fun h => (he h).elim⟩
    have hFin : ∀ᶠ n in atTop,
        hpRawPastTests (ν n).toMeasure (hpStoppedMarkedResidual s (hpRankInverse n) i i j T l) ∧
          hpRawPastTests (ν n).toMeasure (hpStoppedMarkedCompensated s (hpRankInverse n) i j T l) := by
      filter_upwards [hInit, hRank i, hRank j, hDistinct] with n hI hi hj hD
      exact finiteSignedPolynomialLaw_stoppedMarkedTests s n (a n) (ha n) i j hi hj hD T (hd i j m).1 hI
    have hInitialAE : ∀ᶠ n in atTop, ∀ᵐ q ∂(ν n).toMeasure, l ≤ hpMarkedPairMargin i j (q 0) := by
      refine hInit.mono fun n hn => ?_
      rw [show (ν n).toMeasure = (huaPickrellISDEFinitePointLaw s n (a n)).toMeasure.map
        (fun p => (finiteSignedPolynomial (n+1)).comp p) from ProbabilityMeasure.toMeasure_map _]
      have hSet : MeasurableSet {q : Path (LP (1/2)) | l ≤ hpMarkedPairMargin i j (q 0)} :=
        (isClosed_le continuous_const ((continuous_hpMarkedPairMargin i j).comp (continuous_eval_const 0))).measurableSet
      rw [ae_map_iff (finiteSignedPolynomial (n+1)).continuous_postcomp.measurable.aemeasurable hSet]
      exact ((huaPickrellISDEFinitePointLaw_solvesSDE s n (a n)).1).mono fun p hp => by
        change l ≤ hpMarkedPairMargin i j (finiteSignedPolynomial (n+1) (p 0))
        rw [hp]
        exact hn
    obtain ⟨roots,hRoots⟩ := hAss
    refine ⟨?_,?_⟩
    · apply hpRawPastTests_of_weakLim ν μ hν _ _ (measurable_hpStoppedMarkedResidual s 0 i i j T l)
        _ (hpMarkedResidualBound s T l) _ (hFin.mono fun _ h => h.1)
      · filter_upwards [hRoots,hGood i j] with q hA hG qN hq t
        exact tendsto_hpStoppedMarkedResidual s hpRankInverse tendsto_hpRankInverse qN q hq hA i j T l (hG m) t
      · refine hInitialAE.mono fun n hn => hn.mono fun q hq t => ?_
        exact norm_hpStoppedMarkedResidual_le s (hpRankInverse_mem n).1 (hpRankInverse_mem n).2
          (hd i j m).1 i i j (Or.inl rfl) T t q hq
    · apply hpRawPastTests_of_weakLim ν μ hν _ _ (measurable_hpStoppedMarkedCompensated s 0 i j T l)
        _ (hpMarkedCompensatedBound s T l) _ (hFin.mono fun _ h => h.2)
      · filter_upwards [hRoots,hGood i j] with q hA hG qN hq t
        exact tendsto_hpStoppedMarkedCompensated s hpRankInverse tendsto_hpRankInverse qN q hq hA i j T l (hG m) t
      · refine hInitialAE.mono fun n hn => hn.mono fun q hq t => ?_
        exact norm_hpStoppedMarkedCompensated_le s (hpRankInverse_mem n).1 (hpRankInverse_mem n).2
          (hd i j m).1 i j T t q hq
  let τ (i j : ZeroIndex) (m : ℕ) := hpPairExit i j (m : Time) (d i j m)
  let R (i : ZeroIndex) (m : ℕ) := hpStoppedMarkedResidual s 0 i i i (m : Time) (d i i m)
  let C (i j : ZeroIndex) (m : ℕ) := hpStoppedMarkedCompensated s 0 i j (m : Time) (d i j m)
  refine huaPickrellReciprocalPreExcessWeakEquation_of_rawStoppedPastTests s μ hAss τ R C ?_ ?_ ?_ ?_
    (fun i m => (hTests i i m).1.1) (fun i j m => (hTests i j m).2.1)
    (fun i m => (hTests i i m).1.2) (fun i j m => (hTests i j m).2.2)
  · intro i j m
    exact ISDE.isStoppingTime_cappedDownwardHitTime pathFiltration (hpMarkedPairMarginPath i j)
      (stronglyAdapted_hpMarkedPairMarginPath i j) (m : Time) (d i j m)
  · intro i j
    obtain ⟨roots,hRoots⟩ := hAss
    filter_upwards [hRoots] with q hA
    exact ⟨monotone_cappedDownwardHitTime (fun m : ℕ => (m:Time)) (d i j)
      (fun _ _ h => Nat.cast_le.mpr h) (hAnti i j).antitone (hpMarkedPairMarginPath i j q),
      tendsto_cappedDownwardHitTime_atTop_of_pos (fun m : ℕ => (m:Time)) (d i j)
        tendsto_natCast_atTop_atTop (hLim i j) (hpMarkedPairMarginPath i j q)
        (fun t => hpMarkedPairMargin_pos_of_labels (hA.1 t) i j)⟩
  · filter_upwards [hpMarkedResidual_zero_eq s μ hAss] with q hq i m t
    exact hq i (min t (τ i i m q))
  · filter_upwards [hpMarkedResidual_zero_eq s μ hAss] with q hq i j m t
    change hpMarkedResidual s 0 i (min t (τ i j m q)) q * hpMarkedResidual s 0 j (min t (τ i j m q)) q -
      hpMarkedBracket 0 i j (min t (τ i j m q)) q = _
    rw [hq, hq, hpMarkedBracket_zero_eq]

/-- The exact Proposition 1.8 of arXiv:2605.06429v1. Assumption 1.7 is
retained in the proposition's definition. -/
theorem proposition18_proved (s : ℂ) : proposition18OnCauchyLimit s :=
  proposition18OnCauchyLimit_of_ISDE s (huaPickrellReciprocalPreExcessWeakEquation_of_SPDE_contours s)

end GLNSpde
