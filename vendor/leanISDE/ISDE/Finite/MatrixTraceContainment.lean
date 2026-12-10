import ISDE.Finite.MatrixFinitePaths
import ISDE.Finite.MatrixScaledTrace
import LaguerreEvolution.Internal.IntegralGronwallBound
import LaguerreEvolution.Internal.LaguerreTraceExit

/-! Rank-uniform compact containment of the actual enhanced spectral paths
in the topology of (41) of arXiv:2408.00717v2. -/

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder ContDiff NNReal Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal

private theorem stopped_trace_drift_le (η : ℝ) (g : ℝ≥0 → ℝ) (hgc : Continuous g)
    (hgn : ∀ t, 0 ≤ g t) (ρ t : ℝ≥0) :
    (∫ r in Ioc (0 : ℝ) ((min t ρ : ℝ≥0) : ℝ), 1 / 2 - η * g r.toNNReal / 2) ≤
      (t : ℝ) / 2 + max 0 (-η / 2) * ∫ r in Ioc (0 : ℝ) (t : ℝ), g (min r.toNNReal ρ) := by
  let s := min t ρ
  let c := max 0 (-η / 2)
  let b (r : ℝ) := 1 / 2 - η * g r.toNNReal / 2
  let v (r : ℝ) := g (min r.toNNReal ρ)
  let B (r : ℝ) := 1 / 2 + c * v r
  have hvc : Continuous v := hgc.comp (continuous_real_toNNReal.min continuous_const)
  have hbc : Continuous b := continuous_const.sub (((hgc.comp continuous_real_toNNReal).const_mul _).div_const _)
  have hBc : Continuous B := continuous_const.add (hvc.const_mul _)
  have hB (r : ℝ) : 0 ≤ B r := add_nonneg (by norm_num) (mul_nonneg (le_max_left _ _) (hgn _))
  have htm : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr (min_le_left _ _)
  calc
    (∫ r in Ioc (0 : ℝ) (s : ℝ), b r) ≤ ∫ r in Ioc (0 : ℝ) (s : ℝ), B r := by
      apply setIntegral_mono_on (hbc.intervalIntegrable 0 (s : ℝ)).1
        (hBc.intervalIntegrable 0 (s : ℝ)).1 measurableSet_Ioc
      intro r hr
      have hrρ : r.toNNReal ≤ ρ := (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans (min_le_right _ _)
      have hmul := mul_le_mul_of_nonneg_right (le_max_right 0 (-η / 2)) (hgn r.toNNReal)
      dsimp only [b, B, v, c]
      rw [min_eq_left hrρ]
      linarith only [hmul]
    _ ≤ ∫ r in Ioc (0 : ℝ) (t : ℝ), B r :=
      setIntegral_mono_set (hBc.intervalIntegrable 0 (t : ℝ)).1
        (Eventually.of_forall hB) (Eventually.of_forall (Ioc_subset_Ioc_right htm))
    _ = _ := by
      change (∫ r in Ioc (0 : ℝ) (t : ℝ), (fun _ => (1 / 2 : ℝ)) r + (fun u => c * v u) r) = _
      rw [integral_add ((continuous_const : Continuous (fun _ : ℝ => (1 / 2 : ℝ))).intervalIntegrable 0 (t : ℝ)).1
        ((hvc.const_mul c).intervalIntegrable 0 (t : ℝ)).1, setIntegral_const, integral_const_mul,
        Real.volume_real_Ioc_of_le t.coe_nonneg, sub_zero, smul_eq_mul]
      change (t : ℝ) * (1 / 2 : ℝ) + _ = _
      ring

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P} {η : ℝ} {H₀ : Hermitian N}

set_option maxHeartbeats 1000000 in
/-- The measurable closed-prefix detector has a rank-uniform first-moment
bound. The proof stops the actual normalized trace equation at the closed exit. -/
theorem MatrixSDESolution.scaledTrace_closedPrefix_probability_le
    (X : MatrixSDESolution D η H₀) (hN : 0 < N) (hH : (H₀ : ComplexMatrix N).PosSemidef)
    (T : ℝ≥0) {R : ℝ} (hR : 0 < R) :
    P.real (closedPrefixEvent (fun t w => R - X.scaledTrace t w) T) ≤
      (scaledMatrixTrace H₀ + (T : ℝ) / 2) * Real.exp (max 0 (-η / 2) * (T : ℝ)) / R := by
  let g := X.scaledTrace
  let S₀ := scaledMatrixTrace H₀
  let c := max 0 (-η / 2)
  have hc : 0 ≤ c := le_max_left _ _
  have hS₀ : 0 ≤ S₀ := scaledMatrixTrace_nonneg H₀ hH
  let f (t : ℝ≥0) (w : Ω) := R - g t w
  let A := closedPrefixEvent f T
  change P.real A ≤ (S₀ + (T : ℝ) / 2) * Real.exp (c * (T : ℝ)) / R
  by_cases hStart : S₀ ≤ R
  · let ρ := boundedClosedExitTime f T
    let Z (t : ℝ≥0) (w : Ω) := g (min t (ρ w)) w
    have hfa : StronglyAdapted D.filtration f :=
      fun t => stronglyMeasurable_const.sub (X.scaledTrace_adapted t)
    have hfc : ∀ᵐ w ∂P, Continuous (fun t => f t w) :=
      X.scaledTrace_continuous.mono fun _ h => continuous_const.sub h
    have hAm : MeasurableSet A := D.filtration.le T _ (closedPrefixEvent_measurable D.filtration f hfa T)
    have hPos : ∀ᵐ w ∂P, ∀ t, 0 ≤ g t w :=
      (X.ae_posSemidef hH).mono fun w h t => scaledMatrixTrace_nonneg (X.matrix t w) (h t)
    have hCap : ∀ᵐ w ∂P, ∀ s ≤ ρ w, g s w ≤ R := by
      filter_upwards [hfc, X.scaledTrace_initial] with w hcw hinit s hs
      have h₀ : 0 ≤ f 0 w := sub_nonneg.mpr (hinit.trans_le hStart)
      exact sub_nonneg.mp (boundedClosedExitTime_nonneg_through f T w hcw h₀ s hs)
    have hZc : ∀ᵐ w ∂P, Continuous (fun t => Z t w) :=
      X.scaledTrace_continuous.mono fun _ h => h.comp (continuous_id.min continuous_const)
    have hZm (t : ℝ≥0) : AEStronglyMeasurable (Z t) P := by
      have hm := closed_exit_stopped_vector_aestronglyMeasurable D.filtration f hfa hfc
        (Module.finrank ℝ (Hermitian N)) X.X X.adapted X.continuous T t
      have h := (matrixScaledTraceTest N).continuous.comp_aestronglyMeasurable hm
      simpa only [Z, g, ρ, MatrixSDESolution.scaledTrace, MatrixSDESolution.matrix,
        Function.comp_apply, matrixScaledTraceTest_apply] using h
    have hZb : ∀ᵐ w ∂P, ∀ t, ‖Z t w‖ ≤ (R.toNNReal : ℝ) := by
      filter_upwards [hCap, hPos] with w hCapw hPw t
      rw [Real.coe_toNNReal _ hR.le, Real.norm_eq_abs, abs_of_nonneg (hPw _)]
      exact hCapw _ (min_le_right _ _)
    have hZi (t : ℝ≥0) : Integrable (Z t) P :=
      (integrable_const (R.toNNReal : ℝ)).mono' (hZm t) (hZb.mono fun _ h => h t)
    have hMean (t : ℝ≥0) (ht : t ≤ T) (u : MatrixDriverIndex N) :
        Integrable (fun w => X.scaledTraceLocalIto u (min t (ρ w)) w) P ∧
        (∫ w, X.scaledTraceLocalIto u (min t (ρ w)) w ∂P) = 0 := by
      have hBound : ∀ᵐ w ∂P, ∀ s ≤ boundedClosedExitTime f t w,
          ‖matrixCoordinateTestNoise (matrixScaledTraceTest N) (X.X s w) u‖ ≤ (⌈R⌉₊ : ℝ) := by
        filter_upwards [hCap, X.ae_posSemidef hH] with w hCapw hPSD s hs
        rw [matrixCoordinateTestNoise_scaledTrace]
        have h := matrixScaledTraceNoise_norm_le (X.matrix s w) (hPSD s) (matrixDriver N u)
        exact h.trans ((hCapw s (hs.trans (boundedClosedExitTime_mono f t T ht w))).trans (Nat.le_ceil _))
      have h := continuousLocalIto_closed_exit_mean_of_prefix_bound (D.brownian u) D.filtration
        (D.adapted u) (D.independent u)
        (fun s w => matrixCoordinateTestNoise (matrixScaledTraceTest N) (X.X s w) u)
        (fun s => (continuous_matrixCoordinateTestNoise _ (matrixScaledTraceTest N).contDiff u).comp_stronglyMeasurable
          (X.adapted s))
        (X.continuous.mono fun _ h => (continuous_matrixCoordinateTestNoise _
          (matrixScaledTraceTest N).contDiff u).comp h) f hfa hfc t ⌈R⌉₊ hBound
      simpa only [MatrixSDESolution.scaledTraceLocalIto, ρ,
        boundedClosedExitTime_prefix f t T ht] using h
    let m (t : ℝ) := ∫ w, Z t.toNNReal w ∂P
    have hmc : Continuous m :=
      (bounded_process_expectation_continuous Z hZm hZc R.toNNReal hZb).comp continuous_real_toNNReal
    have hm₀ (s : ℝ) : 0 ≤ m s := integral_nonneg_of_ae (hPos.mono fun w h => h (min s.toNNReal (ρ w)))
    have h_moment (t : ℝ≥0) (ht : t ≤ T) :
        (∫ w, Z t w ∂P) ≤ S₀ + (t : ℝ) / 2 + c * (∫ r in Ioc (0 : ℝ) (t : ℝ), m r) := by
      let L (w : Ω) := ∫ r in Ioc (0 : ℝ) (t : ℝ), Z r.toNNReal w
      let J (w : Ω) := ∑ u : MatrixDriverIndex N, X.scaledTraceLocalIto u (min t (ρ w)) w
      have hL := bounded_process_time_expectation Z hZm hZc R.toNNReal hZb t
      have hLi : Integrable L P := hL.1
      have hLe : (∫ w, L w ∂P) = ∫ r in Ioc (0 : ℝ) (t : ℝ), m r := hL.2
      have hJi : Integrable J P := integrable_finsetSum _ fun u _ => (hMean t ht u).1
      have hJ₀ : (∫ w, J w ∂P) = 0 := by
        rw [show J = (fun w => ∑ u : MatrixDriverIndex N, X.scaledTraceLocalIto u (min t (ρ w)) w) from rfl,
          integral_finsetSum _ (fun u _ => (hMean t ht u).1)]
        simp only [(hMean t ht _).2, Finset.sum_const_zero]
      have hUpper : ∀ᵐ w ∂P, Z t w ≤ (S₀ + (t : ℝ) / 2) + c * L w + J w := by
        filter_upwards [X.scaledTrace_equation hN, X.scaledTrace_continuous, hPos] with w heq hcc hp
        have h := stopped_trace_drift_le η (fun s => g s w) hcc hp (ρ w) t
        have he : Z t w = S₀ + (∫ r in Ioc (0 : ℝ) ((min t (ρ w) : ℝ≥0) : ℝ),
            (1 / 2 - η * g r.toNNReal w / 2)) + J w := heq _
        change _ ≤ (t : ℝ) / 2 + c * L w at h
        linarith only [he, h]
      have hi : Integrable (fun w => (S₀ + (t : ℝ) / 2) + c * L w + J w) P :=
        ((integrable_const _).add (hLi.const_mul _)).add hJi
      have hb := integral_mono_ae (hZi t) hi hUpper
      calc
        _ ≤ ∫ w, (S₀ + (t : ℝ) / 2) + c * L w + J w ∂P := hb
        _ = (∫ w : Ω, (S₀ + (t : ℝ) / 2) + c * L w ∂P) + ∫ w, J w ∂P :=
          integral_add ((integrable_const _).add (hLi.const_mul c)) hJi
        _ = ((∫ _w : Ω, S₀ + (t : ℝ) / 2 ∂P) + (∫ w, c * L w ∂P)) + ∫ w, J w ∂P := by
          congr 1
          exact integral_add (integrable_const _) (hLi.const_mul c)
        _ = _ := by
          rw [integral_const_mul, hJ₀, hLe]
          simp only [integral_const, probReal_univ, one_smul, add_zero]
    have hmg (r : ℝ) (hr : r ∈ Icc 0 (T : ℝ)) :
        m r ≤ S₀ + (T : ℝ) / 2 + c * (∫ v in (0 : ℝ)..r, m v) := by
      have hrt : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hr.2
      have hb := h_moment r.toNNReal hrt
      rw [Real.coe_toNNReal _ hr.1] at hb
      change m r ≤ _ at hb
      rw [intervalIntegral.integral_of_le hr.1]
      linarith only [hb, hr.2]
    have hG := continuous_volterra_le_exp m hmc (S₀ + (T : ℝ) / 2) c (T : ℝ)
      (by positivity) hc (fun r _ => hm₀ r) hmg (T : ℝ) ⟨T.coe_nonneg, le_rfl⟩
    have hT : (∫ w, Z T w ∂P) ≤ (S₀ + (T : ℝ) / 2) * Real.exp (c * (T : ℝ)) := by
      simpa only [m, Real.toNNReal_coe] using hG
    have hAi : Integrable (A.indicator (fun _ => R)) P := (integrable_const R).indicator hAm
    have hLower : ∀ᵐ w ∂P, A.indicator (fun _ => R) w ≤ Z T w := by
      filter_upwards [hfc, hPos] with w hcw hp
      by_cases hw : w ∈ A
      · rw [Set.indicator_of_mem hw]
        have h := boundedClosedExitTime_contact_of_closedPrefixEvent f T w hcw hw
        change R - g (ρ w) w ≤ 0 at h
        change R ≤ g (min T (ρ w)) w
        rw [min_eq_right (show ρ w ≤ T from boundedClosedExitTime_le f T w)]
        exact sub_nonpos.mp h
      · rw [Set.indicator_of_notMem hw]
        exact hp _
    have hL := integral_mono_ae hAi (hZi T) hLower
    rw [integral_indicator_const _ hAm, smul_eq_mul] at hL
    exact (le_div_iff₀ hR).mpr (hL.trans hT)
  · apply measureReal_le_one.trans ((le_div_iff₀ hR).mpr ?_)
    rw [one_mul]
    have he : 1 ≤ Real.exp (c * (T : ℝ)) := Real.one_le_exp (mul_nonneg hc T.coe_nonneg)
    calc
      R ≤ S₀ := le_of_not_ge hStart
      _ ≤ S₀ + (T : ℝ) / 2 := le_add_of_nonneg_right (by positivity)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) he

/-- The same bound for the actual path-semantics event of reaching level `R`
by time `T`, with no qualifier at the endpoints of the time interval. -/
theorem MatrixSDESolution.scaledTrace_crossing_probability_le
    (X : MatrixSDESolution D η H₀) (hN : 0 < N) (hH : (H₀ : ComplexMatrix N).PosSemidef)
    (T : ℝ≥0) {R : ℝ} (hR : 0 < R) :
    P.real {w | ∃ t ≤ T, R ≤ X.scaledTrace t w} ≤
      (scaledMatrixTrace H₀ + (T : ℝ) / 2) * Real.exp (max 0 (-η / 2) * (T : ℝ)) / R := by
  let f (t : ℝ≥0) (w : Ω) := R - X.scaledTrace t w
  have hAe : {w | ∃ t ≤ T, R ≤ X.scaledTrace t w} =ᵐ[P] closedPrefixEvent f T := by
    filter_upwards [X.scaledTrace_continuous] with w hc
    have h := closedPrefixEvent_iff f T w (continuous_const.sub hc)
    simpa only [Set.mem_ofPred_eq, f, sub_nonpos] using propext h.symm
  rw [Measure.real, measure_congr hAe]
  exact X.scaledTrace_closedPrefix_probability_le hN hH T hR

private theorem spectral_path_measure_compact_containment
    (X : MatrixSDESolution D η H₀) (hN : 0 < N) (hH : (H₀ : ComplexMatrix N).PosSemidef)
    (Y : Ω → Path (WFin N)) (hm : Measurable Y)
    (hY : ∀ᵐ w ∂P, ∀ t, (Y w t).val = orderedHermitianEigenvalues (X.matrix t w))
    (T R : ℝ≥0) (hR : 0 < R) :
    (P.map Y).real {p | ∃ t ≤ T, embedUnscaled (p t) ∉ {a : OmegaPlus | gamma a ≤ R}} ≤
      (scaledMatrixTrace H₀ + (T : ℝ) / 2) * Real.exp (max 0 (-η / 2) * (T : ℝ)) / (R : ℝ) := by
  let A : Set (Path (WFin N)) := {p | ∃ t ≤ T, embedUnscaled (p t) ∉ {a : OmegaPlus | gamma a ≤ R}}
  have hOpen : IsOpen A := by
    have he : A = ⋃ s : Iic T, {p : Path (WFin N) | R < gamma (embedUnscaled (p s.val))} := by
      ext p
      simp only [A, Set.mem_ofPred_eq, mem_iUnion, not_le, Subtype.exists, Set.mem_Iic, exists_prop]
    rw [he]
    exact isOpen_iUnion fun s => isOpen_lt continuous_const
      (continuous_gamma.comp (continuous_embedUnscaled.comp (continuous_eval_const s.val)))
  have hγ : ∀ᵐ w ∂P, ∀ t, (gamma (embedUnscaled (Y w t)) : ℝ) = X.scaledTrace t w := by
    filter_upwards [hY] with w hw t
    rw [gamma_embedUnscaled, hw t]
    exact (scaledMatrixTrace_eq_eigenvalueSum (X.matrix t w)).symm
  have he : Y ⁻¹' A =ᵐ[P] {w | ∃ t ≤ T, (R : ℝ) < X.scaledTrace t w} := by
    filter_upwards [hγ] with w hw
    simp only [A, Set.mem_preimage, Set.mem_ofPred_eq, not_le]
    simp only [← NNReal.coe_lt_coe, hw]
  have hInc : {w | ∃ t ≤ T, (R : ℝ) < X.scaledTrace t w} ⊆
      {w | ∃ t ≤ T, (R : ℝ) ≤ X.scaledTrace t w} := by
    rintro w ⟨t, ht, hw⟩
    exact ⟨t, ht, hw.le⟩
  change (P.map Y).real A ≤ _
  rw [Measure.real, Measure.map_apply hm hOpen.measurableSet, measure_congr he]
  exact (measureReal_mono hInc).trans (X.scaledTrace_crossing_probability_le hN hH T (NNReal.coe_pos.mpr hR))

/-- The actual continuous finite spectral path law, after (41), stays
inside the compact enhanced trace sublevel up to the given error. -/
theorem finiteMatrixSpectralPathKernel_compact_containment {N : ℕ} (hN : 0 < N)
    (η : ℝ) (x : WFin N) (T R : ℝ≥0) (hR : 0 < R) :
    (finiteMatrixSpectralPathKernel η N x).real
        {p | ∃ t ≤ T, embedUnscaled (p t) ∉ {a : OmegaPlus | gamma a ≤ R}} ≤
      ((gamma (embedUnscaled x) : ℝ) + (T : ℝ) / 2) *
        Real.exp (max 0 (-η / 2) * (T : ℝ)) / (R : ℝ) := by
  obtain ⟨X⟩ := exists_matrixSDESolution (matrixNaturalBrownianBasis N) η (positiveHermitianDiagonal x).val
  have h₀ : scaledMatrixTrace (positiveHermitianDiagonal x).val = (gamma (embedUnscaled x) : ℝ) := by
    rw [scaledMatrixTrace_eq_gamma_embedUnscaled, positiveHermitianEigenvalues_diagonal]
  rw [finiteMatrixSpectralPathKernel_apply, ← h₀]
  exact spectral_path_measure_compact_containment X hN (positiveHermitianDiagonal x).property
    (finiteMatrixSpectralPath η x) (measurable_finiteMatrixSpectralPath_apply η x)
    (ae_finiteMatrixSpectralPath_eq_solution η x X) T R hR

/-- A single compact set works simultaneously at every positive rank and
every deterministic initial row in the given enhanced trace sublevel. -/
theorem exists_compact_finiteMatrixSpectralPathKernel_containment
    (η : ℝ) (T B : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set OmegaPlus, IsCompact K ∧ ∀ (N : ℕ), 0 < N → ∀ x : WFin N,
      gamma (embedUnscaled x) ≤ B →
      (finiteMatrixSpectralPathKernel η N x).real {p | ∃ t ≤ T, embedUnscaled (p t) ∉ K} ≤ ε := by
  let E := Real.exp (max 0 (-η / 2) * (T : ℝ))
  let C := ((B : ℝ) + (T : ℝ) / 2) * E
  let R := (C / ε + 1).toNNReal
  have hC : 0 ≤ C := mul_nonneg (by positivity) (Real.exp_pos _).le
  have hRc : (R : ℝ) = C / ε + 1 := Real.coe_toNNReal _ (by positivity)
  have hR : 0 < R := NNReal.coe_pos.mp (by rw [hRc]; positivity)
  refine ⟨{a | gamma a ≤ R}, isCompact_gamma_sublevel R, fun N hN x hx => ?_⟩
  apply (finiteMatrixSpectralPathKernel_compact_containment hN η x T R hR).trans
  have hx' := NNReal.coe_le_coe.mpr hx
  have hSum : (gamma (embedUnscaled x) : ℝ) + (T : ℝ) / 2 ≤ (B : ℝ) + (T : ℝ) / 2 := by
    linarith only [hx']
  have hEnum : ((gamma (embedUnscaled x) : ℝ) + (T : ℝ) / 2) * E ≤ C :=
    mul_le_mul_of_nonneg_right hSum ((Real.exp_pos (max 0 (-η / 2) * (T : ℝ))).le)
  have hBound : C / (R : ℝ) ≤ ε := by
    apply (div_le_iff₀ (NNReal.coe_pos.mpr hR)).mpr
    rw [hRc, mul_add, mul_one, mul_div_cancel₀ _ hε.ne']
    exact le_add_of_nonneg_right hε.le
  exact (div_le_div_of_nonneg_right hEnum R.coe_nonneg).trans hBound

end ISDE.Finite
