module

public import LaguerrePolyaEvolutions.SignedSizeCharacteristicsProof
public import LaguerrePolyaEvolutions.SignedSizePowerTest
public import LaguerrePolyaEvolutions.SignedSizeStoppedItoData
public import LaguerrePolyaEvolutions.SignedStoppedEnergyOfCharacteristics
public import LaguerrePolyaEvolutions.BoundedGrowthEstimate

/-! The signed-size moment estimate in Lemma 2.4 (28), for every real exponent
at least one. The exact original-filtration size characteristics are the
stochastic input. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace LaguerrePolyaEvolutions

open GLNSpde GLNSpde.Draft

private def signedSizePowerObservation (p : ℝ) : C(E, ℝ) :=
  ⟨fun g => (1 + signedSize g) ^ p,
    (continuous_const.add continuous_signedSize).rpow_const (fun g =>
      Or.inl (show 1 + signedSize g ≠ 0 by linarith [signedSize_nonneg g]))⟩

/-- The nonnegative power of `1 + R` along an entire-function path. -/
@[no_expose] def signedSizePowerPath (p : ℝ) (x : Path E) : Path ℝ :=
  (signedSizePowerObservation p).comp x

@[simp] theorem signedSizePowerPath_apply (p : ℝ) (x : Path E) (t : Time) :
    signedSizePowerPath p x t = (1 + signedSize (x t)) ^ p := by
  simp only [signedSizePowerPath, signedSizePowerObservation, ContinuousMap.comp_apply, ContinuousMap.coe_mk]

private theorem continuous_signedSizePowerPath (p : ℝ) : Continuous (signedSizePowerPath p) :=
  ContinuousMap.continuous_postcomp _

/-- The stopped power path, with value one identically on zero-exit samples. -/
def signedStoppedSizePowerPath {Ω : Type} (p : ℝ) (X : Ω → Path E) (n : ℕ) (ω : Ω) : Path ℝ :=
  signedSizePowerPath p (signedStoppedEvaluationPath X n ω)

private theorem stoppedSize_nonneg {Ω : Type} (X : Ω → Path E) (n : ℕ) (t : Time) (ω : Ω) :
    0 ≤ signedStoppedSize X n t ω () := signedSize_nonneg _

@[simp] theorem signedStoppedSizePowerPath_apply {Ω : Type} (p : ℝ)
    (X : Ω → Path E) (n : ℕ) (t : Time) (ω : Ω) :
    signedStoppedSizePowerPath p X n ω t = signedSizePowerTest p (signedStoppedSize X n t ω) :=
  (signedSizePowerTest_eq p (stoppedSize_nonneg X n t ω)).symm

private theorem prefixNorm_nonneg (T : Time) (x : Path ℝ) : 0 ≤ prefixNorm T x := by
  unfold prefixNorm
  exact norm_nonneg _

private theorem norm_le_prefixNorm (T : Time) (x : Path ℝ) (s : Time) (hs : s ≤ T) :
    ‖x s‖ ≤ prefixNorm T x :=
  le_of_not_gt fun h => (lt_irrefl _) ((prefixNorm_lt_iff.mp h) s hs)

private theorem prefixNorm_le_of_norm_le (T : Time) (x : Path ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ s ≤ T, ‖x s‖ ≤ C) : prefixNorm T x ≤ C := by
  let : CompactSpace (Icc (0 : Time) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact (ContinuousMap.norm_le _ hC).mpr fun s => h s.1 s.2.2

/-- The compact-prefix norm of the positive size power is its actual
supremum on the interval in (28). -/
theorem signedSizePowerPath_prefixNorm_eq_iSup (m : ℝ) (x : Path E) (T : Time) :
    prefixNorm T (signedSizePowerPath m x) =
      ⨆ s : Icc (0 : Time) T, (1 + signedSize (x s.1)) ^ m := by
  let K := Icc (0 : Time) T
  let s₀ : K := ⟨0, le_rfl, bot_le⟩
  let : Nonempty K := ⟨s₀⟩
  let p := signedSizePowerPath m x
  let f (s : K) := (1 + signedSize (x s.1)) ^ m
  have hf (s : K) : p s.1 = f s := signedSizePowerPath_apply m x s.1
  have h₀ (s : K) : 0 ≤ f s := Real.rpow_nonneg (by linarith [signedSize_nonneg (x s.1)]) _
  have hfbd (s : K) : f s ≤ prefixNorm T p := by
    rw [← hf]
    exact (Real.le_norm_self _).trans (norm_le_prefixNorm T p s.1 s.2.2)
  have hB : BddAbove (range f) := ⟨prefixNorm T p, by rintro _ ⟨s, rfl⟩; exact hfbd s⟩
  change prefixNorm T p = ⨆ s : K, f s
  refine le_antisymm (prefixNorm_le_of_norm_le T p ((h₀ s₀).trans (le_ciSup hB s₀)) ?_)
    (ciSup_le hfbd)
  intro t ht
  let s : K := ⟨t, bot_le, ht⟩
  have he : p t = f s := hf s
  rw [he, Real.norm_of_nonneg (h₀ s)]
  exact le_ciSup hB s

private theorem prefixNorm_square_path (T : Time) (x : Path ℝ) :
    prefixNorm T (⟨fun t => x t ^ 2, x.continuous.pow _⟩ : Path ℝ) = prefixNorm T x ^ 2 := by
  let y : Path ℝ := ⟨fun t => x t ^ 2, x.continuous.pow _⟩
  change prefixNorm T y = prefixNorm T x ^ 2
  have hy (s : Time) : ‖y s‖ = ‖x s‖ ^ 2 := by
    change ‖x s ^ 2‖ = ‖x s‖ ^ 2
    exact norm_pow _ _
  refine le_antisymm (prefixNorm_le_of_norm_le T y (sq_nonneg _) fun s hs => ?_) ?_
  · rw [hy]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_prefixNorm T x s hs) 2
  · apply le_of_not_gt
    intro h
    have h' (s : Time) (hs : s ≤ T) : ‖x s‖ < prefixNorm T x := by
      have hh := (prefixNorm_lt_iff.mp h) s hs
      rw [hy] at hh
      exact lt_of_not_ge fun hle => (not_lt_of_ge
        (pow_le_pow_left₀ (prefixNorm_nonneg T x) hle 2)) hh
    exact (lt_irrefl _) (prefixNorm_lt_iff.mpr h')

/-- The square of the half-power prefix gives the supremum of the required
moment power. All path values are positive. -/
theorem signedSizePowerPath_prefix_half_sq (m : ℝ) (x : Path E) (T : Time) :
    prefixNorm T (signedSizePowerPath (m / 2) x) ^ 2 = prefixNorm T (signedSizePowerPath m x) := by
  rw [← prefixNorm_square_path]
  congr 1
  ext t
  simp only [ContinuousMap.coe_mk, signedSizePowerPath_apply]
  rw [← Real.rpow_two, ← Real.rpow_mul (by linarith [signedSize_nonneg (x t)]),
    show m / 2 * 2 = m by ring]

/-- The canonical exits eventually leave the entire power prefix unchanged,
including a horizon of zero. -/
theorem signedStoppedSizePowerPath_prefix_eventually_eq {Ω : Type} (p : ℝ)
    (X : Ω → Path E) (ω : Ω) (T : Time) :
    ∀ᶠ n in atTop, prefixNorm T (signedStoppedSizePowerPath p X n ω) =
      prefixNorm T (signedSizePowerPath p (X ω)) := by
  filter_upwards [amplitudeExit_eventually_ge (signedSizePath (X ω)) (max T 1)] with n hn
  have ht : T ≤ signedEvaluationExit X n ω := (le_max_left _ _).trans hn
  have hp : 0 < signedEvaluationExit X n ω := zero_lt_one.trans_le ((le_max_right _ _).trans hn)
  let K := Icc (0 : Time) T
  let : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let W : C(K, Time) := ⟨Subtype.val, continuous_subtype_val⟩
  change ‖(signedStoppedSizePowerPath p X n ω).comp W‖ = ‖(signedSizePowerPath p (X ω)).comp W‖
  apply congrArg norm
  apply ContinuousMap.ext
  intro s
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, W, signedStoppedSizePowerPath,
    signedSizePowerPath_apply, signedStoppedEvaluationPath_apply_of_pos X n ω _ hp,
    min_eq_left (s.2.2.trans ht)]

private theorem signedStoppedSizePowerPath_initial_sq_le {Ω : Type} (m : ℝ) (hm : 0 ≤ m)
    (X : Ω → Path E) (n : ℕ) (ω : Ω) :
    signedStoppedSizePowerPath (m / 2) X n ω 0 ^ 2 ≤ (1 + signedSize (X ω 0)) ^ m := by
  have hs : signedStoppedSize X n 0 ω () ≤ signedSize (X ω 0) := by
    rw [signedStoppedSize_apply]
    split_ifs
    · simp
    · exact signedSize_nonneg _
  rw [signedStoppedSizePowerPath_apply, signedSizePowerTest_sq_eq (m / 2) (stoppedSize_nonneg X n 0 ω),
    show 2 * (m / 2) = m by ring]
  exact Real.rpow_le_rpow (by linarith [stoppedSize_nonneg X n 0 ω]) (add_le_add (le_refl (1 : ℝ)) hs) hm

/-- The linear drift coefficient for the half-power test of moment order `m`. -/
def signedHigherMomentDriftConstant (a b m : ℝ) : ℝ :=
  (m / 2) * signedSizeGrowthConstant a b + 8 * |(m / 2) * (m / 2 - 1)|

/-- An explicit constant in (28), independent of the initial event and solution. -/
def signedHigherMomentConstant (a b m : ℝ) (T : Time) : ℝ :=
  3 * Real.exp ((12 * (16 * (m / 2) ^ 2) + 3 * (T : ℝ) *
    (signedHigherMomentDriftConstant a b m) ^ 2) * (T : ℝ))

private theorem signedHigherMomentDriftConstant_nonneg (a b : ℝ) {m : ℝ} (hm : 0 ≤ m) :
    0 ≤ signedHigherMomentDriftConstant a b m := by
  unfold signedHigherMomentDriftConstant signedSizeGrowthConstant
  positivity

private theorem signedSizePower_itoDensity_growth {Ω : Type} (a b m : ℝ) (hm : 1 ≤ m)
    (X : Ω → Path E) (n : ℕ) (t : Time) (ω : Ω) :
    ‖itoDensity (signedSizePowerTest (m / 2)) (signedStoppedSize X n) (signedStoppedSizeDrift a b X n)
        (signedStoppedSizeCovariance X n) t ω‖ ≤
      signedHigherMomentDriftConstant a b m * ‖signedStoppedSizePowerPath (m / 2) X n ω t‖ := by
  let p := m / 2
  have hp : (1 / 2 : ℝ) ≤ p := by dsimp [p]; linarith
  rw [itoDensity, signedStoppedSize_generator]
  split_ifs with h
  · have hY : signedStoppedSizePowerPath p X n ω t = (1 + signedSize (X ω t)) ^ p := by
      rw [signedStoppedSizePowerPath, signedSizePowerPath_apply,
        signedStoppedEvaluationPath_apply_of_pos X n ω t h.1,
        signedEvaluationExit_eq_signedSizeExit, min_eq_left h.2]
    rw [itoGenerator_signedSizePowerTest p (signedSize_nonneg (X ω t)), hY,
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [signedSize_nonneg (X ω t)]) p), Real.norm_eq_abs]
    exact abs_signedSizePowerDrift_le (signedSize_nonneg _) hp
      (signedSizeCharacteristics_drift_bound a b _) (signedSizeCovariance_re_nonneg _)
      (signedSizeCharacteristics_bracket_bound _)
  · rw [norm_zero]
    exact mul_nonneg (signedHigherMomentDriftConstant_nonneg a b (by linarith)) (norm_nonneg _)

private theorem signedSizePower_itoSquareDensity_bounds {Ω : Type} (p : ℝ)
    (X : Ω → Path E) (n : ℕ) (t : Time) (ω : Ω) :
    0 ≤ itoSquareDensity (signedSizePowerTest p) (signedStoppedSize X n) (signedStoppedSizeCovariance X n) t ω ∧
    itoSquareDensity (signedSizePowerTest p) (signedStoppedSize X n) (signedStoppedSizeCovariance X n) t ω ≤
      16 * p ^ 2 * (signedStoppedSizePowerPath p X n ω t) ^ 2 := by
  rw [signedStoppedSize_itoSquareDensity, signedStoppedDensity_apply]
  split_ifs with h
  · have hY : signedStoppedSizePowerPath p X n ω t = (1 + signedSize (X ω t)) ^ p := by
      rw [signedStoppedSizePowerPath, signedSizePowerPath_apply,
        signedStoppedEvaluationPath_apply_of_pos X n ω t h.1, min_eq_left h.2]
    rw [hY, signedSizeTestVariance, itoFirstOrder_signedSizePowerTest p (signedSize_nonneg (X ω t))]
    exact ⟨signedSizePowerVariance_nonneg p _ (signedSizeCovariance_re_nonneg _),
      signedSizePowerVariance_le (signedSize_nonneg _) (signedSizeCharacteristics_bracket_bound _)⟩
  · exact ⟨le_rfl, by positivity⟩

private theorem stopped_signed_higher_moment_bound {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time mΩ} {a b : ℝ} {X : Ω → Path E}
    (hChar : SignedSizeCharacteristics P F a b X) {A : Set Ω} (hA : MeasurableSet[F 0] A)
    (m : ℝ) (hm : 1 ≤ m) (T : Time) (n : ℕ)
    (hI : IntegrableOn (fun ω => (1 + signedSize (X ω 0)) ^ m) A (P : Measure Ω)) :
    IntegrableOn (fun ω => prefixNorm T (signedStoppedSizePowerPath (m / 2) X n ω) ^ 2) A (P : Measure Ω) ∧
    (∫ ω in A, prefixNorm T (signedStoppedSizePowerPath (m / 2) X n ω) ^ 2 ∂(P : Measure Ω)) ≤
      signedHigherMomentConstant a b m T * ∫ ω in A, (1 + signedSize (X ω 0)) ^ m ∂(P : Measure Ω) := by
  let p := m / 2
  let f := signedSizePowerTest p
  have hf : ContDiff ℝ 2 f := contDiff_signedSizePowerTest p
  let S := signedStoppedSize X n
  let Y := signedStoppedSizePowerPath p X n
  let bY := itoDensity f S (signedStoppedSizeDrift a b X n) (signedStoppedSizeCovariance X n)
  let qY := itoSquareDensity f S (signedStoppedSizeCovariance X n)
  let M := itoResidual f S (signedStoppedSizeDrift a b X n) (signedStoppedSizeCovariance X n)
  let C := signedHigherMomentDriftConstant a b m
  let D := 16 * p ^ 2
  have hC : 0 ≤ C := signedHigherMomentDriftConstant_nonneg a b (by linarith)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hdata := hChar.stoppedSize_boundedItoData n
  have hK := (signedStoppedSize_carrier_compact_convex n).1
  have hYe (t : Time) (ω : Ω) : Y ω t = f (S t ω) :=
    signedStoppedSizePowerPath_apply p X n t ω
  have hYa : StronglyAdapted F (fun t ω => Y ω t) := by
    intro t
    simp only [hYe]
    exact hf.continuous.comp_stronglyMeasurable (hdata.state_adapted t)
  have hYm : Measurable Y := ContinuousMap.measurable_iff_eval.mpr fun t =>
    ((hYa t).mono (F.le t)).measurable
  obtain ⟨U, hUbound⟩ := hK.exists_bound_of_continuousOn hf.continuous.continuousOn
  have hYU (ω : Ω) (t : Time) : ‖Y ω t‖ ≤ max U 0 := by
    rw [hYe]
    exact (hUbound _ (hdata.state_mem t ω)).trans (le_max_left _ _)
  obtain ⟨hb, B, hB⟩ := hdata.density_progressive_bounded hK hf
  have hbY : IsStronglyProgressive F bY := hb
  have hB' : ∀ t ω, ‖bY t ω‖ ≤ B := hB
  have hL : IsStronglyProgressive F (fun t ω => itoFirstOrder f (S t ω) ()) :=
    (show StronglyAdapted F (fun t ω => itoFirstOrder f (S t ω) ()) from
      fun t => (continuous_itoFirstOrder hf ()).comp_stronglyMeasurable (hdata.state_adapted t))
      |>.isStronglyProgressive_of_continuous
        (fun ω => (continuous_itoFirstOrder hf ()).comp (hdata.state_continuous ω))
  have hqY : IsStronglyProgressive F qY := by
    have he : qY = fun t ω => itoFirstOrder f (S t ω) () * itoFirstOrder f (S t ω) () *
        signedStoppedSizeCovariance X n () () t ω := by
      funext t ω
      simp only [qY, itoSquareDensity, Fintype.sum_unique, PUnit.default_eq_unit]
    rw [he]
    exact (hL.mul hL).mul (hdata.covariance_progressive () ())
  have hqD (t : Time) (ω : Ω) : qY t ω ≤ D * (Y ω t) ^ 2 :=
    (signedSizePower_itoSquareDensity_bounds p X n t ω).2
  have hqQ (t : Time) (ω : Ω) : ‖qY t ω‖ ≤ D * (max U 0) ^ 2 := by
    rw [Real.norm_of_nonneg (signedSizePower_itoSquareDensity_bounds p X n t ω).1]
    apply (hqD t ω).trans
    apply mul_le_mul_of_nonneg_left _ hD
    rw [← sq_abs (Y ω t)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hYU ω t) 2
  have hbC (t : Time) (ω : Ω) : ‖bY t ω‖ ≤ C * ‖Y ω t‖ :=
    signedSizePower_itoDensity_growth a b m hm X n t ω
  have hMc (ω : Ω) : Continuous (fun t => M t ω) := by
    have hprim := (growthPrimitivePath hbY hB' ω).continuous
    exact ((hf.continuous.comp (hdata.state_continuous ω)).sub continuous_const).sub hprim
  let N (ω : Ω) : Path ℝ := ⟨fun t => M t ω, hMc ω⟩
  have hN : Martingale (fun t ω => N ω t) F (P : Measure Ω) :=
    hChar.stoppedSize_itoResidual_martingale n hf
  have hN0 (ω : Ω) : N ω 0 = 0 := by simp [N, M, itoResidual, primitive, timeIntegral]
  have hSq : Martingale (fun t ω => (N ω t) ^ 2 - primitive qY t ω) F (P : Measure Ω) :=
    hChar.stoppedSize_itoSquareResidual_martingale n hf
  obtain ⟨V, hVN⟩ := hChar.stoppedSize_itoResidual_bound n hf
  have hNV (ω : Ω) (t : Time) : ‖N ω t‖ ≤ max V 0 := (hVN t ω).trans (le_max_left _ _)
  have hsplit (t : Time) (ω : Ω) : Y ω t = Y ω 0 + N ω t + primitive bY t ω := by
    change Y ω t = Y ω 0 + M t ω + primitive bY t ω
    rw [hYe, hYe]
    change f (S t ω) = f (S 0 ω) + (f (S t ω) - f (S 0 ω) - primitive bY t ω) + primitive bY t ω
    ring
  have hstopped := boundedGrowth_L2_initial_event_bound (P : Measure Ω) F Y N hYm hN hN0
    bY qY hbY hqY hSq (le_max_right U 0) (le_max_right V 0) hC hD
    hYU hNV hbC hqQ hqD hsplit hA T
  have hcur : IntegrableOn (fun ω => prefixNorm T (Y ω) ^ 2) A (P : Measure Ω) := by
    refine Integrable.of_bound (((continuous_prefixNorm T).pow 2).measurable.comp hYm).aestronglyMeasurable
      ((max U 0) ^ 2) ?_
    apply ae_of_all
    intro ω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (prefixNorm_nonneg T _) (prefixNorm_le_of_norm_le T _ (le_max_right _ _)
      (fun t _ => hYU ω t)) 2
  refine ⟨hcur, hstopped.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hinit (ω : Ω) : Y ω 0 ^ 2 ≤ (1 + signedSize (X ω 0)) ^ m :=
    signedStoppedSizePowerPath_initial_sq_le m (by linarith) X n ω
  have hy0 : IntegrableOn (fun ω => Y ω 0 ^ 2) A (P : Measure Ω) :=
    hI.mono' (((continuous_eval_const (0 : Time)).pow 2).measurable.comp hYm).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hinit ω)
  exact integral_mono hy0 hI hinit

/-- Lemma 2.4 (28) from the exact signed-size characteristics on the original
filtration. The prefix norm is the supremum of the nonnegative power path. -/
theorem SignedSizeCharacteristics.higherMoment_bound {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time mΩ} {a b : ℝ} {X : Ω → Path E}
    (hChar : SignedSizeCharacteristics P F a b X) {A : Set Ω} (hA : MeasurableSet[F 0] A)
    (m : ℝ) (hm : 1 ≤ m) (T : Time)
    (hI : IntegrableOn (fun ω => (1 + signedSize (X ω 0)) ^ m) A (P : Measure Ω)) :
    IntegrableOn (fun ω => prefixNorm T (signedSizePowerPath m (X ω))) A (P : Measure Ω) ∧
    (∫ ω in A, prefixNorm T (signedSizePowerPath m (X ω)) ∂(P : Measure Ω)) ≤
      signedHigherMomentConstant a b m T * ∫ ω in A, (1 + signedSize (X ω 0)) ^ m ∂(P : Measure Ω) := by
  let μ := (P : Measure Ω).restrict A
  let S (ω : Ω) := prefixNorm T (signedSizePowerPath m (X ω))
  let Z (n : ℕ) (ω : Ω) := prefixNorm T (signedStoppedSizePowerPath (m / 2) X n ω) ^ 2
  let R := signedHigherMomentConstant a b m T * ∫ ω in A, (1 + signedSize (X ω 0)) ^ m ∂(P : Measure Ω)
  have hZ (n : ℕ) : Integrable (Z n) μ ∧ (∫ ω, Z n ω ∂μ) ≤ R :=
    stopped_signed_higher_moment_bound hChar hA m hm T n hI
  have hNN (n : ℕ) : 0 ≤ᵐ[μ] Z n := ae_of_all _ fun ω => sq_nonneg _
  have hfM (n : ℕ) : AEMeasurable (fun ω => ENNReal.ofReal (Z n ω)) μ :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable (hZ n).1.aestronglyMeasurable.aemeasurable
  have hb (n : ℕ) : (∫⁻ ω, ENNReal.ofReal (Z n ω) ∂μ) ≤ ENNReal.ofReal R := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hZ n).1 (hNN n)]
    exact ENNReal.ofReal_le_ofReal (hZ n).2
  have hlim (ω : Ω) : Tendsto (fun n => ENNReal.ofReal (Z n ω)) atTop (𝓝 (ENNReal.ofReal (S ω))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [signedStoppedSizePowerPath_prefix_eventually_eq (m / 2) X ω T] with n hn
    simp only [Z, S, hn, signedSizePowerPath_prefix_half_sq]
  have hlin : (∫⁻ ω, ENNReal.ofReal (S ω) ∂μ) ≤ ENNReal.ofReal R := by
    calc
      _ = ∫⁻ ω, liminf (fun n => ENNReal.ofReal (Z n ω)) atTop ∂μ :=
        lintegral_congr (fun ω => (hlim ω).liminf_eq.symm)
      _ ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal (Z n ω) ∂μ) atTop := lintegral_liminf_le' hfM
      _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall hb)
  have hsM : Measurable S := ((continuous_prefixNorm T).comp
    (continuous_signedSizePowerPath m)).measurable.comp hChar.measurable
  have hsNN : 0 ≤ᵐ[μ] S := ae_of_all _ fun ω => prefixNorm_nonneg _ _
  have hsI : Integrable S μ := ⟨hsM.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hsNN).mpr (hlin.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hsI, ?_⟩
  have hR : 0 ≤ R := by
    apply mul_nonneg
    · unfold signedHigherMomentConstant
      positivity
    · exact integral_nonneg (fun ω => Real.rpow_nonneg (by linarith [signedSize_nonneg (X ω 0)]) m)
  rw [← ofReal_integral_eq_lintegral_ofReal hsI hsNN, ENNReal.ofReal_le_ofReal_iff hR] at hlin
  exact hlin

/-- The supremum version of (28), with the same original initial event. -/
theorem SignedSizeCharacteristics.higherMoment_bound_iSup {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time mΩ} {a b : ℝ} {X : Ω → Path E}
    (hChar : SignedSizeCharacteristics P F a b X) {A : Set Ω} (hA : MeasurableSet[F 0] A)
    (m : ℝ) (hm : 1 ≤ m) (T : Time)
    (hI : IntegrableOn (fun ω => (1 + signedSize (X ω 0)) ^ m) A (P : Measure Ω)) :
    IntegrableOn (fun ω => ⨆ s : Icc (0 : Time) T, (1 + signedSize (X ω s.1)) ^ m) A (P : Measure Ω) ∧
    (∫ ω in A, (⨆ s : Icc (0 : Time) T, (1 + signedSize (X ω s.1)) ^ m) ∂(P : Measure Ω)) ≤
      signedHigherMomentConstant a b m T * ∫ ω in A, (1 + signedSize (X ω 0)) ^ m ∂(P : Measure Ω) := by
  simpa only [signedSizePowerPath_prefixNorm_eq_iSup] using hChar.higherMoment_bound hA m hm T hI

/-- Lemma 2.4 (28) for each signed weak solution and every real exponent at least one. -/
theorem signedWeakSolution_higherMoment_bound {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time mΩ} {a b : ℝ} {X : Ω → Path E}
    (hX : WeakSolution Subtype.val (signedDrift a b) QHP P F X)
    {A : Set Ω} (hA : MeasurableSet[F 0] A) (m : ℝ) (hm : 1 ≤ m) (T : Time)
    (hI : IntegrableOn (fun ω => (1 + signedSize (X ω 0)) ^ m) A (P : Measure Ω)) :
    IntegrableOn (fun ω => ⨆ s : Icc (0 : Time) T, (1 + signedSize (X ω s.1)) ^ m) A (P : Measure Ω) ∧
    (∫ ω in A, (⨆ s : Icc (0 : Time) T, (1 + signedSize (X ω s.1)) ^ m) ∂(P : Measure Ω)) ≤
      signedHigherMomentConstant a b m T * ∫ ω in A, (1 + signedSize (X ω 0)) ^ m ∂(P : Measure Ω) :=
  (signedSizeCharacteristics_of_weakSolution hX).higherMoment_bound_iSup hA m hm T hI

end LaguerrePolyaEvolutions
