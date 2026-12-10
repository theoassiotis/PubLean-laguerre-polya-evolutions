module

public import LaguerrePolyaEvolutions.SignedJetItoData
public import LaguerrePolyaEvolutions.SignedStoppedSizeBound
public import LaguerrePolyaEvolutions.BoundedItoSquare

/-! Bounded scalar Itô data for the signed size, conditional only on its exact
original-filtration characteristics (26)–(27). -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open GLNSpde GLNSpde.Draft
open scoped NNReal
namespace LaguerrePolyaEvolutions

@[simp] theorem signedEvaluationExit_eq_signedSizeExit {Ω : Type} (X : Ω → Path E)
    (n : ℕ) (ω : Ω) : signedEvaluationExit X n ω = signedSizeExit X n ω := rfl

/-- The size at the common canonical stop, replaced by zero on zero-exit samples. -/
def signedStoppedSize {Ω : Type} (X : Ω → Path E) (n : ℕ) : Process Ω (Unit → ℝ) :=
  fun t ω _ => signedSize (signedStoppedEvaluationPath X n ω t)

def signedStoppedSizeDrift {Ω : Type} (a b : ℝ) (X : Ω → Path E) (n : ℕ)
    (_ : Unit) : Process Ω ℝ := signedStoppedDensity X n (signedSizeDrift a b)

def signedStoppedSizeCovariance {Ω : Type} (X : Ω → Path E) (n : ℕ)
    (_ _ : Unit) : Process Ω ℝ :=
  signedStoppedDensity X n (fun g => (signedSizeCovarianceCoefficient g).re)

theorem signedStoppedSize_apply {Ω : Type} (X : Ω → Path E) (n : ℕ) (t : Time) (ω : Ω) (i : Unit) :
    signedStoppedSize X n t ω i = if 0 < signedSizeExit X n ω then
      signedSize (X ω (min t (signedSizeExit X n ω))) else 0 := by
  by_cases h : 0 < signedSizeExit X n ω
  · rw [signedStoppedSize, signedStoppedEvaluationPath_apply_of_pos X n ω t h, ite_eq_left h,
      signedEvaluationExit_eq_signedSizeExit]
  · rw [signedStoppedSize, signedStoppedEvaluationPath_apply_of_not_pos X n ω t h, ite_eq_right h,
      signedSize_signedOneState]

private theorem finite_stop_apply {Ω V : Type} (Y : Process Ω V) (ρ : Ω → Time)
    (t : Time) (ω : Ω) : stoppedProcess Y (fun p => (ρ p : WithTop Time)) t ω =
      Y (min t (ρ ω)) ω := by
  simp only [stoppedProcess, ← WithTop.coe_min, WithTop.untopA_eq_untop WithTop.coe_ne_top,
    WithTop.untop_coe]

/-- Exact stopped coordinate residual, including the zero-exit endpoint. -/
theorem signedStoppedSize_coordinateResidual {Ω : Type} (a b : ℝ) (X : Ω → Path E) (n : ℕ)
    (i : Unit) : coordinateResidual (signedStoppedSize X n) (signedStoppedSizeDrift a b X n) i =
      stoppedProcess (signedSizeResidual a b X) (fun ω => (signedSizeExit X n ω : WithTop Time)) := by
  funext t ω
  rw [coordinateResidual, signedStoppedSizeDrift, primitive_signedStoppedDensity, finite_stop_apply]
  simp only [signedStoppedSize_apply, signedEvaluationExit_eq_signedSizeExit]
  by_cases hp : 0 < signedSizeExit X n ω
  · simp only [hp, ite_true, zero_min]
    rfl
  · have hz : signedSizeExit X n ω = 0 := eq_zero_of_nonpos (le_of_not_gt hp)
    simp [hz, signedSizeResidual, timeIntegral]

/-- Exact stopped square-compensated residual. -/
theorem signedStoppedSize_compensated {Ω : Type} (a b : ℝ) (X : Ω → Path E) (n : ℕ)
    (i j : Unit) : (fun t ω =>
      coordinateResidual (signedStoppedSize X n) (signedStoppedSizeDrift a b X n) i t ω *
      coordinateResidual (signedStoppedSize X n) (signedStoppedSizeDrift a b X n) j t ω -
      primitive (signedStoppedSizeCovariance X n i j) t ω) =
      stoppedProcess (signedSizeSquareResidual a b X) (fun ω => (signedSizeExit X n ω : WithTop Time)) := by
  simp only [signedStoppedSize_coordinateResidual]
  funext t ω
  simp only [signedStoppedSizeCovariance, primitive_signedStoppedDensity, finite_stop_apply,
    signedSizeSquareResidual, pow_two]
  rfl

private theorem observation_adapted {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {X : Ω → Path E} {a b : ℝ}
    (h : SignedSizeCharacteristics P F a b X) {G : E → ℝ} (hG : Continuous G) :
    StronglyAdapted F (fun t ω => G (X ω t)) := by
  intro t
  have hx : Measurable[F t] (fun ω => X ω t) := by
    rw [BorelSpace.measurable_eq (α := E)]
    exact h.adapted t
  exact (hG.measurable.comp hx).stronglyMeasurable

private theorem exit_pos_measurable {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {X : Ω → Path E} {a b : ℝ}
    (h : SignedSizeCharacteristics P F a b X) (n : ℕ) :
    MeasurableSet[F 0] {ω | 0 < signedEvaluationExit X n ω} := by
  simpa only [WithTop.coe_lt_coe, signedEvaluationExit, signedSizeExit] using
    (isStoppingTime_signedSizeExit X h.adapted n).measurableSet_gt 0

private theorem density_progressive {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {X : Ω → Path E} {a b : ℝ}
    (h : SignedSizeCharacteristics P F a b X) (n : ℕ) {G : E → ℝ} (hG : Continuous G) :
    IsStronglyProgressive F (signedStoppedDensity X n G) := by
  have hb := (observation_adapted h hG).isStronglyProgressive_of_continuous
    (fun ω => hG.comp (X ω).continuous)
  have hc := traceCutoffDensity_progressive hb (signedEvaluationExit X n)
    (isStoppingTime_signedSizeExit X h.adapted n)
  intro T
  have hA : MeasurableSet[F T] {ω : Ω | 0 < signedEvaluationExit X n ω} :=
    F.mono bot_le _ (exit_pos_measurable h n)
  let : MeasurableSpace Ω := F T
  exact (Measurable.ite (hA.preimage (measurable_snd : Measurable (Prod.snd : Iic T × Ω → Ω)))
    (hc T).measurable measurable_const).stronglyMeasurable

private theorem density_bound {Ω : Type} (X : Ω → Path E) (n : ℕ)
    {G : E → ℝ} (hG : Continuous G) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ω, ‖signedStoppedDensity X n G t ω‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_signedSizeSublevel n).exists_bound_of_continuousOn hG.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun t ω => ?_⟩
  rw [signedStoppedDensity_apply]
  split_ifs with h
  · exact (hC _ (signedEvaluation_memSublevel X n ω h.1 h.2)).trans (le_max_left _ _)
  · simpa only [norm_zero] using le_max_right C 0

private theorem primitive_bound {Ω : Type} (X : Ω → Path E) (n : ℕ) (G : E → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hB : ∀ t ω, ‖signedStoppedDensity X n G t ω‖ ≤ C) :
    ∀ t ω, ‖primitive (signedStoppedDensity X n G) t ω‖ ≤ C * n := by
  exact fun t ω => norm_primitive_signedStoppedDensity_le X n G hC hB t ω

private theorem continuous_sizeDrift (a b : ℝ) : Continuous (signedSizeDrift a b) :=
  (continuous_const.add (continuous_signedGamma.const_mul _)).add (continuous_signedSize.const_mul _)

private theorem primitive_continuous {Ω : Type} (X : Ω → Path E)
    {G : E → ℝ} (hG : Continuous G) (ω : Ω) :
    Continuous (fun t => timeIntegral (fun r => G (X ω r)) t) := by
  let p : Path ℝ := ⟨fun t => G (X ω t), hG.comp (X ω).continuous⟩
  exact (continuous_path_timeIntegral (S := ℝ) (E := ℝ) continuous_id).comp
    ((continuous_const (y := p)).prodMk continuous_id)

/-- The size characteristics produce bounded scalar Itô data on the original
filtration, with the exact compact interval `0 ≤ R ≤ n`. -/
theorem SignedSizeCharacteristics.stoppedSize_boundedItoData
    {Ω : Type} [m : MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {F : Filtration Time m} {a b : ℝ} {X : Ω → Path E}
    (h : SignedSizeCharacteristics P F a b X) (n : ℕ) :
    BoundedItoData (P : Measure Ω) F (signedStoppedSize X n)
      (signedStoppedSizeDrift a b X n) (signedStoppedSizeCovariance X n)
      (Icc (0 : Unit → ℝ) (fun _ => (n : ℝ))) := by
  have hs (t : Time) (ω : Ω) (i : Unit) : ‖signedStoppedSize X n t ω i‖ ≤ (n : ℝ) := by
    change ‖signedSize (signedStoppedEvaluationPath X n ω t)‖ ≤ (n : ℝ)
    rw [Real.norm_of_nonneg (signedSize_nonneg _)]
    exact signedStoppedEvaluationPath_mem_sublevel X n ω t
  have hd := continuous_sizeDrift a b
  have hq := continuous_signedSizeCovarianceCoefficient_re
  obtain ⟨D, hD, hDb⟩ := density_bound X n hd
  obtain ⟨C, hC, hCb⟩ := density_bound X n hq
  let B : ℝ := n + n + D*n
  have hMbound (i : Unit) (t : Time) (ω : Ω) :
      ‖coordinateResidual (signedStoppedSize X n) (signedStoppedSizeDrift a b X n) i t ω‖ ≤ B := by
    unfold coordinateResidual
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add (hs t ω i) (hs 0 ω i)))
      (primitive_bound X n _ hD hDb t ω))
  have hMa : StronglyAdapted F (signedSizeResidual a b X) :=
    coordinateResidual_stronglyAdapted h.adapted signedSize (signedSizeDrift a b)
      continuous_signedSize hd
  have hMc (ω : Ω) : Continuous (fun t => signedSizeResidual a b X t ω) :=
    ((continuous_signedSize.comp (X ω).continuous).sub continuous_const).sub
      (primitive_continuous X hd ω)
  have hQa : StronglyAdapted F (signedSizeSquareResidual a b X) := by
    have ha := (observation_adapted h hq).isStronglyProgressive_of_continuous
      (fun ω => hq.comp (X ω).continuous)
    exact fun t => ((hMa t).pow 2).sub (stronglyAdapted_timeIntegral_of_progressive ha t)
  have hQc (ω : Ω) : Continuous (fun t => signedSizeSquareResidual a b X t ω) :=
    ((hMc ω).pow 2).sub (primitive_continuous X hq ω)
  have hQbound (t : Time) (ω : Ω) :
      ‖stoppedProcess (signedSizeSquareResidual a b X)
        (fun ω => (signedSizeExit X n ω : WithTop Time)) t ω‖ ≤ (max B 0)^2 + C*n := by
    rw [← signedStoppedSize_compensated a b X n () ()]
    apply (norm_sub_le _ _).trans
    apply add_le_add _ (primitive_bound X n _ hC hCb t ω)
    rw [← pow_two, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((hMbound () t ω).trans (le_max_left _ _)) 2
  refine ⟨?_, ?_, ?_, (fun _ => density_progressive h n hd),
    (fun _ _ => density_progressive h n hq), ⟨D, fun _ => hDb⟩, ⟨C, fun _ _ => hCb⟩,
    ⟨B, hMbound⟩, ⟨C*n, fun _ _ => primitive_bound X n _ hC hCb⟩, ?_, ?_⟩
  · have hstop := (observation_adapted h continuous_signedSize).stoppedProcess
      (fun ω => continuous_signedSize.comp (X ω).continuous)
      (isStoppingTime_signedSizeExit X h.adapted n)
    intro t
    have he : signedStoppedSize X n t = fun ω => fun _ : Unit =>
        if 0 < signedEvaluationExit X n ω then
          stoppedProcess (fun r p => signedSize (X p r))
            (fun p => (signedEvaluationExit X n p : WithTop Time)) t ω else 0 := by
      funext ω i
      rw [signedStoppedSize_apply, finite_stop_apply]
      rfl
    rw [he]
    have hAt : MeasurableSet[F t] {ω : Ω | 0 < signedEvaluationExit X n ω} :=
      F.mono bot_le _ (exit_pos_measurable h n)
    let : MeasurableSpace Ω := F t
    exact (continuous_pi (fun _ : Unit => (continuous_id : Continuous (fun x : ℝ => x)))).comp_stronglyMeasurable
      ((Measurable.ite hAt (hstop t).measurable measurable_const).stronglyMeasurable)
  · intro ω
    exact (continuous_pi (fun _ : Unit => continuous_signedSize)).comp
      (signedStoppedEvaluationPath X n ω).continuous
  · intro t ω
    exact ⟨fun i => signedSize_nonneg _, fun i => signedStoppedEvaluationPath_mem_sublevel X n ω t⟩
  · intro i
    rw [signedStoppedSize_coordinateResidual]
    apply martingale_stoppedLocal_of_uniformBound hMa hMc h.residual_local
      (isStoppingTime_signedSizeExit X h.adapted n) B
    intro ω t ht
    have he : min t (signedSizeExit X n ω) = t := min_eq_left (WithTop.coe_le_coe.mp ht)
    have hb := hMbound i t ω
    rw [signedStoppedSize_coordinateResidual, finite_stop_apply, he] at hb
    exact hb
  · intro i j
    change Martingale (fun t ω =>
      coordinateResidual (signedStoppedSize X n) (signedStoppedSizeDrift a b X n) i t ω *
      coordinateResidual (signedStoppedSize X n) (signedStoppedSizeDrift a b X n) j t ω -
      primitive (signedStoppedSizeCovariance X n i j) t ω) F (P : Measure Ω)
    rw [signedStoppedSize_compensated]
    apply martingale_stoppedLocal_of_uniformBound hQa hQc h.square_residual_local
      (isStoppingTime_signedSizeExit X h.adapted n) ((max B 0)^2 + C*n)
    intro ω t ht
    have he : min t (signedSizeExit X n ω) = t := min_eq_left (WithTop.coe_le_coe.mp ht)
    simpa only [finite_stop_apply, he] using hQbound t ω

/-- The bounded carrier used for the scalar real-power calculation is compact
and convex. -/
theorem signedStoppedSize_carrier_compact_convex (n : ℕ) :
    IsCompact (Icc (0 : Unit → ℝ) (fun _ => (n : ℝ))) ∧
      Convex ℝ (Icc (0 : Unit → ℝ) (fun _ => (n : ℝ))) :=
  ⟨isCompact_Icc, convex_Icc _ _⟩

/-- The scalar generator is exactly the original size generator before the
canonical stop and vanishes after it, including all zero-exit samples. -/
theorem signedStoppedSize_generator {Ω : Type} (a b : ℝ) (X : Ω → Path E) (n : ℕ)
    (f : (Unit → ℝ) → ℝ) (t : Time) (ω : Ω) :
    itoGenerator f (signedStoppedSize X n t ω)
      (fun i => signedStoppedSizeDrift a b X n i t ω)
      (fun i j => signedStoppedSizeCovariance X n i j t ω) =
    if 0 < signedSizeExit X n ω ∧ t ≤ signedSizeExit X n ω then
      itoGenerator f (fun _ => signedSize (X ω t))
        (fun _ => signedSizeDrift a b (X ω t))
        (fun _ _ => (signedSizeCovarianceCoefficient (X ω t)).re) else 0 := by
  by_cases hp : 0 < signedSizeExit X n ω
  · by_cases ht : t ≤ signedSizeExit X n ω
    · simp only [hp, ht, and_self, ite_true]
      congr 1
      · funext i
        rw [signedStoppedSize_apply, ite_eq_left hp, min_eq_left ht]
      · funext i
        simp [signedStoppedSizeDrift, signedStoppedDensity_apply, hp, ht,
          signedEvaluationExit_eq_signedSizeExit]
      · funext i j
        simp [signedStoppedSizeCovariance, signedStoppedDensity_apply, hp, ht,
          signedEvaluationExit_eq_signedSizeExit]
    · simp [itoGenerator, signedStoppedSizeDrift, signedStoppedSizeCovariance,
        signedStoppedDensity_apply, hp, ht, signedEvaluationExit_eq_signedSizeExit]
  · simp [itoGenerator, signedStoppedSizeDrift, signedStoppedSizeCovariance,
      signedStoppedDensity_apply, hp, signedEvaluationExit_eq_signedSizeExit]

/-- The original scalar size generator applied to a test. -/
def signedSizeTestGenerator (a b : ℝ) (f : (Unit → ℝ) → ℝ) (g : E) : ℝ :=
  itoGenerator f (fun _ => signedSize g) (fun _ => signedSizeDrift a b g)
    (fun _ _ => (signedSizeCovarianceCoefficient g).re)

/-- Exact cutoff interpretation of the nonlinear generator density. -/
theorem signedStoppedSize_itoDensity {Ω : Type} (a b : ℝ) (X : Ω → Path E) (n : ℕ)
    (f : (Unit → ℝ) → ℝ) :
    itoDensity f (signedStoppedSize X n) (signedStoppedSizeDrift a b X n)
      (signedStoppedSizeCovariance X n) = signedStoppedDensity X n (signedSizeTestGenerator a b f) := by
  funext t ω
  rw [itoDensity, signedStoppedSize_generator, signedStoppedDensity_apply,
    signedEvaluationExit_eq_signedSizeExit]
  rfl

/-- A nonlinear bounded-data Itô residual is exactly the original scalar size
test residual stopped at the canonical exit. This includes exit zero and
requires no initial moment or test integrability premise. -/
theorem signedStoppedSize_itoResidual {Ω : Type} (a b : ℝ) (X : Ω → Path E) (n : ℕ)
    (f : (Unit → ℝ) → ℝ) :
    itoResidual f (signedStoppedSize X n) (signedStoppedSizeDrift a b X n)
      (signedStoppedSizeCovariance X n) =
    stoppedProcess (fun t ω => f (fun _ : Unit => signedSize (X ω t)) -
      f (fun _ : Unit => signedSize (X ω 0)) -
      timeIntegral (fun r => signedSizeTestGenerator a b f (X ω r)) t)
      (fun ω => (signedSizeExit X n ω : WithTop Time)) := by
  funext t ω
  rw [itoResidual, signedStoppedSize_itoDensity, primitive_signedStoppedDensity,
    signedEvaluationExit_eq_signedSizeExit, finite_stop_apply]
  have he (r : Time) : signedStoppedSize X n r ω = fun _ : Unit =>
      if 0 < signedSizeExit X n ω then signedSize (X ω (min r (signedSizeExit X n ω))) else 0 := by
    funext i
    exact signedStoppedSize_apply X n r ω i
  rw [he, he]
  by_cases hp : 0 < signedSizeExit X n ω
  · simp only [hp, ite_true, zero_min]
  · have hz : signedSizeExit X n ω = 0 := eq_zero_of_nonpos (le_of_not_gt hp)
    simp [hz, timeIntegral]

/-- The original scalar carré-du-champ of the size test. -/
def signedSizeTestVariance (f : (Unit → ℝ) → ℝ) (g : E) : ℝ :=
  itoFirstOrder f (fun _ => signedSize g) () ^ 2 * (signedSizeCovarianceCoefficient g).re

/-- The nonlinear square density has the same exact cutoff interpretation. -/
theorem signedStoppedSize_itoSquareDensity {Ω : Type} (X : Ω → Path E) (n : ℕ)
    (f : (Unit → ℝ) → ℝ) :
    itoSquareDensity f (signedStoppedSize X n) (signedStoppedSizeCovariance X n) =
      signedStoppedDensity X n (signedSizeTestVariance f) := by
  funext t ω
  simp only [itoSquareDensity, Fintype.sum_unique, signedStoppedSizeCovariance,
    signedStoppedDensity_apply, signedEvaluationExit_eq_signedSizeExit]
  by_cases hp : 0 < signedSizeExit X n ω
  · by_cases ht : t ≤ signedSizeExit X n ω
    · have he : signedStoppedSize X n t ω = fun _ : Unit => signedSize (X ω t) := by
        funext i
        rw [signedStoppedSize_apply, ite_eq_left hp, min_eq_left ht]
      simp only [hp, ht, and_self, ite_true, he, signedSizeTestVariance, pow_two]
    · simp only [hp, ht, and_false, ite_false, mul_zero]
  · simp only [hp, false_and, ite_false, mul_zero]

/-- The bounded-data nonlinear square compensation is precisely the stopped
original nonlinear square compensation, with the scalar carré-du-champ. -/
theorem signedStoppedSize_itoSquareResidual {Ω : Type} (a b : ℝ) (X : Ω → Path E) (n : ℕ)
    (f : (Unit → ℝ) → ℝ) :
    (fun t ω => itoResidual f (signedStoppedSize X n) (signedStoppedSizeDrift a b X n)
      (signedStoppedSizeCovariance X n) t ω ^ 2 -
        primitive (itoSquareDensity f (signedStoppedSize X n) (signedStoppedSizeCovariance X n)) t ω) =
    stoppedProcess (fun t ω =>
      (f (fun _ : Unit => signedSize (X ω t)) - f (fun _ : Unit => signedSize (X ω 0)) -
        timeIntegral (fun r => signedSizeTestGenerator a b f (X ω r)) t)^2 -
      timeIntegral (fun r => signedSizeTestVariance f (X ω r)) t)
      (fun ω => (signedSizeExit X n ω : WithTop Time)) := by
  rw [signedStoppedSize_itoResidual, signedStoppedSize_itoSquareDensity]
  funext t ω
  rw [primitive_signedStoppedDensity, signedEvaluationExit_eq_signedSizeExit,
    finite_stop_apply, finite_stop_apply]

/-- A smooth scalar test has a continuous original size generator. -/
theorem continuous_signedSizeTestGenerator (a b : ℝ) {f : (Unit → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) : Continuous (signedSizeTestGenerator a b f) := by
  have hx : Continuous (fun g : E => fun _ : Unit => signedSize g) :=
    continuous_pi (fun _ => continuous_signedSize)
  unfold signedSizeTestGenerator itoGenerator
  simp only [Fintype.sum_unique]
  exact (((continuous_itoFirstOrder hf ()).comp hx).mul (continuous_sizeDrift a b)).add
    (((continuous_itoSecondOrder hf () ()).comp hx).mul
      continuous_signedSizeCovarianceCoefficient_re |>.const_mul (1 / 2))

/-- The stopped smooth-test residual is uniformly bounded over all times and
samples; the time cap in the canonical exit is essential here. -/
theorem SignedSizeCharacteristics.stoppedSize_itoResidual_bound
    {Ω : Type} [m : MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {F : Filtration Time m} {a b : ℝ} {X : Ω → Path E}
    (h : SignedSizeCharacteristics P F a b X) (n : ℕ)
    {f : (Unit → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) :
    ∃ C : ℝ, ∀ t ω, ‖itoResidual f (signedStoppedSize X n) (signedStoppedSizeDrift a b X n)
      (signedStoppedSizeCovariance X n) t ω‖ ≤ C := by
  have hdata := h.stoppedSize_boundedItoData n
  obtain ⟨C, hC⟩ := (signedStoppedSize_carrier_compact_convex n).1.exists_bound_of_continuousOn
    hf.continuous.continuousOn
  obtain ⟨D, hD, hDb⟩ := density_bound X n (continuous_signedSizeTestGenerator a b hf)
  refine ⟨C + C + D*n, fun t ω => ?_⟩
  rw [itoResidual, signedStoppedSize_itoDensity]
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add (hC _ (hdata.state_mem t ω)) (hC _ (hdata.state_mem 0 ω))))
    (primitive_bound X n _ hD hDb t ω))

/-- Every smooth scalar size test gives a true martingale after the canonical
stop, conditional only on the supplied exact size characteristics. -/
theorem SignedSizeCharacteristics.stoppedSize_itoResidual_martingale
    {Ω : Type} [m : MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {F : Filtration Time m} {a b : ℝ} {X : Ω → Path E}
    (h : SignedSizeCharacteristics P F a b X) (n : ℕ)
    {f : (Unit → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) :
    Martingale (itoResidual f (signedStoppedSize X n) (signedStoppedSizeDrift a b X n)
      (signedStoppedSizeCovariance X n)) F (P : Measure Ω) :=
  (h.stoppedSize_boundedItoData n).itoResidual_martingale
    (signedStoppedSize_carrier_compact_convex n).1 (signedStoppedSize_carrier_compact_convex n).2 hf

/-- The same stopped test has its exact true-martingale square compensator. -/
theorem SignedSizeCharacteristics.stoppedSize_itoSquareResidual_martingale
    {Ω : Type} [m : MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {F : Filtration Time m} {a b : ℝ} {X : Ω → Path E}
    (h : SignedSizeCharacteristics P F a b X) (n : ℕ)
    {f : (Unit → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) :
    Martingale (fun t ω => itoResidual f (signedStoppedSize X n) (signedStoppedSizeDrift a b X n)
      (signedStoppedSizeCovariance X n) t ω ^ 2 -
        primitive (itoSquareDensity f (signedStoppedSize X n) (signedStoppedSizeCovariance X n)) t ω)
      F (P : Measure Ω) := by
  obtain ⟨C, hC⟩ := h.stoppedSize_itoResidual_bound n hf
  exact (h.stoppedSize_boundedItoData n).itoResidual_square_martingale
    (signedStoppedSize_carrier_compact_convex n).1 (signedStoppedSize_carrier_compact_convex n).2 hf hC

end LaguerrePolyaEvolutions
