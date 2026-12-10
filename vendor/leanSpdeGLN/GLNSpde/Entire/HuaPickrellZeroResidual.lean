import GLNSpde.Entire.HuaPickrellContourWindowVersions
import GLNSpde.Entire.HuaPickrellSPDEJetBorel

/-! Canonical signed zero coordinates for the moving-contour proof of
equation (69), with adaptation in the original entire-path filtration. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped NNReal Topology
open MatrixBougerol.RelativeNullAugmentation

namespace GLNSpde
open Draft

/-- The canonical (i)-th zero of the entire state when the simple-zero
labels of Assumption 1.7 exist. The inverse uses Lean's total field inverse. -/
def huaPickrellZeroState (i : ZeroIndex) (f : LP (1/2)) : ℝ :=
  (signedParticle (signedCanonicalHomeomorph.symm f) i)⁻¹

theorem measurable_huaPickrellZeroState (i : ZeroIndex) :
    Measurable (huaPickrellZeroState i) :=
  ((continuous_apply i).comp
    (continuous_signedParticle.comp signedCanonicalHomeomorph.symm.continuous)).measurable.inv

theorem huaPickrellZeroState_eq_of_labels {f : LP (1/2)} {roots : ZeroIndex → ℝ}
    (h : labelsSignedZeros f.val roots) (i : ZeroIndex) :
    huaPickrellZeroState i f = roots i := by
  rw [huaPickrellZeroState, signedParticle_eq_inv_labelsSignedZeros h i, inv_inv]

def huaPickrellZeroCoordinate (i : ZeroIndex) (t : Time) (p : HPJetPath) : ℝ :=
  huaPickrellZeroState i (p t)

@[simp]
theorem huaPickrellZeroCoordinate_eq_inv_particle (i : ZeroIndex) (t : Time) (p : HPJetPath) :
    huaPickrellZeroCoordinate i t p = (huaPickrellReciprocalParticlePath i p t)⁻¹ := rfl

theorem huaPickrellZeroCoordinate_eq_of_labels {p : HPJetPath} {roots : Time → ZeroIndex → ℝ}
    {t : Time} (h : labelsSignedZeros (p t).val (roots t)) (i : ZeroIndex) :
    huaPickrellZeroCoordinate i t p = roots t i := huaPickrellZeroState_eq_of_labels h i

theorem stronglyAdapted_huaPickrellZeroCoordinate (i : ZeroIndex) :
    StronglyAdapted pathFiltration (huaPickrellZeroCoordinate i) :=
  fun t => ((measurable_huaPickrellZeroState i).comp
    (pathFiltration_measurable_eval t t le_rfl)).stronglyMeasurable

theorem continuous_huaPickrellZeroCoordinate_of_labels {p : HPJetPath}
    {roots : Time → ZeroIndex → ℝ} (h : ∀ t, labelsSignedZeros (p t).val (roots t))
    (i : ZeroIndex) : Continuous (fun t => huaPickrellZeroCoordinate i t p) :=
  ((continuous_apply i).comp (continuous_huaPickrellRoots_of_labelsSignedZeros h)).congr
    (fun t => (huaPickrellZeroCoordinate_eq_of_labels (h t) i).symm)

private theorem continuous_zeroDriftFirstJet :
    Continuous (fun q : Entire × ℝ => deriv q.1.val (q.2 : ℂ)) :=
  continuous_entire_eval.comp ((continuous_entireDeriv.comp continuous_fst).prodMk
    (Complex.continuous_ofReal.comp continuous_snd))

private theorem continuous_zeroDriftSecondJet :
    Continuous (fun q : Entire × ℝ => deriv₂ q.1.val (q.2 : ℂ)) :=
  continuous_entire_eval.comp
    (((continuous_entireDeriv.comp continuous_entireDeriv).comp continuous_fst).prodMk
      (Complex.continuous_ofReal.comp continuous_snd))

theorem measurable_hpFixedContourRootDrift (s : ℂ) :
    Measurable (fun q : Entire × ℝ => hpFixedContourRootDrift s q.1 q.2) := by
  simp only [hpFixedContourRootDrift, regularLogDerivative_eq_jetRatio]
  exact (measurable_snd.const_mul _).add (((measurable_snd.pow_const _).const_mul _).mul
    (Complex.continuous_re.measurable.comp
      (continuous_zeroDriftSecondJet.measurable.div
        (continuous_zeroDriftFirstJet.measurable.const_mul (2 : ℂ)))))

theorem continuousOn_hpFixedContourRootDrift (s : ℂ) :
    ContinuousOn (fun q : Entire × ℝ => hpFixedContourRootDrift s q.1 q.2)
      {q : Entire × ℝ | deriv q.1.val (q.2 : ℂ) ≠ 0} := by
  simp only [hpFixedContourRootDrift, regularLogDerivative_eq_jetRatio]
  have h := continuous_zeroDriftSecondJet.continuousOn.div
    ((continuous_zeroDriftFirstJet.const_mul (2 : ℂ)).continuousOn)
    (fun q hq => mul_ne_zero (by norm_num) hq)
  exact ((continuous_snd.const_mul _).continuousOn).add
    (((continuous_snd.pow _).const_mul _).continuousOn.mul
      (Complex.continuous_re.comp_continuousOn h))

def huaPickrellZeroStateDrift (s : ℂ) (i : ZeroIndex) (f : LP (1/2)) : ℝ :=
  hpFixedContourRootDrift s f.val (huaPickrellZeroState i f)

theorem measurable_huaPickrellZeroStateDrift (s : ℂ) (i : ZeroIndex) :
    Measurable (huaPickrellZeroStateDrift s i) :=
  (measurable_hpFixedContourRootDrift s).comp
    (measurable_subtype_coe.prodMk (measurable_huaPickrellZeroState i))

def huaPickrellZeroDrift (s : ℂ) (i : ZeroIndex) (t : Time) (p : HPJetPath) : ℝ :=
  huaPickrellZeroStateDrift s i (p t)

theorem huaPickrellZeroDrift_eq_of_labels (s : ℂ) {p : HPJetPath}
    {roots : Time → ZeroIndex → ℝ} {t : Time}
    (h : labelsSignedZeros (p t).val (roots t)) (i : ZeroIndex) :
    huaPickrellZeroDrift s i t p = hpFixedContourRootDrift s (p t).val (roots t i) := by
  rw [huaPickrellZeroDrift, huaPickrellZeroStateDrift, huaPickrellZeroState_eq_of_labels h]

theorem stronglyAdapted_huaPickrellZeroDrift (s : ℂ) (i : ZeroIndex) :
    StronglyAdapted pathFiltration (huaPickrellZeroDrift s i) :=
  fun t => ((measurable_huaPickrellZeroStateDrift s i).comp
    (pathFiltration_measurable_eval t t le_rfl)).stronglyMeasurable

theorem continuous_huaPickrellZeroDrift_of_labels (s : ℂ) {p : HPJetPath}
    {roots : Time → ZeroIndex → ℝ} (h : ∀ t, labelsSignedZeros (p t).val (roots t))
    (i : ZeroIndex) : Continuous (fun t => huaPickrellZeroDrift s i t p) := by
  have harg : Continuous (fun t => ((p t).val, huaPickrellZeroCoordinate i t p)) :=
    (continuous_subtype_val.comp p.continuous).prodMk
      (continuous_huaPickrellZeroCoordinate_of_labels h i)
  apply (continuousOn_hpFixedContourRootDrift s).comp_continuous harg
  intro t
  change deriv (p t).val.val ((huaPickrellZeroCoordinate i t p : ℝ) : ℂ) ≠ 0
  rw [huaPickrellZeroCoordinate_eq_of_labels (h t) i]
  exact (h t).2.2.2.2.2 i

def huaPickrellZeroStateBracketDensity (i j : ZeroIndex) (f : LP (1/2)) : ℝ :=
  if i = j then 2 * huaPickrellZeroState i f ^ 2 else 0

theorem measurable_huaPickrellZeroStateBracketDensity (i j : ZeroIndex) :
    Measurable (huaPickrellZeroStateBracketDensity i j) := by
  change Measurable (fun f : LP (1/2) => if i = j then 2 * huaPickrellZeroState i f ^ 2 else 0)
  by_cases hij : i = j
  · simpa only [ite_eq_left hij] using
      ((measurable_huaPickrellZeroState i).pow_const 2).const_mul (2 : ℝ)
  · simpa only [ite_eq_right hij] using
      (measurable_const : Measurable (fun _ : LP (1/2) => (0 : ℝ)))

def huaPickrellZeroBracketDensity (i j : ZeroIndex) (t : Time) (p : HPJetPath) : ℝ :=
  huaPickrellZeroStateBracketDensity i j (p t)

theorem huaPickrellZeroBracketDensity_eq (i j : ZeroIndex) (t : Time) (p : HPJetPath) :
    huaPickrellZeroBracketDensity i j t p =
      if i = j then 2 * huaPickrellZeroCoordinate i t p ^ 2 else 0 := rfl

theorem stronglyAdapted_huaPickrellZeroBracketDensity (i j : ZeroIndex) :
    StronglyAdapted pathFiltration (huaPickrellZeroBracketDensity i j) :=
  fun t => ((measurable_huaPickrellZeroStateBracketDensity i j).comp
    (pathFiltration_measurable_eval t t le_rfl)).stronglyMeasurable

theorem continuous_huaPickrellZeroBracketDensity_of_labels {p : HPJetPath}
    {roots : Time → ZeroIndex → ℝ} (h : ∀ t, labelsSignedZeros (p t).val (roots t))
    (i j : ZeroIndex) : Continuous (fun t => huaPickrellZeroBracketDensity i j t p) := by
  by_cases hij : i = j
  · simpa only [huaPickrellZeroBracketDensity_eq, ite_eq_left hij, Pi.pow_apply] using
      ((continuous_huaPickrellZeroCoordinate_of_labels h i).pow 2).const_mul (2 : ℝ)
  · simpa only [huaPickrellZeroBracketDensity_eq, ite_eq_right hij] using
      (continuous_const : Continuous (fun _ : Time => (0 : ℝ)))

/-- The zero residual corresponding to the drift in (69). -/
def huaPickrellZeroResidual (s : ℂ) (i : ZeroIndex) (t : Time) (p : HPJetPath) : ℝ :=
  huaPickrellZeroCoordinate i t p - huaPickrellZeroCoordinate i 0 p -
    timeIntegral (fun r => huaPickrellZeroDrift s i r p) t

def huaPickrellZeroBracket (i j : ZeroIndex) (t : Time) (p : HPJetPath) : ℝ :=
  timeIntegral (fun r => huaPickrellZeroBracketDensity i j r p) t

@[simp]
theorem huaPickrellZeroResidual_zero (s : ℂ) (i : ZeroIndex) (p : HPJetPath) :
    huaPickrellZeroResidual s i 0 p = 0 := by simp [huaPickrellZeroResidual, timeIntegral]

@[simp]
theorem huaPickrellZeroBracket_zero (i j : ZeroIndex) (p : HPJetPath) :
    huaPickrellZeroBracket i j 0 p = 0 := by simp [huaPickrellZeroBracket, timeIntegral]

theorem stronglyAdapted_stateTimeIntegral {S : Type} [TopologicalSpace S] [MeasurableSpace S]
    [BorelSpace S] [MetrizableSpace S] [SecondCountableTopology S] {g : S → ℝ} (hg : Measurable g) :
    StronglyAdapted pathFiltration (fun t p => timeIntegral (fun r => g (p r)) t) := by
  intro t
  have h := stronglyAdapted_stoppedTimeIntegral
    (τ := fun _ : Path S => t) (isStoppingTime_const pathFiltration t) hg t
  simpa only [min_self] using h

theorem stronglyAdapted_huaPickrellZeroDriftPrimitive (s : ℂ) (i : ZeroIndex) :
    StronglyAdapted pathFiltration
      (fun t p => timeIntegral (fun r => huaPickrellZeroDrift s i r p) t) :=
  stronglyAdapted_stateTimeIntegral (measurable_huaPickrellZeroStateDrift s i)

theorem stronglyAdapted_huaPickrellZeroResidual (s : ℂ) (i : ZeroIndex) :
    StronglyAdapted pathFiltration (huaPickrellZeroResidual s i) :=
  ((stronglyAdapted_huaPickrellZeroCoordinate i).sub
      (fun _ => (stronglyAdapted_huaPickrellZeroCoordinate i 0).mono (pathFiltration.mono zero_le))).sub
    (stronglyAdapted_huaPickrellZeroDriftPrimitive s i)

theorem stronglyAdapted_huaPickrellZeroBracket (i j : ZeroIndex) :
    StronglyAdapted pathFiltration (huaPickrellZeroBracket i j) :=
  stronglyAdapted_stateTimeIntegral (measurable_huaPickrellZeroStateBracketDensity i j)

theorem continuous_timeIntegral_of_continuous {g : Time → ℝ} (hg : Continuous g) :
    Continuous (fun t => timeIntegral g t) :=
  (intervalIntegral.continuous_primitive
    (fun a b => (hg.comp continuous_real_toNNReal).intervalIntegrable a b) 0).comp NNReal.continuous_coe

theorem continuous_huaPickrellZeroResidual_of_labels (s : ℂ) {p : HPJetPath}
    {roots : Time → ZeroIndex → ℝ} (h : ∀ t, labelsSignedZeros (p t).val (roots t))
    (i : ZeroIndex) : Continuous (fun t => huaPickrellZeroResidual s i t p) :=
  ((continuous_huaPickrellZeroCoordinate_of_labels h i).sub continuous_const).sub
    (continuous_timeIntegral_of_continuous (continuous_huaPickrellZeroDrift_of_labels s h i))

theorem continuous_huaPickrellZeroBracket_of_labels {p : HPJetPath}
    {roots : Time → ZeroIndex → ℝ} (h : ∀ t, labelsSignedZeros (p t).val (roots t))
    (i j : ZeroIndex) : Continuous (fun t => huaPickrellZeroBracket i j t p) :=
  continuous_timeIntegral_of_continuous (continuous_huaPickrellZeroBracketDensity_of_labels h i j)

theorem huaPickrellZeroRates_ae_intervalIntegrable (s : ℂ) (μ : PathLaw (LP (1/2)))
    (hAss : assumption17 μ) :
    ∀ᵐ p ∂μ.toMeasure,
      (∀ i (a b : ℝ), IntervalIntegrable
        (fun r => huaPickrellZeroDrift s i r.toNNReal p) volume a b) ∧
      ∀ i j (a b : ℝ), IntervalIntegrable
        (fun r => huaPickrellZeroBracketDensity i j r.toNNReal p) volume a b := by
  obtain ⟨roots, h⟩ := hAss
  filter_upwards [h] with p hp
  exact ⟨fun i a b =>
    ((continuous_huaPickrellZeroDrift_of_labels s hp.1 i).comp
      continuous_real_toNNReal).intervalIntegrable a b,
    fun i j a b => ((continuous_huaPickrellZeroBracketDensity_of_labels hp.1 i j).comp
      continuous_real_toNNReal).intervalIntegrable a b⟩

theorem exists_relativeContinuousProcessVersion {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration Time mΩ}
    (Y : Time → Ω → ℝ) (hYa : StronglyAdapted F Y)
    (hYc : ∀ᵐ p ∂P, Continuous (fun t => Y t p)) :
    ∃ V : Ω → Path ℝ,
      StronglyAdapted (relativeFiltration P F) (fun t p => V p t) ∧
        ∀ᵐ p ∂P, ∀ t, V p t = Y t p := by
  obtain ⟨V, hVm, hV⟩ := ISDE.Finite.exists_continuousPath_version 0 Y
    (fun t => ((hYa t).mono (F.le t)).measurable) hYc
  exact ⟨V, stronglyAdapted_of_measurable_modifications P F _
    (fun t => (ContinuousMap.measurable_eval t).comp hVm)
    (fun t => ⟨Y t, hYa t, hV.mono fun _ hp => hp t⟩), hV⟩

/-- The three raw zero processes have continuous versions in the relative
filtration, with all labels and times identified on one event. -/
theorem exists_huaPickrellZeroProcessVersions (s : ℂ) (μ : PathLaw (LP (1/2)))
    (hAss : assumption17 μ) :
    ∃ (X J : ZeroIndex → HPJetPath → Path ℝ) (A : ZeroIndex → ZeroIndex → HPJetPath → Path ℝ),
      (∀ i, StronglyAdapted (relativeFiltration μ.toMeasure pathFiltration) (fun t p => X i p t)) ∧
      (∀ i, StronglyAdapted (relativeFiltration μ.toMeasure pathFiltration) (fun t p => J i p t)) ∧
      (∀ i j, StronglyAdapted (relativeFiltration μ.toMeasure pathFiltration) (fun t p => A i j p t)) ∧
      ∀ᵐ p ∂μ.toMeasure, ∀ t,
        (∀ i, X i p t = huaPickrellZeroCoordinate i t p ∧ J i p t = huaPickrellZeroResidual s i t p) ∧
        ∀ i j, A i j p t = huaPickrellZeroBracket i j t p := by
  obtain ⟨roots, h⟩ := hAss
  have hX (i : ZeroIndex) := exists_relativeContinuousProcessVersion _
    (stronglyAdapted_huaPickrellZeroCoordinate i)
    (h.mono fun _ hp => continuous_huaPickrellZeroCoordinate_of_labels hp.1 i)
  have hJ (i : ZeroIndex) := exists_relativeContinuousProcessVersion _
    (stronglyAdapted_huaPickrellZeroResidual s i)
    (h.mono fun _ hp => continuous_huaPickrellZeroResidual_of_labels s hp.1 i)
  have hA (i j : ZeroIndex) := exists_relativeContinuousProcessVersion _
    (stronglyAdapted_huaPickrellZeroBracket i j)
    (h.mono fun _ hp => continuous_huaPickrellZeroBracket_of_labels hp.1 i j)
  choose X hXa hXe using hX
  choose J hJa hJe using hJ
  choose A hAa hAe using hA
  refine ⟨X, J, A, hXa, hJa, hAa, ?_⟩
  filter_upwards [ae_all_iff.mpr hXe, ae_all_iff.mpr hJe,
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (hAe i))] with p hX pJ pA t
  exact ⟨fun i => ⟨hX i t, pJ i t⟩, fun i j => pA i j t⟩

theorem exists_huaPickrellZeroDriftVersions (s : ℂ) (μ : PathLaw (LP (1/2)))
    (hAss : assumption17 μ) :
    ∃ D : ZeroIndex → HPJetPath → Path ℝ,
      (∀ i, StronglyAdapted (relativeFiltration μ.toMeasure pathFiltration) (fun t p => D i p t)) ∧
      ∀ᵐ p ∂μ.toMeasure, ∀ i t, D i p t = huaPickrellZeroDrift s i t p := by
  obtain ⟨roots, h⟩ := hAss
  have hD (i : ZeroIndex) := exists_relativeContinuousProcessVersion _
    (stronglyAdapted_huaPickrellZeroDrift s i)
    (h.mono fun _ hp => continuous_huaPickrellZeroDrift_of_labels s hp.1 i)
  choose D hDa hDe using hD
  exact ⟨D, hDa, ae_all_iff.mpr hDe⟩

theorem timeIntegral_sub_of_continuous {g : Time → ℝ} (hg : Continuous g) (a b : Time) :
    timeIntegral g b - timeIntegral g a = ∫ r in (a : ℝ)..(b : ℝ), g r.toNNReal := by
  have hf : Continuous (fun r : ℝ => g r.toNNReal) := hg.comp continuous_real_toNNReal
  unfold timeIntegral
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 (a : ℝ)) (hf.intervalIntegrable (a : ℝ) (b : ℝ))]
  ring

/-- The fixed contour's real zero residual is the masked increment of
the canonical (i)-th zero residual. -/
theorem hpFixedContourRootResidual_eq_zeroIncrement (s : ℂ) {p : HPJetPath}
    (roots : HPJetPath → Time → ZeroIndex → ℝ)
    (h : ∀ t, labelsSignedZeros (p t).val (roots p t)) (i : ZeroIndex)
    (a : HPJetPath → Time) (b : Time → HPJetPath → Time) (E : Set HPJetPath) (t : Time) :
    hpFixedContourRootResidual s id roots i a b E t p =
      E.indicator (fun q => huaPickrellZeroResidual s i (b t q) q -
        huaPickrellZeroResidual s i (a q) q) p := by
  by_cases hp : p ∈ E
  · have hD := timeIntegral_sub_of_continuous (continuous_huaPickrellZeroDrift_of_labels s h i) (a p) (b t p)
    rw [hpFixedContourRootResidual, indicator_of_mem hp, indicator_of_mem hp]
    simp only [id_eq, huaPickrellZeroResidual, huaPickrellZeroCoordinate_eq_of_labels (h _) i]
    simp_rw [huaPickrellZeroDrift_eq_of_labels s (h _) i] at hD ⊢
    linarith only [hD]
  · simp [hpFixedContourRootResidual, indicator_of_notMem hp]

/-- The fixed contour's bracket compensator is the masked increment of
the canonical mixed bracket primitive, with the same diagonal factor two. -/
theorem hpFixedContourRootCompensator_eq_zeroIncrement {p : HPJetPath}
    (roots : HPJetPath → Time → ZeroIndex → ℝ)
    (h : ∀ t, labelsSignedZeros (p t).val (roots p t)) (i j : ZeroIndex)
    (a : HPJetPath → Time) (b : Time → HPJetPath → Time) (E : Set HPJetPath) (t : Time) :
    hpFixedContourRootCompensator roots i j a b E t p =
      E.indicator (fun q => huaPickrellZeroBracket i j (b t q) q -
        huaPickrellZeroBracket i j (a q) q) p := by
  by_cases hp : p ∈ E
  · rw [hpFixedContourRootCompensator, indicator_of_mem hp, indicator_of_mem hp,
      huaPickrellZeroBracket, huaPickrellZeroBracket,
      timeIntegral_sub_of_continuous (continuous_huaPickrellZeroBracketDensity_of_labels h i j)]
    by_cases hij : i = j
    · simp only [ite_eq_left hij, huaPickrellZeroBracketDensity_eq,
        huaPickrellZeroCoordinate_eq_of_labels (h _) i]
    · simp [ite_eq_right hij, huaPickrellZeroBracketDensity_eq]
  · simp [hpFixedContourRootCompensator, indicator_of_notMem hp]

end GLNSpde
