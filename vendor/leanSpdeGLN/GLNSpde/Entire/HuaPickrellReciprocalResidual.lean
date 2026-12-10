import GLNSpde.Entire.HuaPickrellReciprocalPreExcessTests
import GLNSpde.Entire.HuaPickrellFiniteDriftLimit
import GLNSpde.Entire.HPLimitTransfer

/-! On the paths in Assumption 1.7, (70) has a continuous local drift
read from the first two jets at a simple zero. This gives the adapted
continuous residual required by the reciprocal driver reconstruction. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped Interval NNReal Topology
open LaguerreGeneral.Internal
open MatrixBougerol.RelativeNullAugmentation

namespace GLNSpde
open Draft

private def hpMarkedParticle (i : ZeroIndex) (f : LP (1/2)) : ℝ :=
  signedParticle (signedCanonicalHomeomorph.symm f) i

private theorem continuous_hpMarkedParticle (i : ZeroIndex) : Continuous (hpMarkedParticle i) :=
  (continuous_apply i).comp (continuous_signedParticle.comp signedCanonicalHomeomorph.symm.continuous)

/-- The marked simple-zero jet form of the pre-excess drift in (70),
with its total measurable extension to all states. -/
def hpReciprocalJetDrift (s : ℂ) (i : ZeroIndex) (f : LP (1/2)) : ℝ :=
  let y := hpMarkedParticle i f
  let u := (y : ℂ)⁻¹
  (-2) * s.re * y - 2 * (logDeriv (dslope f.val.val u) u).re

theorem measurable_hpReciprocalJetDrift (s : ℂ) (i : ZeroIndex) :
    Measurable (hpReciprocalJetDrift s i) := by
  let y := hpMarkedParticle i
  let u (f : LP (1/2)) := (y f : ℂ)⁻¹
  have hy : Measurable y := (continuous_hpMarkedParticle i).measurable
  have hu : Measurable u := (Complex.continuous_ofReal.measurable.comp hy).inv
  have h₁ : Measurable (fun f : LP (1/2) => deriv f.val.val (u f)) :=
    continuous_entire_eval.measurable.comp
      ((continuous_entireDeriv.measurable.comp measurable_subtype_coe).prodMk hu)
  have h₂ : Measurable (fun f : LP (1/2) => deriv₂ f.val.val (u f)) :=
    continuous_entire_eval.measurable.comp
      (((continuous_entireDeriv.comp continuous_entireDeriv).measurable.comp measurable_subtype_coe).prodMk hu)
  change Measurable (fun f : LP (1/2) => (-2) * s.re * y f -
    2 * (logDeriv (dslope f.val.val (u f)) (u f)).re)
  simp only [regularLogDerivative_eq_jetRatio]
  exact (hy.const_mul _).sub
    ((Complex.continuous_re.measurable.comp (h₂.div (h₁.const_mul _))).const_mul _)

private theorem hpMarkedParticle_ne_zero_of_labels {f : LP (1/2)} {roots : ZeroIndex → ℝ}
    (h : labelsSignedZeros f.val roots) (i : ZeroIndex) : hpMarkedParticle i f ≠ 0 := by
  unfold hpMarkedParticle
  rw [signedParticle_eq_inv_labelsSignedZeros h]
  apply inv_ne_zero
  cases i with
  | inl i => exact (h.2.1 i).ne
  | inr i => exact (h.2.2.2.1 i).ne'

private theorem hpMarkedParticle_simple_of_labels {f : LP (1/2)} {roots : ZeroIndex → ℝ}
    (h : labelsSignedZeros f.val roots) (i : ZeroIndex) :
    deriv f.val.val ((hpMarkedParticle i f : ℂ)⁻¹) ≠ 0 := by
  unfold hpMarkedParticle
  rw [signedParticle_eq_inv_labelsSignedZeros h, Complex.ofReal_inv, inv_inv]
  exact h.2.2.2.2.2 i

/-- On a labelled simple zero the jet drift equals the (70) drift. -/
theorem hpJointPreExcessDrift_eq_jet_of_labels (s : ℂ) (i : ZeroIndex)
    {p : Path (LP (1/2))} {roots : Time → ZeroIndex → ℝ} (t : Time)
    (h : labelsSignedZeros (p t).val (roots t)) :
    hpJointPreExcessDrift s (huaPickrellReciprocalGraphPath p t) i = hpReciprocalJetDrift s i (p t) := by
  let f := p t
  let v := signedCanonicalHomeomorph.symm f
  have hγ : gammaHP f.val = v.val.2.2.1 := by
    have he := gammaHP_signedCanonicalHomeomorph v
    simpa only [v, Homeomorph.apply_symm_apply] using he
  change hpReciprocalDrift s (signedParticle v) (gammaHP f.val) i +
    2 * (hpSquareMassExcess v / signedParticle v i) = _
  rw [hγ]
  exact hpEnhancedReciprocalDrift_eq_regularLogDerivative s f i
    (hpMarkedParticle_ne_zero_of_labels h i) (hpMarkedParticle_simple_of_labels h i)

/-- The actual pre-excess drift of every marked particle is continuous
throughout any path with the labelled simple zeros of Assumption 1.7. -/
theorem continuous_hpJointPreExcessDrift_of_assumption17_path (s : ℂ) (i : ZeroIndex)
    {p : Path (LP (1/2))} {roots : Time → ZeroIndex → ℝ} (h : obeysAssumption17 p roots) :
    Continuous (fun t => hpJointPreExcessDrift s (huaPickrellReciprocalGraphPath p t) i) := by
  have he : (fun t => hpJointPreExcessDrift s (huaPickrellReciprocalGraphPath p t) i) =
      (fun t => hpReciprocalJetDrift s i (p t)) :=
    funext fun t => hpJointPreExcessDrift_eq_jet_of_labels s i t (h.1 t)
  rw [he]
  let y (t : Time) := hpMarkedParticle i (p t)
  let u (t : Time) := (y t : ℂ)⁻¹
  have hy : Continuous y := (continuous_hpMarkedParticle i).comp p.continuous
  have hu : Continuous u := (Complex.continuous_ofReal.comp hy).inv₀
    (fun t => Complex.ofReal_ne_zero.mpr (hpMarkedParticle_ne_zero_of_labels (h.1 t) i))
  have hF : Continuous (fun t : Time => (p t).val) := continuous_subtype_val.comp p.continuous
  have h₁ : Continuous (fun t : Time => deriv (p t).val.val (u t)) :=
    continuous_entire_eval.comp ((continuous_entireDeriv.comp hF).prodMk hu)
  have h₂ : Continuous (fun t : Time => deriv₂ (p t).val.val (u t)) :=
    continuous_entire_eval.comp
      (((continuous_entireDeriv.comp continuous_entireDeriv).comp hF).prodMk hu)
  have hn (t : Time) : (2 : ℂ) * deriv (p t).val.val (u t) ≠ 0 :=
    mul_ne_zero (by norm_num) (hpMarkedParticle_simple_of_labels (h.1 t) i)
  have hR := h₂.div (h₁.const_mul (2 : ℂ)) hn
  change Continuous (fun t : Time => (-2) * s.re * y t -
    2 * (logDeriv (dslope (p t).val.val (u t)) (u t)).re)
  simp only [regularLogDerivative_eq_jetRatio]
  exact (hy.const_mul _).sub ((Complex.continuous_re.comp hR).const_mul _)

/-- Assumption 1.7 supplies all ordinary-integrability obligations in
(70), on one event for all indices and real bounded intervals. -/
theorem huaPickrellPreExcessDrift_ae_intervalIntegrable (s : ℂ) (μ : PathLaw (LP (1/2)))
    (hAss : assumption17 μ) :
    ∀ᵐ p ∂μ.toMeasure, ∀ i (t : ℝ), IntervalIntegrable
      (fun r => hpJointPreExcessDrift s (huaPickrellReciprocalGraphPath p r.toNNReal) i) volume 0 t := by
  obtain ⟨roots, h⟩ := hAss
  exact h.mono fun p hp i t =>
    ((continuous_hpJointPreExcessDrift_of_assumption17_path s i hp).comp
      continuous_real_toNNReal).intervalIntegrable 0 t

private theorem stronglyAdapted_huaPickrellReciprocalParticlePath (i : ZeroIndex) :
    StronglyAdapted pathFiltration (fun t p => huaPickrellReciprocalParticlePath i p t) :=
  fun t => ((continuous_hpMarkedParticle i).measurable.comp
    (pathFiltration_measurable_eval t t le_rfl)).stronglyMeasurable

/-- Adapted pre-excess residual, defined for every path through the native
left time-sum primitive. It equals the ordinary-integral residual of
(70) simultaneously for all times under Assumption 1.7. -/
def huaPickrellPreExcessResidual (s : ℂ) (i : ZeroIndex) (t : Time) (p : Path (LP (1/2))) : ℝ :=
  huaPickrellReciprocalParticlePath i p t - huaPickrellReciprocalParticlePath i p 0 -
    adaptedTimePrimitive (fun r q => hpReciprocalJetDrift s i (q r)) t p

theorem stronglyAdapted_huaPickrellPreExcessResidual (s : ℂ) (i : ZeroIndex) :
    StronglyAdapted pathFiltration (huaPickrellPreExcessResidual s i) := by
  have hY := stronglyAdapted_huaPickrellReciprocalParticlePath i
  refine (hY.sub (fun t => (hY 0).mono (pathFiltration.mono zero_le))).sub ?_
  exact adaptedTimePrimitive_stronglyAdapted pathFiltration _
    (fun t => ((measurable_hpReciprocalJetDrift s i).comp
      (pathFiltration_measurable_eval t t le_rfl)).stronglyMeasurable)

/-- The adapted residual agrees with the ordinary drift integral and
has continuous paths on the common event of Assumption 1.7. -/
theorem huaPickrellPreExcessResidual_ae_spec (s : ℂ) (μ : PathLaw (LP (1/2)))
    (hAss : assumption17 μ) :
    ∀ᵐ p ∂μ.toMeasure, ∀ i, Continuous (fun t => huaPickrellPreExcessResidual s i t p) ∧
      ∀ t, huaPickrellPreExcessResidual s i t p = huaPickrellReciprocalParticlePath i p t -
        huaPickrellReciprocalParticlePath i p 0 -
        timeIntegral (fun r => hpJointPreExcessDrift s (huaPickrellReciprocalGraphPath p r) i) t := by
  obtain ⟨roots, h⟩ := hAss
  filter_upwards [h] with p hp i
  have he (r : Time) : hpJointPreExcessDrift s (huaPickrellReciprocalGraphPath p r) i =
      hpReciprocalJetDrift s i (p r) := hpJointPreExcessDrift_eq_jet_of_labels s i r (hp.1 r)
  have hc := continuous_hpJointPreExcessDrift_of_assumption17_path s i hp
  simp_rw [he] at hc
  have hA (t : Time) : adaptedTimePrimitive (fun r (q : Path (LP (1/2))) => hpReciprocalJetDrift s i (q r)) t p =
      timeIntegral (fun r => hpReciprocalJetDrift s i (p r)) t := by
    rw [timeIntegral, intervalIntegral.integral_of_le t.coe_nonneg]
    exact adaptedTimePrimitive_eq_integral _ p hc t
  refine ⟨?_, fun t => by simp only [huaPickrellPreExcessResidual, hA, he]⟩
  have hP : Continuous (fun t => timeIntegral (fun r => hpReciprocalJetDrift s i (p r)) t) :=
    (intervalIntegral.continuous_primitive
      (fun a b => (hc.comp continuous_real_toNNReal).intervalIntegrable a b) 0).comp NNReal.continuous_coe
  simp only [huaPickrellPreExcessResidual, hA]
  exact ((huaPickrellReciprocalParticlePath i p).continuous.sub continuous_const).sub hP

/-- The raw adapted simple-zero residual has a continuous adapted version
in the relative null augmentation, jointly for all reciprocal labels. -/
theorem exists_huaPickrellPreExcessResidualVersion (s : ℂ) (μ : PathLaw (LP (1/2)))
    (hAss : assumption17 μ) :
    ∃ J : ZeroIndex → Path (LP (1/2)) → Path ℝ,
      (∀ i, StronglyAdapted (relativeFiltration μ.toMeasure pathFiltration) (fun t p => J i p t)) ∧
      ∀ᵐ p ∂μ.toMeasure, ∀ i t, J i p t = huaPickrellPreExcessResidual s i t p ∧
        J i p t = huaPickrellReciprocalParticlePath i p t - huaPickrellReciprocalParticlePath i p 0 -
          timeIntegral (fun r => hpJointPreExcessDrift s (huaPickrellReciprocalGraphPath p r) i) t := by
  have hSpec := huaPickrellPreExcessResidual_ae_spec s μ hAss
  have hA := stronglyAdapted_huaPickrellPreExcessResidual s
  have hV (i : ZeroIndex) := ISDE.Finite.exists_continuousPath_version (P := μ.toMeasure) 0
    (huaPickrellPreExcessResidual s i) (fun t => ((hA i t).mono (pathFiltration.le t)).measurable)
    (hSpec.mono fun _ h => (h i).1)
  choose J hJ hEq using hV
  refine ⟨J, ?_, ?_⟩
  · intro i
    exact stronglyAdapted_of_measurable_modifications μ.toMeasure pathFiltration _
      (fun t => (ContinuousMap.measurable_eval t).comp (hJ i))
      (fun t => ⟨huaPickrellPreExcessResidual s i t, hA i t, (hEq i).mono fun _ h => h t⟩)
  · filter_upwards [ae_all_iff.mpr hEq, hSpec] with p he hp i t
    exact ⟨he i t, (he i t).trans ((hp i).2 t)⟩

/-- The physical bracket of the signed real reciprocal noises in (70). -/
def huaPickrellReciprocalBracket (i j : ZeroIndex) (t : Time) (p : Path (LP (1/2))) : ℝ :=
  if i = j then 2 * timeIntegral (fun r => huaPickrellReciprocalParticlePath i p r ^ 2) t else 0

theorem stronglyAdapted_huaPickrellReciprocalBracket (i j : ZeroIndex) :
    StronglyAdapted pathFiltration (huaPickrellReciprocalBracket i j) := by
  by_cases h : i = j
  · subst j
    let K (t : Time) (p : Path (LP (1/2))) := huaPickrellReciprocalParticlePath i p t ^ 2
    have ha : StronglyAdapted pathFiltration K := fun t =>
      ((stronglyAdapted_huaPickrellReciprocalParticlePath i t).measurable.pow_const 2).stronglyMeasurable
    have he : huaPickrellReciprocalBracket i i = fun t p => 2 * adaptedTimePrimitive K t p := by
      funext t p
      simp only [huaPickrellReciprocalBracket, ite_true, timeIntegral,
        intervalIntegral.integral_of_le t.coe_nonneg]
      rw [adaptedTimePrimitive_eq_integral K p ((huaPickrellReciprocalParticlePath i p).continuous.pow 2)]
    rw [he]
    exact fun t => (adaptedTimePrimitive_stronglyAdapted pathFiltration _ ha t).const_mul _
  · intro t
    change StronglyMeasurable[pathFiltration t] (fun p => huaPickrellReciprocalBracket i j t p)
    simp only [huaPickrellReciprocalBracket, h, ite_false]
    exact stronglyMeasurable_const

theorem continuous_huaPickrellReciprocalBracket (i j : ZeroIndex) (p : Path (LP (1/2))) :
    Continuous (fun t => huaPickrellReciprocalBracket i j t p) := by
  by_cases h : i = j
  · subst j
    simp only [huaPickrellReciprocalBracket, ite_true]
    have hc := (huaPickrellReciprocalParticlePath i p).continuous.pow 2
    exact ((intervalIntegral.continuous_primitive (μ := volume)
      (fun a b => (hc.comp continuous_real_toNNReal).intervalIntegrable a b) 0).comp
        NNReal.continuous_coe).const_mul _
  · simpa only [huaPickrellReciprocalBracket, h, ite_false] using
      (show Continuous (fun _ : Time => (0 : ℝ)) from continuous_const)

/-- The two local-martingale tests for the explicit canonical processes
suffice for the weak equation (70). Assumption 1.7 already gives the adapted
continuous representative, its drift integrals, and exact identification. -/
theorem huaPickrellReciprocalPreExcessWeakEquation_of_canonicalLocalTests (s : ℂ)
    (μ : PathLaw (LP (1/2))) (hAss : assumption17 μ)
    (hLocal : ∀ i, isLocalMartingale μ.toMeasure (relativeFiltration μ.toMeasure pathFiltration)
      (huaPickrellPreExcessResidual s i))
    (hComp : ∀ i j, isLocalMartingale μ.toMeasure (relativeFiltration μ.toMeasure pathFiltration)
      (fun t p => huaPickrellPreExcessResidual s i t p * huaPickrellPreExcessResidual s j t p -
        huaPickrellReciprocalBracket i j t p)) :
    huaPickrellReciprocalPreExcessWeakEquation s μ := by
  obtain ⟨J, hJa, hEq⟩ := exists_huaPickrellPreExcessResidualVersion s μ hAss
  apply huaPickrellReciprocalPreExcessWeakEquation_of_localTests s μ hAss J hJa
    (huaPickrellPreExcessDrift_ae_intervalIntegrable s μ hAss)
    (hEq.mono fun _ h i t => (h i t).2)
  · intro i
    exact hp_isLocalMartingale_congr (hLocal i) (hJa i) (fun p => (J i p).continuous)
      (hEq.mono fun _ h t => (h i t).1.symm)
  · intro i j
    exact hp_isLocalMartingale_congr (hComp i j)
      (((hJa i).mul (hJa j)).sub (MatrixBougerol.RelativeNullAugmentation.stronglyAdapted_mono μ.toMeasure pathFiltration _
        (stronglyAdapted_huaPickrellReciprocalBracket i j)))
      (fun p => ((J i p).continuous.mul (J j p).continuous).sub (continuous_huaPickrellReciprocalBracket i j p))
      (hEq.mono fun _ h t => by
        rw [(h i t).1, (h j t).1]
        rfl)

end GLNSpde
