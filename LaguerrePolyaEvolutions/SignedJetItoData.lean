module

public import LaguerrePolyaEvolutions.SignedStoppedItoData
public import LaguerrePolyaEvolutions.SignedCovariationSeries

/-! Bounded real Itô data for the signed first two zero-jets on the original
weak-solution filtration. The false coordinate is Γ and the true coordinate
is J = Γ²−Δ. -/

@[expose] public section

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped NNReal Interval Topology
namespace LaguerrePolyaEvolutions
open GLNSpde GLNSpde.Draft

private noncomputable def jetRestrictTwo (z w : ℂ) (B : C(ℂ × ℂ, ℂ)) : C(SpectralDisk z × SpectralDisk w, ℂ) :=
  B.comp ⟨fun p => (p.1.1, p.2.1), (continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)⟩

private noncomputable def jetCauchySecond (z w : ℂ) (l : ℕ) :
    C(SpectralDisk z × SpectralDisk w, ℂ) →L[ℝ] C(SpectralDisk z, ℂ) :=
  let L := cauchyDerivative w l
  let f : C(SpectralDisk z × SpectralDisk w, ℂ) →ₗ[ℝ] C(SpectralDisk z, ℂ) :=
    { toFun := fun B => (⟨L, L.continuous⟩ : C(C(SpectralDisk w, ℂ), ℂ)).comp B.curry
      map_add' := fun B C => by
        ext u
        exact L.map_add (B.curry u) (C.curry u)
      map_smul' := fun a B => by
        ext u
        exact L.map_smul a (B.curry u) }
  f.mkContinuous ‖L‖ (fun B => by
    apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
    intro u
    change ‖L (B.curry u)‖ ≤ ‖L‖ * ‖B‖
    apply (L.le_opNorm _).trans
    refine mul_le_mul_of_nonneg_left ((ContinuousMap.norm_le _ (norm_nonneg B)).2 ?_) (norm_nonneg _)
    exact fun v => B.norm_coe_le_norm (u, v))

/-- The iterated Cauchy contour functionals on two compact spectral disks. -/
private noncomputable def jetCauchyMixed (z w : ℂ) (k l : ℕ) :
    C(SpectralDisk z × SpectralDisk w, ℂ) →L[ℝ] ℂ :=
  (cauchyDerivative z k).comp (jetCauchySecond z w l)

private theorem jetCauchySecond_apply (z w : ℂ) (l : ℕ)
    (B : C(SpectralDisk z × SpectralDisk w, ℂ)) (u : SpectralDisk z) :
    jetCauchySecond z w l B u = cauchyDerivative w l (B.curry u) := rfl

/-- Taking a Cauchy coefficient in the second variable leaves an entire function
of the first variable. Continuity of the joint kernel gives a continuous path
of entire functions along the second contour. -/
private theorem jet_differentiable_iteratedDeriv_second (B : C(ℂ × ℂ, ℂ))
    (hB₁ : ∀ v, Differentiable ℂ (fun u => B (u, v)))
    (hB₂ : ∀ u, Differentiable ℂ (fun v => B (u, v))) (w : ℂ) (l : ℕ) :
    Differentiable ℂ (fun u => iteratedDeriv l (fun v => B (u, v)) w) := by
  let G (s : ℝ) : ℂ := (circleMap 0 1 s * Complex.I) * (1 / (circleMap 0 1 s) ^ (l + 1))
  have hG : Continuous G := by
    have hn (s : ℝ) : circleMap 0 1 s ≠ 0 := by
      intro h
      simpa [h] using norm_circleMap_zero 1 s
    exact ((continuous_circleMap 0 1).mul_const Complex.I).mul
      (continuous_const.div ((continuous_circleMap 0 1).pow _) (fun s => pow_ne_zero _ (hn s)))
  let H (s : ℝ) : Entire :=
    let hd := (hB₁ (circleMap w 1 s)).const_mul (G s)
    ⟨⟨fun u => G s * B (u, circleMap w 1 s), hd.continuous⟩, hd⟩
  have hH : Continuous H := by
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (hG.comp continuous_fst).mul (B.continuous.comp
      (continuous_snd.prodMk ((continuous_circleMap w 1).comp continuous_fst)))
  let p : Path Entire := ⟨fun s => H (s : ℝ), hH.comp NNReal.continuous_coe⟩
  let T : Time := (2 * Real.pi).toNNReal
  have hT : (T : ℝ) = 2 * Real.pi := Real.coe_toNNReal _ (by positivity)
  let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I / l.factorial
  have hc : c ≠ 0 := by simp [c, Nat.factorial_ne_zero]
  have hId (u : ℂ) : (entireTimeIntegral p T).1 u =
      c * iteratedDeriv l (fun v => B (u, v)) w := by
    have hC := (hB₂ u).diffContOnCl.circleIntegral_one_div_sub_center_pow_smul (c := w) zero_lt_one l
    change (∫ s in (0 : ℝ)..(T : ℝ), G (s.toNNReal : ℝ) * B (u, circleMap w 1 (s.toNNReal : ℝ))) =
      (2 * (Real.pi : ℂ) * Complex.I / l.factorial) • iteratedDeriv l (fun v => B (u, v)) w
    unfold circleIntegral at hC
    rw [hT, ← hC]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le (show (0 : ℝ) ≤ 2 * Real.pi by positivity)] at hs
    simp only [Real.coe_toNNReal s hs.1, G, deriv_circleMap, circleMap_sub_center,
      smul_eq_mul, mul_assoc]
  have hd := (entireTimeIntegral p T).2.const_mul c⁻¹
  convert hd using 1
  funext u
  change iteratedDeriv l (fun v => B (u, v)) w = c⁻¹ * (entireTimeIntegral p T).1 u
  rw [hId, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- The two contour functionals recover the mixed complex derivative of a
jointly continuous, separately entire kernel. -/
private theorem jetCauchyMixed_restrict (z w : ℂ) (k l : ℕ) (B : C(ℂ × ℂ, ℂ))
    (hB₁ : ∀ v, Differentiable ℂ (fun u => B (u, v)))
    (hB₂ : ∀ u, Differentiable ℂ (fun v => B (u, v))) :
    jetCauchyMixed z w k l (jetRestrictTwo z w B) =
      iteratedDeriv k (fun u => iteratedDeriv l (fun v => B (u, v)) w) z := by
  let h := jet_differentiable_iteratedDeriv_second B hB₁ hB₂ w l
  let f : Entire := ⟨⟨_, h.continuous⟩, h⟩
  have he : jetCauchySecond z w l (jetRestrictTwo z w B) = f.1.restrict (Metric.closedBall z 1) := by
    ext u
    let g : Entire := ⟨⟨_, (hB₂ u.1).continuous⟩, hB₂ u.1⟩
    rw [jetCauchySecond_apply]
    exact cauchyDerivative_restrict w l g
  change cauchyDerivative z k (jetCauchySecond z w l (jetRestrictTwo z w B)) = _
  rw [he]
  exact cauchyDerivative_restrict z k f


private lemma jet_iteratedDeriv_two (f : ℂ → ℂ) : iteratedDeriv 2 f = deriv₂ f := by
  rw [show 2 = 1+1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rfl

def signedJetOrder (i : Bool) : ℕ := if i then 2 else 1
def signedJetSign (i : Bool) : ℝ := if i then 1 else -1

def signedJetValue (g : E) (i : Bool) : ℝ := if i then signedSecondJet g else signedGamma g
def signedJetDrift (a b : ℝ) (g : E) (i : Bool) : ℝ :=
  if i then signedSecondJetDrift a b g else signedGammaDrift a b g

def signedMixedZeroJetDensity (g : E) (i j : Bool) : ℂ :=
  spectralZeroJet i (fun z => spectralZeroJet j (fun w => QHP g.1 z w))

def signedJetCovariance (g : E) (i j : Bool) : ℝ :=
  signedJetSign i*signedJetSign j*(signedMixedZeroJetDensity g i j).re

def signedJetResidual {Ω : Type} (a b : ℝ) (X : Ω → Path E) (i : Bool) : Process Ω ℝ :=
  if i then signedSecondJetResidual a b X else signedGammaResidual a b X

/-- The normalized real covariance entries are the exact Gaussian plus
particle-series coefficients of the HP zero-jet expansion. -/
theorem signedJetCovariance_eq_noiseSeries (g : E) (i j : Bool) :
    signedJetCovariance g i j = signedJetSign i*signedJetSign j*
      (spectralZeroJet i (signedGaussianNoise g)*spectralZeroJet j (signedGaussianNoise g) +
        ∑' k, signedNoiseJetCoeff g i k*signedNoiseJetCoeff g j k).re := by
  unfold signedJetCovariance signedMixedZeroJetDensity
  rw [QHP_mixed_zeroJet]

/-- Symmetry includes both off-diagonal jet brackets. -/
theorem signedJetCovariance_symm (g : E) (i j : Bool) :
    signedJetCovariance g i j = signedJetCovariance g j i := by
  simp only [signedJetCovariance_eq_noiseSeries]
  simp only [mul_comm]

theorem continuous_signedJetValue (i : Bool) : Continuous (fun g => signedJetValue g i) := by
  cases i
  · exact continuous_signedGamma
  · exact continuous_signedSecondJet

theorem continuous_signedJetDrift (a b : ℝ) (i : Bool) : Continuous (fun g => signedJetDrift a b g i) := by
  cases i
  · exact continuous_signedGammaDrift a b
  · exact continuous_signedSecondJetDrift a b

private theorem signedMixedZeroJetDensity_eq_cauchy (g : E) (i j : Bool) :
    signedMixedZeroJetDensity g i j = jetCauchyMixed 0 0 (signedJetOrder i) (signedJetOrder j)
      (jetRestrictTwo 0 0 ⟨fun p => QHP g.1 p.1 p.2,
        (continuous_covariationDensity_entire.comp (continuous_const.prodMk continuous_id)).const_mul 2⟩) := by
  rw [jetCauchyMixed_restrict]
  · cases i <;> cases j <;> simp only [signedMixedZeroJetDensity, signedJetOrder,
      spectralZeroJet, Bool.false_eq_true, ite_false, ite_true, iteratedDeriv_one, jet_iteratedDeriv_two] <;> rfl
  · intro w
    exact (differentiable_covariationDensity_left g.1 w).const_mul 2
  · intro z
    exact (differentiable_covariationDensity_right g.1 z).const_mul 2

theorem continuous_signedMixedZeroJetDensity (i j : Bool) :
    Continuous (fun g : E => signedMixedZeroJetDensity g i j) := by
  simp_rw [signedMixedZeroJetDensity_eq_cauchy]
  apply (jetCauchyMixed 0 0 (signedJetOrder i) (signedJetOrder j)).continuous.comp
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (continuous_covariationDensity_entire.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      ((continuous_subtype_val.comp continuous_snd.fst).prodMk
        (continuous_subtype_val.comp continuous_snd.snd)))).const_mul 2

/-- The first jet's quadratic-variation density is exactly `2δ`. -/
@[simp] theorem signedJetCovariance_false_false (g : E) :
    signedJetCovariance g false false = 2*signedDelta g := by
  simp only [signedJetCovariance, signedJetSign, Bool.false_eq_true, ite_false,
    signedMixedZeroJetDensity, spectralZeroJet, QHP_mixed_deriv_zero,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  norm_num

theorem continuous_signedJetCovariance (i j : Bool) :
    Continuous (fun g => signedJetCovariance g i j) :=
  continuous_const.mul (Complex.continuous_re.comp (continuous_signedMixedZeroJetDensity i j))

theorem continuous_signedSizeCovarianceCoefficient : Continuous signedSizeCovarianceCoefficient := by
  have hγ := Complex.continuous_ofReal.comp continuous_signedGamma
  change Continuous (fun g : E => 16*(signedGamma g : ℂ)^2*signedMixedZeroJetDensity g false false +
    4*(signedGamma g : ℂ)*(signedMixedZeroJetDensity g false true+signedMixedZeroJetDensity g true false)+
      signedMixedZeroJetDensity g true true)
  exact ((((hγ.pow 2).const_mul 16).mul (continuous_signedMixedZeroJetDensity false false)).add
    ((hγ.const_mul 4).mul ((continuous_signedMixedZeroJetDensity false true).add
      (continuous_signedMixedZeroJetDensity true false)))).add (continuous_signedMixedZeroJetDensity true true)

theorem continuous_signedSizeCovarianceCoefficient_re :
    Continuous (fun g => (signedSizeCovarianceCoefficient g).re) :=
  Complex.continuous_re.comp continuous_signedSizeCovarianceCoefficient

theorem signedJetResidual_eq {Ω : Type} (a b : ℝ) (X : Ω → Path E) (i : Bool) (t : Time) (ω : Ω) :
    signedJetResidual a b X i t ω = signedJetValue (X ω t) i-signedJetValue (X ω 0) i-
      timeIntegral (fun r => signedJetDrift a b (X ω r) i) t := by cases i <;> rfl

private theorem complexJetResidual {Ω : Type} (a b : ℝ) (X : Ω → Path E) (i : Bool) (t : Time) (ω : Ω) :
    iteratedDeriv (signedJetOrder i) (fun z => residual Subtype.val (signedDrift a b) X z t ω) 0 =
      (signedJetSign i : ℂ)*(signedJetResidual a b X i t ω : ℂ) := by
  cases i <;> simp [signedJetOrder, signedJetSign, signedJetResidual, iteratedDeriv_one,
    jet_iteratedDeriv_two, deriv_signedResidual_zero, deriv₂_signedResidual_zero]

private theorem mixedOrder_eq (g : E) (i j : Bool) :
    iteratedDeriv (signedJetOrder i) (fun z => iteratedDeriv (signedJetOrder j) (QHP g.1 z) 0) 0 =
      signedMixedZeroJetDensity g i j := by
  cases i <;> cases j <;> simp [signedJetOrder, signedMixedZeroJetDensity, spectralZeroJet,
    iteratedDeriv_one, jet_iteratedDeriv_two]

private theorem jetLocal_const_mul {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration Time m} {Y : Process Ω ℝ} (c : ℝ) (h : isLocalMartingale P F Y) :
    isLocalMartingale P F (fun t ω => c*Y t ω) := by
  obtain ⟨τ,hτ,hex,hm⟩ := h
  refine ⟨τ,hτ,hex,fun n => ?_⟩
  convert (hm n).smul c using 1
  funext t ω
  rfl

private theorem jetCovariance_primitive {Ω : Type} (X : Ω → Path E) (i j : Bool) (t : Time) (ω : Ω) :
    timeIntegral (fun r => signedJetCovariance (X ω r) i j) t =
      signedJetSign i*signedJetSign j*(timeIntegral (fun r => signedMixedZeroJetDensity (X ω r) i j) t).re := by
  have hc := (continuous_signedMixedZeroJetDensity i j).comp (X ω).continuous
  have hRe : (timeIntegral (fun r => signedMixedZeroJetDensity (X ω r) i j) t).re =
      timeIntegral (fun r => (signedMixedZeroJetDensity (X ω r) i j).re) t :=
    (Complex.reCLM.intervalIntegral_comp_comm
      ((hc.comp continuous_real_toNNReal).intervalIntegrable 0 (t : ℝ))).symm
  rw [hRe]
  simp only [signedJetCovariance, timeIntegral, intervalIntegral.integral_const_mul]

theorem signedJetResidual_isLocalMartingale {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {X : Ω → Path E} {a b : ℝ}
    (hX : WeakSolution Subtype.val (signedDrift a b) QHP P F X) (i : Bool) :
    isLocalMartingale (P : Measure Ω) F (signedJetResidual a b X i) := by
  cases i
  · exact signedGammaResidual_isLocalMartingale hX
  · exact signedSecondJetResidual_isLocalMartingale hX

/-- All four real jet compensated cross products follow from the given complex
bilinear mixed covariations, with the sign of the Γ coordinate normalized. -/
theorem signedJetCompensated_isLocalMartingale {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {X : Ω → Path E} {a b : ℝ}
    (hX : WeakSolution Subtype.val (signedDrift a b) QHP P F X) (i j : Bool) :
    isLocalMartingale (P : Measure Ω) F (fun t ω =>
      signedJetResidual a b X i t ω*signedJetResidual a b X j t ω-
        timeIntegral (fun r => signedJetCovariance (X ω r) i j) t) := by
  have h := (signedWeakSolution_isComplexLocalMartingale_mixedCovariation hX 0 0
    (signedJetOrder i) (signedJetOrder j)).1
  simp_rw [complexJetResidual, mixedOrder_eq] at h
  have hs := jetLocal_const_mul (signedJetSign i*signedJetSign j) h
  convert hs using 1
  funext t ω
  rw [jetCovariance_primitive]
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  cases i <;> cases j <;> simp [signedJetSign] <;> ring

private theorem jetObservation_adapted {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {X : Ω → Path E} {a b : ℝ}
    (hX : WeakSolution Subtype.val (signedDrift a b) QHP P F X)
    {Y : Type} [TopologicalSpace Y] [SecondCountableTopology Y] [PseudoMetrizableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {G : E → Y} (hG : Continuous G) :
    StronglyAdapted F (fun t ω => G (X ω t)) := by
  intro t
  have ha : Measurable[F t] (fun ω => X ω t) := by
    rw [BorelSpace.measurable_eq (α := E)]
    exact hX.2.2.1 t
  exact (hG.measurable.comp ha).stronglyMeasurable

private theorem jetIntegral_adapted {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {X : Ω → Path E} {a b : ℝ}
    (hX : WeakSolution Subtype.val (signedDrift a b) QHP P F X) {G : E → ℝ} (hG : Continuous G) :
    StronglyAdapted F (fun t ω => timeIntegral (fun r => G (X ω r)) t) := by
  intro t
  have ha (s : Time) : Measurable[F s] (fun ω => X ω s) := by
    rw [BorelSpace.measurable_eq (α := E)]
    exact hX.2.2.1 s
  have hp : @Measurable Ω (Path E) (F t) (pathFiltration t) X :=
    measurable_iff_comap_le.mpr (pathFiltration_comap_le F X ha t)
  exact ((pathFiltration_measurable_timeIntegral hG t).comp hp).stronglyMeasurable

private theorem jetIntegral_continuous {Ω : Type} (X : Ω → Path E) {G : E → ℝ}
    (hG : Continuous G) (ω : Ω) : Continuous (fun t => timeIntegral (fun r => G (X ω r)) t) :=
  (continuous_path_timeIntegral hG).comp (continuous_const.prodMk continuous_id)

private theorem jetResidual_adapted {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {X : Ω → Path E} {a b : ℝ}
    (hX : WeakSolution Subtype.val (signedDrift a b) QHP P F X) (i : Bool) :
    StronglyAdapted F (signedJetResidual a b X i) := by
  change ∀ t, StronglyMeasurable[F t] (fun ω => signedJetResidual a b X i t ω)
  simp_rw [signedJetResidual_eq]
  exact fun t => ((jetObservation_adapted hX (continuous_signedJetValue i) t).sub
    ((jetObservation_adapted hX (continuous_signedJetValue i) 0).mono (F.mono bot_le))).sub
      (jetIntegral_adapted hX (continuous_signedJetDrift a b i) t)

private theorem jetResidual_continuous {Ω : Type} (a b : ℝ) (X : Ω → Path E) (i : Bool) (ω : Ω) :
    Continuous (fun t => signedJetResidual a b X i t ω) := by
  cases i
  · exact continuous_signedGammaResidual a b X ω
  · exact continuous_signedSecondJetResidual a b X ω

def signedJetStoppedState {Ω : Type} (X : Ω → Path E) (n : ℕ) : Process Ω (Bool → ℝ) :=
  fun t ω i => signedJetValue (signedStoppedEvaluationPath X n ω t) i

def signedJetStoppedDrift {Ω : Type} (a b : ℝ) (X : Ω → Path E) (n : ℕ) (i : Bool) : Process Ω ℝ :=
  signedStoppedDensity X n (fun g => signedJetDrift a b g i)

def signedJetStoppedCovariance {Ω : Type} (X : Ω → Path E) (n : ℕ) (i j : Bool) : Process Ω ℝ :=
  signedStoppedDensity X n (fun g => signedJetCovariance g i j)

private theorem jet_stopped_finite_apply {Ω A : Type} (Y : Process Ω A) (ρ : Ω → Time) (t : Time) (ω : Ω) :
    stoppedProcess Y (fun p => (ρ p : WithTop Time)) t ω = Y (min t (ρ ω)) ω := by
  simp only [stoppedProcess, ← WithTop.coe_min, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]

theorem signedJetStoppedResidual_eq {Ω : Type} (a b : ℝ) (X : Ω → Path E) (n : ℕ) (i : Bool) :
    coordinateResidual (signedJetStoppedState X n) (signedJetStoppedDrift a b X n) i =
      stoppedProcess (signedJetResidual a b X i) (fun ω => (signedEvaluationExit X n ω : WithTop Time)) := by
  funext t ω
  rw [jet_stopped_finite_apply, signedJetResidual_eq]
  by_cases h : 0 < signedEvaluationExit X n ω
  · simp only [coordinateResidual, signedJetStoppedState, signedJetStoppedDrift,
      primitive_signedStoppedDensity, signedStoppedEvaluationPath_apply_of_pos X n ω _ h]
    rw [min_eq_left (show (0 : Time) ≤ signedEvaluationExit X n ω from bot_le)]
  · have h0 : signedEvaluationExit X n ω = 0 := eq_zero_of_nonpos (le_of_not_gt h)
    simp [coordinateResidual, signedJetStoppedState, signedJetStoppedDrift, primitive_signedStoppedDensity,
      signedStoppedEvaluationPath_apply_of_not_pos X n ω _ h, h0, timeIntegral]

theorem signedJetStoppedCovariance_primitive {Ω : Type} (X : Ω → Path E) (n : ℕ) (i j : Bool) :
    primitive (signedJetStoppedCovariance X n i j) = stoppedProcess
      (fun t ω => timeIntegral (fun r => signedJetCovariance (X ω r) i j) t)
      (fun ω => (signedEvaluationExit X n ω : WithTop Time)) := by
  funext t ω
  rw [signedJetStoppedCovariance, primitive_signedStoppedDensity, jet_stopped_finite_apply]

theorem signedJetStoppedCompensated_eq {Ω : Type} (a b : ℝ) (X : Ω → Path E) (n : ℕ) (i j : Bool) :
    (fun t => coordinateResidual (signedJetStoppedState X n) (signedJetStoppedDrift a b X n) i t *
      coordinateResidual (signedJetStoppedState X n) (signedJetStoppedDrift a b X n) j t -
        primitive (signedJetStoppedCovariance X n i j) t) = stoppedProcess
      (fun t ω => signedJetResidual a b X i t ω*signedJetResidual a b X j t ω-
        timeIntegral (fun r => signedJetCovariance (X ω r) i j) t)
      (fun ω => (signedEvaluationExit X n ω : WithTop Time)) := by
  simp_rw [signedJetStoppedResidual_eq, signedJetStoppedCovariance_primitive]
  rfl

private theorem jetStoppedState_adapted {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {X : Ω → Path E} {a b : ℝ}
    (hX : WeakSolution Subtype.val (signedDrift a b) QHP P F X) (n : ℕ) :
    StronglyAdapted F (signedJetStoppedState X n) := by
  let H (g : E) (i : Bool) := signedJetValue g i
  have hH : Continuous H := continuous_pi continuous_signedJetValue
  have hs := (jetObservation_adapted hX hH).stoppedProcess
    (fun ω => hH.comp (X ω).continuous) (isStoppingTime_signedEvaluationExit hX n)
  intro t
  have he : signedJetStoppedState X n t = fun ω => if 0 < signedEvaluationExit X n ω then
      stoppedProcess (fun r p => H (X p r)) (fun p => (signedEvaluationExit X n p : WithTop Time)) t ω
      else H signedOneState := by
    funext ω i
    by_cases h : 0 < signedEvaluationExit X n ω
    · simp only [ite_eq_left h, jet_stopped_finite_apply, signedJetStoppedState,
        signedStoppedEvaluationPath_apply_of_pos X n ω t h, H]
    · simp only [ite_eq_right h, signedJetStoppedState,
        signedStoppedEvaluationPath_apply_of_not_pos X n ω t h, H]
  rw [he]
  have hAt : MeasurableSet[F t] {ω | 0 < signedEvaluationExit X n ω} :=
    F.mono bot_le _ (signedEvaluationExit_pos_measurable hX n)
  let : MeasurableSpace Ω := F t
  exact (Measurable.ite hAt (hs t).measurable measurable_const).stronglyMeasurable

private theorem jetStoppedDensity_bounded {Ω I : Type} [Fintype I]
    (X : Ω → Path E) (n : ℕ) (G : I → E → ℝ) (hG : ∀ i, Continuous (G i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i t ω, ‖signedStoppedDensity X n (G i) t ω‖ ≤ C := by
  have hC : Continuous (fun g => fun i => G i g) := continuous_pi hG
  obtain ⟨B, hB⟩ := (isCompact_signedSizeSublevel n).exists_bound_of_continuousOn hC.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun i t ω => ?_⟩
  rw [signedStoppedDensity_apply]
  split_ifs with h
  · exact (norm_le_pi_norm (fun j => G j (X ω t)) i).trans
      ((hB _ (signedEvaluation_memSublevel X n ω h.1 h.2)).trans (le_max_left _ _))
  · simpa only [norm_zero] using le_max_right B 0

/-- The common canonical-size exit supplies bounded real Itô data for Γ and
J, including every compensated cross bracket on the original filtration. -/
theorem signedJetStopped_boundedItoData {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {X : Ω → Path E} {a b : ℝ}
    (hX : WeakSolution Subtype.val (signedDrift a b) QHP P F X) (n : ℕ) :
    ∃ K : Set (Bool → ℝ), IsCompact K ∧ Convex ℝ K ∧
      BoundedItoData (P : Measure Ω) F (signedJetStoppedState X n)
        (signedJetStoppedDrift a b X n) (signedJetStoppedCovariance X n) K := by
  let H (g : E) (i : Bool) := signedJetValue g i
  have hH : Continuous H := continuous_pi continuous_signedJetValue
  obtain ⟨C, hC⟩ := (isCompact_signedSizeSublevel n).exists_bound_of_continuousOn hH.continuousOn
  let B := max C 0
  have hstate (t : Time) (ω : Ω) : ‖signedJetStoppedState X n t ω‖ ≤ B :=
    (hC _ (signedStoppedEvaluationPath_mem_sublevel X n ω t)).trans (le_max_left _ _)
  let d (i : Bool) (g : E) := signedJetDrift a b g i
  let c (p : Bool × Bool) (g : E) := signedJetCovariance g p.1 p.2
  obtain ⟨D, hD, hd⟩ := jetStoppedDensity_bounded X n d
    (fun i => continuous_signedJetDrift a b i)
  obtain ⟨Cq, hCq, hc⟩ := jetStoppedDensity_bounded X n c
    (fun p => continuous_signedJetCovariance p.1 p.2)
  have hcoord (i : Bool) (t : Time) (ω : Ω) : ‖signedJetStoppedState X n t ω i‖ ≤ B :=
    (norm_le_pi_norm _ i).trans (hstate t ω)
  have hres (i : Bool) (t : Time) (ω : Ω) :
      ‖coordinateResidual (signedJetStoppedState X n) (signedJetStoppedDrift a b X n) i t ω‖ ≤
        B+B+D*n := by
    unfold coordinateResidual
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add (hcoord i t ω) (hcoord i 0 ω)))
      (norm_primitive_signedStoppedDensity_le X n (d i) hD (hd i) t ω))
  have hprim (i j : Bool) (t : Time) (ω : Ω) :
      ‖primitive (signedJetStoppedCovariance X n i j) t ω‖ ≤ Cq*n :=
    norm_primitive_signedStoppedDensity_le X n (c (i,j)) hCq (hc (i,j)) t ω
  have hM : 0 ≤ B+B+D*n := by positivity
  refine ⟨Metric.closedBall 0 B, isCompact_closedBall _ _, convex_closedBall _ _, ?_⟩
  refine ⟨jetStoppedState_adapted hX n,
    (fun ω => hH.comp (signedStoppedEvaluationPath X n ω).continuous),
    (fun t ω => by simpa only [Metric.mem_closedBall, dist_zero_right] using hstate t ω),
    (fun i => signedStoppedDensity_progressive hX n (continuous_signedJetDrift a b i)),
    (fun i j => signedStoppedDensity_progressive hX n (continuous_signedJetCovariance i j)),
    ⟨D, hd⟩, ⟨Cq, fun i j => hc (i,j)⟩,
    ⟨B+B+D*n, hres⟩, ⟨Cq*n, hprim⟩, ?_, ?_⟩
  · intro i
    rw [signedJetStoppedResidual_eq]
    apply GLNSpde.martingale_stoppedLocal_of_uniformBound
      (jetResidual_adapted hX i) (jetResidual_continuous a b X i)
      (signedJetResidual_isLocalMartingale hX i) (isStoppingTime_signedEvaluationExit hX n)
      (B+B+D*n)
    intro ω t ht
    have hh := hres i t ω
    rw [signedJetStoppedResidual_eq, jet_stopped_finite_apply, min_eq_left (WithTop.coe_le_coe.mp ht)] at hh
    exact hh
  · intro i j
    rw [signedJetStoppedCompensated_eq]
    have ha : StronglyAdapted F (fun t ω => signedJetResidual a b X i t ω*
        signedJetResidual a b X j t ω-timeIntegral (fun r => signedJetCovariance (X ω r) i j) t) :=
      fun t => ((jetResidual_adapted hX i t).mul (jetResidual_adapted hX j t)).sub
        (jetIntegral_adapted hX (continuous_signedJetCovariance i j) t)
    have hcont (ω : Ω) : Continuous (fun t => signedJetResidual a b X i t ω*
        signedJetResidual a b X j t ω-timeIntegral (fun r => signedJetCovariance (X ω r) i j) t) :=
      ((jetResidual_continuous a b X i ω).mul (jetResidual_continuous a b X j ω)).sub
        (jetIntegral_continuous X (continuous_signedJetCovariance i j) ω)
    apply GLNSpde.martingale_stoppedLocal_of_uniformBound ha hcont
      (signedJetCompensated_isLocalMartingale hX i j) (isStoppingTime_signedEvaluationExit hX n)
      ((B+B+D*n)*(B+B+D*n)+Cq*n)
    intro ω t ht
    have hh : ‖coordinateResidual (signedJetStoppedState X n) (signedJetStoppedDrift a b X n) i t ω*
        coordinateResidual (signedJetStoppedState X n) (signedJetStoppedDrift a b X n) j t ω-
          primitive (signedJetStoppedCovariance X n i j) t ω‖ ≤
        (B+B+D*n)*(B+B+D*n)+Cq*n :=
      (norm_sub_le _ _).trans (add_le_add
        ((norm_mul_le _ _).trans (mul_le_mul (hres i t ω) (hres j t ω) (norm_nonneg _) hM))
        (hprim i j t ω))
    change ‖(fun t => coordinateResidual (signedJetStoppedState X n)
      (signedJetStoppedDrift a b X n) i t * coordinateResidual (signedJetStoppedState X n)
      (signedJetStoppedDrift a b X n) j t - primitive (signedJetStoppedCovariance X n i j) t) t ω‖ ≤ _ at hh
    rw [signedJetStoppedCompensated_eq, jet_stopped_finite_apply, min_eq_left (WithTop.coe_le_coe.mp ht)] at hh
    exact hh

end LaguerrePolyaEvolutions
