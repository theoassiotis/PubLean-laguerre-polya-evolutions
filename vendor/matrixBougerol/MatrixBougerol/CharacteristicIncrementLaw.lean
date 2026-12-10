module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! Probability bridges from restricted-event characteristic integrals to a
genuine Gaussian law and independence. The spectral martingale step is kept
explicit; Gaussianity and independence are conclusions, not hypotheses. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace MatrixBougerol.CharacteristicIncrementLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Characteristic integrals determine the actual centered Gaussian law. -/
theorem hasLaw_gaussianReal_of_characteristic (X : Ω → ℝ) (hX : Measurable X) (v : ℝ≥0)
    (hc : ∀ θ : ℝ, (∫ ω, Complex.exp ((θ * X ω : ℝ) * Complex.I) ∂P) =
      Complex.exp (-((v : ℝ) * θ ^ 2 / 2 : ℝ))) :
    HasLaw X (gaussianReal 0 v) P := by
  refine ⟨hX.aemeasurable, Measure.ext_of_charFun (funext fun θ => ?_)⟩
  rw [charFun_apply_real, integral_map hX.aemeasurable (by fun_prop)]
  simp_rw [← Complex.ofReal_mul]
  rw [hc, charFun_gaussianReal]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub,
    Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]

/-- Restricted-event characteristic integrals identify the entire restricted
pushforward measure, including events of probability zero. -/
theorem map_restrict_eq_smul_gaussianReal (X : Ω → ℝ) (hX : Measurable X) (v : ℝ≥0)
    (A : Set Ω)
    (hc : ∀ θ : ℝ, (∫ ω in A, Complex.exp ((θ * X ω : ℝ) * Complex.I) ∂P) =
      (P.real A : ℂ) * Complex.exp (-((v : ℝ) * θ ^ 2 / 2 : ℝ))) :
    (P.restrict A).map X = P A • gaussianReal 0 v := by
  let : IsFiniteMeasure (P A • gaussianReal 0 v) :=
    (gaussianReal 0 v).smul_finite (measure_ne_top P A)
  apply Measure.ext_of_charFun
  funext θ
  rw [charFun_apply_real, integral_map hX.aemeasurable (by fun_prop)]
  simp_rw [← Complex.ofReal_mul]
  rw [hc, charFun_apply_real, integral_smul_measure]
  rw [← charFun_apply_real, charFun_gaussianReal]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, Complex.real_smul,
    Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_ofNat, measureReal_def]

/-- Eventwise characteristic integrals give both a centered Gaussian law and
independence of the random variable from the specified past sigma algebra. -/
theorem gaussianLaw_and_indep_of_event_characteristic
    (m : MeasurableSpace Ω) (hm : m ≤ mΩ) (X : Ω → ℝ)
    (hX : @Measurable Ω ℝ mΩ inferInstance X) (v : ℝ≥0)
    (hc : ∀ A, MeasurableSet[m] A → ∀ θ : ℝ,
      (∫ ω in A, Complex.exp ((θ * X ω : ℝ) * Complex.I) ∂P) =
        (P.real A : ℂ) * Complex.exp (-((v : ℝ) * θ ^ 2 / 2 : ℝ))) :
    HasLaw X (gaussianReal 0 v) P ∧ Indep (MeasurableSpace.comap X inferInstance) m P := by
  have hlaw : HasLaw X (gaussianReal 0 v) P :=
    hasLaw_gaussianReal_of_characteristic (P := P) X hX v (fun θ => by
      simpa only [Measure.restrict_univ, measureReal_def, measure_univ, ENNReal.toReal_one,
        Complex.ofReal_one, one_mul]
        using hc univ MeasurableSet.univ θ)
  refine ⟨hlaw, (indep_iff_forall_indepSet P).mpr ?_⟩
  intro C A hC hA
  obtain ⟨D, hD, rfl⟩ := hC
  apply (indepSet_iff_measure_inter_eq_mul (hX hD) (hm A hA) P).mpr
  have he := congrArg (fun μ : Measure ℝ => μ D)
    (map_restrict_eq_smul_gaussianReal X hX v A (hc A hA))
  rw [Measure.map_apply hX hD, Measure.restrict_apply (hX hD), Measure.smul_apply] at he
  have hd := congrArg (fun μ : Measure ℝ => μ D) hlaw.map_eq
  rw [Measure.map_apply hX hD] at hd
  simpa only [smul_eq_mul, hd, mul_comm] using he

/-- The actual complex exponential process whose martingale property implies
Gaussian increments of variance rate `q`. -/
noncomputable def spectralProcess (q : ℝ≥0) (θ : ℝ) (U : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℂ :=
  Complex.exp (((θ ^ 2 * (q : ℝ) * (t : ℝ) / 2 : ℝ) : ℂ) +
    ((θ * U t ω : ℝ) : ℂ) * Complex.I)

lemma integrable_character (X : Ω → ℝ) (hX : StronglyMeasurable X) (θ : ℝ) :
    Integrable (fun ω => Complex.exp (((θ * X ω : ℝ) : ℂ) * Complex.I)) P := by
  have hc : Continuous (fun x : ℝ => Complex.exp (((θ * x : ℝ) : ℂ) * Complex.I)) := by
    fun_prop
  exact Integrable.of_bound (hc.comp_stronglyMeasurable hX).aestronglyMeasurable 1
    (Eventually.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le)

/-- A true spectral martingale gives the conditional characteristic function
of an increment. No law or independence conclusion is supplied as an input. -/
theorem condExp_increment_characteristic
    (ℱ : Filtration ℝ≥0 mΩ) (U : ℝ≥0 → Ω → ℝ) (hUa : StronglyAdapted ℱ U)
    (q : ℝ≥0) (θ : ℝ) (hM : Martingale (spectralProcess q θ U) ℱ P)
    {s t : ℝ≥0} (hst : s ≤ t) :
    P[fun ω => Complex.exp (((θ * (U t ω - U s ω) : ℝ) : ℂ) * Complex.I) | ℱ s] =ᵐ[P]
      fun _ => Complex.exp (-(((q * (t-s) : ℝ≥0) : ℝ) * θ ^ 2 / 2 : ℝ)) := by
  let F : Ω → ℂ := fun ω => Complex.exp
    (-((θ ^ 2 * (q : ℝ) * (t : ℝ) / 2 : ℝ) : ℂ) -
      ((θ * U s ω : ℝ) : ℂ) * Complex.I)
  have hFa : StronglyMeasurable[ℱ s] F := by
    have hc : Continuous (fun x : ℝ => Complex.exp
        (-((θ ^ 2 * (q : ℝ) * (t : ℝ) / 2 : ℝ) : ℂ) -
          ((θ * x : ℝ) : ℂ) * Complex.I)) := by fun_prop
    exact hc.comp_stronglyMeasurable (hUa s)
  have he (ω : Ω) : F ω * spectralProcess q θ U t ω =
      Complex.exp (((θ * (U t ω - U s ω) : ℝ) : ℂ) * Complex.I) := by
    dsimp only [F, spectralProcess]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hX : Integrable (fun ω => Complex.exp
      (((θ * (U t ω - U s ω) : ℝ) : ℂ) * Complex.I)) P := by
    exact integrable_character _ (((hUa t).mono (ℱ.le t)).sub ((hUa s).mono (ℱ.le s))) θ
  have hprod : Integrable (fun ω => F ω * spectralProcess q θ U t ω) P :=
    hX.congr (Eventually.of_forall fun ω => (he ω).symm)
  have hp := condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ)
    hFa hprod (hM.integrable t)
  have hg : (fun ω => F ω * spectralProcess q θ U s ω) =
      fun _ => Complex.exp (-(((q * (t-s) : ℝ≥0) : ℝ) * θ ^ 2 / 2 : ℝ)) := by
    funext ω
    dsimp only [F, spectralProcess]
    rw [← Complex.exp_add]
    congr 1
    rw [NNReal.coe_mul, NNReal.coe_sub hst]
    push_cast
    ring
  have hc := condExp_congr_ae (m := ℱ s) (μ := P) (Eventually.of_forall he)
  filter_upwards [hp, hM.condExp_ae_eq hst, hc] with ω hpω hmω hcω
  change _ = F ω * P[spectralProcess q θ U t | ℱ s] ω at hpω
  rw [hmω] at hpω
  exact hcω.symm.trans (hpω.trans (congrFun hg ω))

/-- The conditional characteristic formula implies its literal eventwise
integral form, on every past event. -/
theorem event_increment_characteristic
    (ℱ : Filtration ℝ≥0 mΩ) (U : ℝ≥0 → Ω → ℝ) (hUa : StronglyAdapted ℱ U)
    (q : ℝ≥0) (θ : ℝ) (hM : Martingale (spectralProcess q θ U) ℱ P)
    {s t : ℝ≥0} (hst : s ≤ t) (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    (∫ ω in A, Complex.exp (((θ * (U t ω - U s ω) : ℝ) : ℂ) * Complex.I) ∂P) =
      (P.real A : ℂ) * Complex.exp (-(((q * (t-s) : ℝ≥0) : ℝ) * θ ^ 2 / 2 : ℝ)) := by
  have hc := condExp_increment_characteristic ℱ U hUa q θ hM hst
  have hX : Integrable (fun ω => Complex.exp
      (((θ * (U t ω - U s ω) : ℝ) : ℂ) * Complex.I)) P := by
    exact integrable_character _ (((hUa t).mono (ℱ.le t)).sub ((hUa s).mono (ℱ.le s))) θ
  rw [← setIntegral_condExp (ℱ.le s) hX hA]
  rw [setIntegral_congr_ae (ℱ.le s A hA) (hc.mono fun _ h _ => h), integral_const]
  simp only [Measure.restrict_apply_univ, measureReal_def, Complex.real_smul]

/-- All actual spectral martingales give the Gaussian increment law and
independence from the full specified past sigma algebra. -/
theorem gaussianLaw_and_indep_of_spectral_martingales
    (ℱ : Filtration ℝ≥0 mΩ) (U : ℝ≥0 → Ω → ℝ) (hUa : StronglyAdapted ℱ U)
    (q : ℝ≥0) (hM : ∀ θ : ℝ, Martingale (spectralProcess q θ U) ℱ P)
    {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (fun ω => U t ω - U s ω) (gaussianReal 0 (q * (t-s))) P ∧
      Indep (MeasurableSpace.comap (fun ω => U t ω - U s ω) inferInstance) (ℱ s) P := by
  apply gaussianLaw_and_indep_of_event_characteristic (ℱ s) (ℱ.le s)
    (fun ω => U t ω - U s ω)
    (((hUa t).mono (ℱ.le t)).measurable.sub ((hUa s).mono (ℱ.le s)).measurable)
    (q * (t-s))
  intro A hA θ
  exact event_increment_characteristic ℱ U hUa q θ (hM θ) hst A hA

omit [IsProbabilityMeasure P] in
/-- Continuous real-linear images preserve the actual martingale property. -/
lemma martingale_continuousLinearMap
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (ℱ : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → E) (hM : Martingale M ℱ P)
    (L : E →L[ℝ] F) : Martingale (fun t ω => L (M t ω)) ℱ P := by
  refine ⟨fun t => L.cont.comp_stronglyMeasurable (hM.stronglyAdapted t), ?_⟩
  intro s t hst
  have hc := ContinuousLinearMap.comp_condExp_comm (m := ℱ s) (hM.integrable t) L
  filter_upwards [hc, hM.condExp_ae_eq hst] with ω hcω hmω
  exact hcω.symm.trans (congrArg L hmω)

omit [IsProbabilityMeasure P] in
/-- The two actual real trigonometric martingales produced by Itô calculus
give the complex spectral martingale at that frequency. -/
theorem spectral_martingale_of_trig
    (ℱ : Filtration ℝ≥0 mΩ) (U : ℝ≥0 → Ω → ℝ) (hUa : StronglyAdapted ℱ U)
    (q : ℝ≥0) (θ : ℝ)
    (hc : Martingale (fun (t : ℝ≥0) ω => Real.exp (θ ^ 2 * (q : ℝ) * (t : ℝ) / 2) *
      Real.cos (θ * U t ω)) ℱ P)
    (hs : Martingale (fun (t : ℝ≥0) ω => Real.exp (θ ^ 2 * (q : ℝ) * (t : ℝ) / 2) *
      Real.sin (θ * U t ω)) ℱ P) :
    Martingale (spectralProcess q θ U) ℱ P := by
  have hmc := martingale_continuousLinearMap ℱ _ hc Complex.ofRealCLM
  have hms := martingale_continuousLinearMap ℱ _ hs
    (((ContinuousLinearMap.mul ℝ ℂ) Complex.I).comp Complex.ofRealCLM)
  apply (hmc.add hms).congr
  · intro t
    have hcont : Continuous (fun x : ℝ => Complex.exp
        (((θ ^ 2 * (q : ℝ) * (t : ℝ) / 2 : ℝ) : ℂ) +
          ((θ * x : ℝ) : ℂ) * Complex.I)) := by fun_prop
    exact hcont.comp_stronglyMeasurable (hUa t)
  · intro t
    apply Eventually.of_forall
    intro ω
    change ((Real.exp (θ ^ 2 * (q : ℝ) * (t : ℝ) / 2) * Real.cos (θ * U t ω) : ℝ) : ℂ) +
      Complex.I * ((Real.exp (θ ^ 2 * (q : ℝ) * (t : ℝ) / 2) * Real.sin (θ * U t ω) : ℝ) : ℂ) = _
    rw [spectralProcess, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_ofReal_mul_I]
    push_cast
    ring

/-- Direct real-trigonometric interface to the increment Gaussian law and
past independence; the actual martingales are the sole spectral input. -/
theorem gaussianLaw_and_indep_of_trig_martingales
    (ℱ : Filtration ℝ≥0 mΩ) (U : ℝ≥0 → Ω → ℝ) (hUa : StronglyAdapted ℱ U)
    (q : ℝ≥0)
    (hc : ∀ θ : ℝ, Martingale (fun (t : ℝ≥0) ω => Real.exp (θ ^ 2 * (q : ℝ) * (t : ℝ) / 2) *
      Real.cos (θ * U t ω)) ℱ P)
    (hs : ∀ θ : ℝ, Martingale (fun (t : ℝ≥0) ω => Real.exp (θ ^ 2 * (q : ℝ) * (t : ℝ) / 2) *
      Real.sin (θ * U t ω)) ℱ P)
    {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (fun ω => U t ω - U s ω) (gaussianReal 0 (q * (t-s))) P ∧
      Indep (MeasurableSpace.comap (fun ω => U t ω - U s ω) inferInstance) (ℱ s) P :=
  gaussianLaw_and_indep_of_spectral_martingales ℱ U hUa q
    (fun θ => spectral_martingale_of_trig ℱ U hUa q θ (hc θ) (hs θ)) hst

/-- Restricted-event law in the precise form used by finite-measure
Cramér–Wold to recover the joint vector increment law. -/
theorem map_restrict_increment_of_spectral_martingales
    (ℱ : Filtration ℝ≥0 mΩ) (U : ℝ≥0 → Ω → ℝ) (hUa : StronglyAdapted ℱ U)
    (q : ℝ≥0) (hM : ∀ θ : ℝ, Martingale (spectralProcess q θ U) ℱ P)
    {s t : ℝ≥0} (hst : s ≤ t) (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    (P.restrict A).map (fun ω => U t ω - U s ω) = P A • gaussianReal 0 (q * (t-s)) :=
  map_restrict_eq_smul_gaussianReal _
    (((hUa t).mono (ℱ.le t)).measurable.sub ((hUa s).mono (ℱ.le s)).measurable)
    (q * (t-s)) A (fun θ => event_increment_characteristic ℱ U hUa q θ (hM θ) hst A hA)

/-- The restricted-event Gaussian law directly from the actual real
trigonometric martingales, for every measurable past event. -/
theorem map_restrict_increment_of_trig_martingales
    (ℱ : Filtration ℝ≥0 mΩ) (U : ℝ≥0 → Ω → ℝ) (hUa : StronglyAdapted ℱ U)
    (q : ℝ≥0)
    (hc : ∀ θ : ℝ, Martingale (fun (t : ℝ≥0) ω => Real.exp (θ ^ 2 * (q : ℝ) * (t : ℝ) / 2) *
      Real.cos (θ * U t ω)) ℱ P)
    (hs : ∀ θ : ℝ, Martingale (fun (t : ℝ≥0) ω => Real.exp (θ ^ 2 * (q : ℝ) * (t : ℝ) / 2) *
      Real.sin (θ * U t ω)) ℱ P)
    {s t : ℝ≥0} (hst : s ≤ t) (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    (P.restrict A).map (fun ω => U t ω - U s ω) = P A • gaussianReal 0 (q * (t-s)) :=
  map_restrict_increment_of_spectral_martingales ℱ U hUa q
    (fun θ => spectral_martingale_of_trig ℱ U hUa q θ (hc θ) (hs θ)) hst A hA

end MatrixBougerol.CharacteristicIncrementLaw
