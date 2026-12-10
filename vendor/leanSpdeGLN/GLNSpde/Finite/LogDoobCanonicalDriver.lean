module

public import GLNSpde.Finite.StrictPhysicalGlobal
public import GLNSpde.Finite.LogSDEExponentiation
public import GLNSpde.Stochastic.VectorBrownianCharacteristic
public import LaguerreEvolution.Internal.AdaptedTimePrimitive

/-! The actual canonical logarithmic residual on the global Doob path law.
Its finite-horizon spectral identity is an explicit intermediate input. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open InterlacingDiffusions.Stochastic LaguerreGeneral.Internal
open scoped BigOperators NNReal ENNReal

namespace GLNSpde
open Draft
variable {n : ℕ}

/-- The ambient logarithmic drift is Borel, including its totalized values
at coinciding coordinates. -/
theorem measurable_glLogParticleDrift (θ : ℝ) (i : Fin n) :
    Measurable (fun z : Fin n → ℝ => glLogParticleDrift θ z i) := by
  unfold glLogParticleDrift
  fun_prop

/-- Ambient canonical log residual, defined measurably on every continuous
row path by the adapted time primitive. -/
def canonicalLogDriver (θ : ℝ) (t : Time) (p : LogRowPath n) (i : Fin n) : ℝ :=
  p t i - p 0 i - adaptedTimePrimitive
    (fun r (p : LogRowPath n) => glLogParticleDrift θ (p r) i) t p

theorem canonicalLogDriver_adapted (θ : ℝ) :
    StronglyAdapted (logRowPathNaturalFiltration n) (canonicalLogDriver θ) := by
  intro t
  let F := logRowPathNaturalFiltration n
  have hd (i : Fin n) : StronglyAdapted F
      (fun r (p : LogRowPath n) => glLogParticleDrift θ (p r) i) := fun r =>
    ((measurable_glLogParticleDrift θ i).comp (logRowPathNaturalFiltration_adapted r).measurable).stronglyMeasurable
  have hi (i : Fin n) : StronglyMeasurable[F t] (fun p => canonicalLogDriver θ t p i) :=
    (((continuous_apply i).comp_stronglyMeasurable (logRowPathNaturalFiltration_adapted t)).sub
      ((continuous_apply i).comp_stronglyMeasurable
        ((logRowPathNaturalFiltration_adapted 0).mono (F.mono bot_le)))).sub
      (adaptedTimePrimitive_stronglyAdapted F _ (hd i) t)
  let : MeasurableSpace (LogRowPath n) := F t
  exact (Measurable.of_eval fun i => (hi i).measurable).stronglyMeasurable

@[simp] theorem canonicalLogDriver_zero (θ : ℝ) (p : LogRowPath n) :
    canonicalLogDriver θ 0 p = 0 := by
  funext i
  simp [canonicalLogDriver, adaptedTimePrimitive_zero]

/-- The spectral test evaluated at the actual canonical residual. -/
def canonicalLogSpectralTest (θ : ℝ) (ξ : Fin n → ℝ) (g : ℝ → ℝ)
    (t : Time) (p : LogRowPath n) : ℝ :=
  Real.exp ((∑ i, ξ i ^ 2) * (t : ℝ) / 2) * g (∑ i, ξ i * canonicalLogDriver θ t p i)

theorem canonicalLogSpectralTest_adapted (θ : ℝ) (ξ : Fin n → ℝ) {g : ℝ → ℝ}
    (hg : Measurable g) (t : Time) :
    Measurable[logRowPathNaturalFiltration n t] (canonicalLogSpectralTest θ ξ g t) :=
  measurable_const.mul (hg.comp (Finset.measurable_sum Finset.univ fun i _ =>
    measurable_const.mul ((measurable_pi_apply i).comp (canonicalLogDriver_adapted θ t).measurable)))

/-- Exact finite-horizon spectral identities to be produced by the local
Doob Itô calculation. Both time evaluations use the same horizon law. -/
def canonicalLogSpectralFiniteIdentity (θ : ℝ) (x : StrictY n) : Prop :=
  ∀ (ξ : Fin n → ℝ) (g : ℝ → ℝ), (g = Real.cos ∨ g = Real.sin) →
    ∀ s T : Time, s ≤ T → ∀ A : Set (ConstructedLogBrownianSpace n),
      MeasurableSet[constructedLogBrownianFiltration n s] A →
        (∫ ω in A, canonicalLogSpectralTest θ ξ g s
          (constructedIndependentLogBrownianPath θ x.val ω) ∂constructedLogDoobMeasure θ x T) =
        ∫ ω in A, canonicalLogSpectralTest θ ξ g T
          (constructedIndependentLogBrownianPath θ x.val ω) ∂constructedLogDoobMeasure θ x T

/-- Real integrals of natural-past measurable functionals pass from the
actual global law to the original changed Brownian realization. -/
theorem globalLogDoobLaw_integral (θ : ℝ) (x : StrictY n) (T : Time)
    {H : LogRowPath n → ℝ} (hH : StronglyMeasurable[logRowPathNaturalFiltration n T] H) :
    (∫ p, H p ∂globalLogDoobLaw θ x) =
      ∫ ω, H (constructedIndependentLogBrownianPath θ x.val ω) ∂constructedLogDoobMeasure θ x T := by
  rw [integral_trim ((logRowPathNaturalFiltration n).le T) hH,
    globalLogDoobLaw_trim θ x T,
    ← integral_trim ((logRowPathNaturalFiltration n).le T) hH]
  exact integral_map (constructedIndependentLogBrownianPath_measurable θ x.val).aemeasurable
    (hH.mono ((logRowPathNaturalFiltration n).le T)).aestronglyMeasurable

/-- Real natural-past event integrals pass through the same finite-horizon
identification, with no continuity premise on the path functional. -/
theorem globalLogDoobLaw_setIntegral (θ : ℝ) (x : StrictY n) (T : Time)
    {A : Set (LogRowPath n)} (hA : MeasurableSet[logRowPathNaturalFiltration n T] A)
    {H : LogRowPath n → ℝ} (hH : StronglyMeasurable[logRowPathNaturalFiltration n T] H) :
    (∫ p in A, H p ∂globalLogDoobLaw θ x) =
      ∫ ω in (constructedIndependentLogBrownianPath θ x.val) ⁻¹' A,
        H (constructedIndependentLogBrownianPath θ x.val ω) ∂constructedLogDoobMeasure θ x T := by
  have hAm := (logRowPathNaturalFiltration n).le T _ hA
  rw [← integral_indicator hAm, globalLogDoobLaw_integral θ x T (hH.indicator hA)]
  have hm : MeasurableSet ((constructedIndependentLogBrownianPath θ x.val) ⁻¹' A) :=
    hAm.preimage (constructedIndependentLogBrownianPath_measurable θ x.val)
  rw [← integral_indicator hm]
  apply integral_congr_ae
  apply ae_of_all
  intro ω
  change A.indicator H (constructedIndependentLogBrownianPath θ x.val ω) =
    ((constructedIndependentLogBrownianPath θ x.val) ⁻¹' A).indicator
      (fun ω => H (constructedIndependentLogBrownianPath θ x.val ω)) ω
  by_cases hω : constructedIndependentLogBrownianPath θ x.val ω ∈ A
  · simp [hω]
  · simp [hω]

/-- The actual canonical residual on the strict trace. -/
def strictCanonicalLogDriver (θ : ℝ) (t : Time) (ω : StrictLogPathSpace n) : Fin n → ℝ :=
  canonicalLogDriver θ t ω.val

theorem strictCanonicalLogDriver_adapted (θ : ℝ) :
    StronglyAdapted (strictLogPathFiltration n) (strictCanonicalLogDriver θ) := fun t =>
  (canonicalLogDriver_adapted θ t).comp_measurable
    (comap_measurable (Subtype.val : StrictLogPathSpace n → LogRowPath n))

theorem strictCanonicalLogDriver_continuous (θ : ℝ) (ω : StrictLogPathSpace n) :
    Continuous (fun t => strictCanonicalLogDriver θ t ω) := by
  apply continuous_pi
  intro i
  have hd : Continuous (fun t => glLogParticleDrift θ (ω.val t) i) :=
    (continuous_glLogParticleDrift_strict θ i).comp (strictLogPath ω).continuous
  have hprim : Continuous (fun t => adaptedTimePrimitive
      (fun r (p : LogRowPath n) => glLogParticleDrift θ (p r) i) t ω.val) := by
    have hc := timeIntegralPrimitive_continuous
      (fun r : ℝ => glLogParticleDrift θ (ω.val r.toNNReal) i)
      (fun a b => (hd.comp continuous_real_toNNReal).intervalIntegrable a b)
    convert hc using 1
    funext t
    exact adaptedTimePrimitive_eq_integral _ ω.val hd t
  exact (((continuous_apply i).comp ω.val.continuous).sub continuous_const).sub hprim

@[simp] theorem strictCanonicalLogDriver_zero (θ : ℝ) (ω : StrictLogPathSpace n) :
    strictCanonicalLogDriver θ 0 ω = 0 := canonicalLogDriver_zero θ ω.val

/-- The actual log path satisfies its additive equation with this canonical
driver on every sample and at every time. -/
theorem strictCanonicalLogDriver_equation (θ : ℝ) (ω : StrictLogPathSpace n) (i : Fin n) (t : Time) :
    (strictLogPath ω t).val i - (strictLogPath ω 0).val i -
      timeIntegral (fun r => glLogParticleDrift θ (strictLogPath ω r).val i) t =
      strictCanonicalLogDriver θ t ω i - strictCanonicalLogDriver θ 0 ω i := by
  have hd : Continuous (fun r => glLogParticleDrift θ (ω.val r) i) :=
    (continuous_glLogParticleDrift_strict θ i).comp (strictLogPath ω).continuous
  rw [strictCanonicalLogDriver_zero]
  simp only [Pi.zero_apply, sub_zero]
  change ω.val t i - ω.val 0 i - _ = ω.val t i - ω.val 0 i - _
  congr 1
  rw [adaptedTimePrimitive_eq_integral _ ω.val hd, timeIntegral,
    intervalIntegral.integral_of_le t.coe_nonneg]
  rfl

/-- Finite-horizon event identities transfer to every natural-past event
under the global law. -/
theorem globalCanonicalLogSpectral_setIntegral (θ : ℝ) (x : StrictY n)
    (hfinite : canonicalLogSpectralFiniteIdentity θ x) (ξ : Fin n → ℝ) (g : ℝ → ℝ)
    (hg : Measurable g) (htrig : g = Real.cos ∨ g = Real.sin)
    {s T : Time} (hsT : s ≤ T) {A : Set (LogRowPath n)}
    (hA : MeasurableSet[logRowPathNaturalFiltration n s] A) :
    (∫ p in A, canonicalLogSpectralTest θ ξ g s p ∂globalLogDoobLaw θ x) =
      ∫ p in A, canonicalLogSpectralTest θ ξ g T p ∂globalLogDoobLaw θ x := by
  have hAT : MeasurableSet[logRowPathNaturalFiltration n T] A :=
    (logRowPathNaturalFiltration n).mono hsT _ hA
  have hS : StronglyMeasurable[logRowPathNaturalFiltration n T]
      (canonicalLogSpectralTest θ ξ g s) :=
    ((canonicalLogSpectralTest_adapted θ ξ hg s).mono
      ((logRowPathNaturalFiltration n).mono hsT) le_rfl).stronglyMeasurable
  have hT := (canonicalLogSpectralTest_adapted θ ξ hg T).stronglyMeasurable
  rw [globalLogDoobLaw_setIntegral θ x T hAT hS, globalLogDoobLaw_setIntegral θ x T hAT hT]
  exact hfinite ξ g htrig s T hsT _ ((measurable_constructedLogPath_natural θ x.val s) hA)

/-- The actual strict trace transports integrals on every trace-past event. -/
theorem strictCanonicalLogSpectral_setIntegral (θ : ℝ) (x : StrictY n)
    (hfinite : canonicalLogSpectralFiniteIdentity θ x) (ξ : Fin n → ℝ) (g : ℝ → ℝ)
    (hg : Measurable g) (htrig : g = Real.cos ∨ g = Real.sin)
    {s T : Time} (hsT : s ≤ T) {A : Set (StrictLogPathSpace n)}
    (hA : MeasurableSet[strictLogPathFiltration n s] A) :
    (∫ ω in A, canonicalLogSpectralTest θ ξ g s ω.val ∂strictLogPathMeasure θ x) =
      ∫ ω in A, canonicalLogSpectralTest θ ξ g T ω.val ∂strictLogPathMeasure θ x := by
  rcases hA with ⟨A₀, hA₀, rfl⟩
  have hA₀m : MeasurableSet A₀ := (logRowPathNaturalFiltration n).le s _ hA₀
  have hMeas (u : Time) : AEStronglyMeasurable (canonicalLogSpectralTest θ ξ g u)
      (globalLogDoobLaw θ x) :=
    ((canonicalLogSpectralTest_adapted θ ξ hg u).mono
      ((logRowPathNaturalFiltration n).le u) le_rfl).aestronglyMeasurable
  have hmap := (strictLogPathMeasure_preserving θ x).map_eq
  have hS := setIntegral_map (f := canonicalLogSpectralTest θ ξ g s)
    (g := (Subtype.val : StrictLogPathSpace n → LogRowPath n)) hA₀m
    (by rw [hmap]; exact hMeas s) measurable_subtype_coe.aemeasurable
  have hT := setIntegral_map (f := canonicalLogSpectralTest θ ξ g T)
    (g := (Subtype.val : StrictLogPathSpace n → LogRowPath n)) hA₀m
    (by rw [hmap]; exact hMeas T) measurable_subtype_coe.aemeasurable
  rw [hmap] at hS hT
  exact hS.symm.trans ((globalCanonicalLogSpectral_setIntegral θ x hfinite ξ g hg htrig hsT hA₀).trans hT)

/-- The spectral tests are true martingales because each deterministic-time
value has its uniform trigonometric bound and every earlier-event identity
has been proved on the actual law. -/
theorem strictCanonicalLogSpectral_martingale (θ : ℝ) (x : StrictY n)
    (hfinite : canonicalLogSpectralFiniteIdentity θ x) (ξ : Fin n → ℝ) (g : ℝ → ℝ)
    (hg : Measurable g) (hgb : ∀ q, ‖g q‖ ≤ 1) (htrig : g = Real.cos ∨ g = Real.sin) :
    Martingale (fun t (ω : StrictLogPathSpace n) => canonicalLogSpectralTest θ ξ g t ω.val)
      (strictLogPathFiltration n) (strictLogPathMeasure θ x) := by
  let M : Process (StrictLogPathSpace n) ℝ :=
    fun t ω => canonicalLogSpectralTest θ ξ g t ω.val
  have hMa : StronglyAdapted (strictLogPathFiltration n) M := fun t =>
    (canonicalLogSpectralTest_adapted θ ξ hg t).stronglyMeasurable.comp_measurable
      (comap_measurable (Subtype.val : StrictLogPathSpace n → LogRowPath n))
  have hMi (t : Time) : Integrable (M t) (strictLogPathMeasure θ x) := by
    apply (integrable_const (Real.exp ((∑ i, ξ i ^ 2) * (t : ℝ) / 2))).mono'
      ((hMa t).mono ((strictLogPathFiltration n).le t)).aestronglyMeasurable
    apply ae_of_all
    intro ω
    change ‖Real.exp _ * g _‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_mul_of_nonneg_left (hgb _) (Real.exp_pos _).le).trans_eq (mul_one _)
  refine ⟨hMa, ?_⟩
  intro s t hst
  apply (ae_eq_condExp_of_forall_setIntegral_eq ((strictLogPathFiltration n).le s) (hMi t)
    (fun _ _ _ => (hMi s).integrableOn) _ (hMa s).aestronglyMeasurable).symm
  intro A hA _
  exact strictCanonicalLogSpectral_setIntegral θ x hfinite ξ g hg htrig hst hA

/-- The canonical residual is the full independent Brownian family under
the explicit finite-horizon spectral identities. -/
theorem strictCanonicalLogDriver_brownian (θ : ℝ) (x : StrictY n)
    (hfinite : canonicalLogSpectralFiniteIdentity θ x) :
    isBrownianFamily (strictLogPathMeasure θ x) (strictLogPathFiltration n)
      (vectorBrownianPath (strictCanonicalLogDriver θ) (strictCanonicalLogDriver_continuous θ)) := by
  apply isBrownianFamily_of_vector_trig_martingales (strictLogPathFiltration n)
    (strictCanonicalLogDriver θ) (strictCanonicalLogDriver_adapted θ)
    (strictCanonicalLogDriver_continuous θ) (ae_of_all _ (strictCanonicalLogDriver_zero θ))
  · intro ξ
    exact strictCanonicalLogSpectral_martingale θ x hfinite ξ Real.cos Real.continuous_cos.measurable
      (fun q => by simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one q) (Or.inl rfl)
  · intro ξ
    exact strictCanonicalLogSpectral_martingale θ x hfinite ξ Real.sin Real.continuous_sin.measurable
      (fun q => by simpa only [Real.norm_eq_abs] using Real.abs_sin_le_one q) (Or.inr rfl)

/-- The actual strict physical path law, viewed in the closed nonnegative
chamber needed by the paper's weak equation (7). -/
def strictCanonicalPhysicalLaw (θ : ℝ) (x : StrictY n) : PathLaw (WPlus n) :=
  ProbabilityMeasure.map
    (⟨strictLogPathMeasure θ x, by infer_instance⟩ : ProbabilityMeasure (StrictLogPathSpace n))
    (fun ω => expReverseLogPath (strictLogPath ω))

/-- Equation (7) for the globally constructed strict path law, conditional
only on the finite-horizon spectral identities of the actual canonical
residual. -/
theorem strictCanonicalPhysicalLaw_solvesSDE (θ : ℝ) (x : StrictY n)
    (hfinite : canonicalLogSpectralFiniteIdentity θ x) :
    solvesSDE (strictCanonicalPhysicalLaw θ x)
      (fun y i => y.val i) (fun y i => y.val i) (fun y i => glFiniteDrift θ y.val i) := by
  exact solvesGLFinite_of_logRealization
    (⟨strictLogPathMeasure θ x, by infer_instance⟩ : ProbabilityMeasure (StrictLogPathSpace n))
    (strictLogPathFiltration n) θ strictLogPath
    (vectorBrownianPath (strictCanonicalLogDriver θ) (strictCanonicalLogDriver_continuous θ))
    strictLogPath_measurable (fun t => (strictLogPathEval_adapted t).measurable)
    (strictCanonicalLogDriver_brownian θ x hfinite)
    (fun i t => ae_of_all _ fun ω => strictCanonicalLogDriver_equation θ ω i t)

theorem strictCanonicalPhysicalLaw_start (θ : ℝ) (x : StrictY n) :
    startsAt (strictCanonicalPhysicalLaw θ x) (expReverseRow x).val :=
  startsAt_expReverseLogPathLaw
    (⟨strictLogPathMeasure θ x, by infer_instance⟩ : ProbabilityMeasure (StrictLogPathSpace n))
    strictLogPath strictLogPath_measurable x (strictLogPath_initial θ x)

/-- The weak-law carrier is the inclusion of the already constructed strict
physical path law into the closed physical chamber. -/
theorem strictCanonicalPhysicalLaw_eq_strictPhysical (θ : ℝ) (x : StrictY n) :
    strictCanonicalPhysicalLaw θ x =
      (strictPhysicalPathLaw θ (positiveLogChamberHomeomorph n x)).map
        (fun p => (⟨Subtype.val, continuous_subtype_val⟩ : C(StrictWPlus n, WPlus n)).comp p) := by
  apply ProbabilityMeasure.toMeasure_injective
  change (strictLogPathMeasure θ x).map (fun ω => expReverseLogPath (strictLogPath ω)) =
    ((strictLogPathMeasure θ ((positiveLogChamberHomeomorph n).symm
      (positiveLogChamberHomeomorph n x))).map strictPhysicalPath).map _
  rw [Homeomorph.symm_apply_apply,
    Measure.map_map (ContinuousMap.continuous_postcomp _).measurable strictPhysicalPath_measurable]
  rfl

/-- The physical weak law retains the exact strict finite transition kernel
from Proposition 2.1. -/
theorem strictCanonicalPhysicalLaw_terminal (θ : ℝ) (x : StrictY n) (T : Time) :
    (strictCanonicalPhysicalLaw θ x : Measure (Path (WPlus n))).map (fun p => p T) =
      (glStrictDoobKernel θ n T (positiveLogChamberHomeomorph n x)).map Subtype.val := by
  rw [strictCanonicalPhysicalLaw_eq_strictPhysical]
  change (((strictPhysicalPathLaw θ (positiveLogChamberHomeomorph n x) :
    Measure (Path (StrictWPlus n))).map
      (fun p => (⟨Subtype.val, continuous_subtype_val⟩ : C(StrictWPlus n, WPlus n)).comp p)).map
        (fun p => p T)) = _
  rw [Measure.map_map (ContinuousMap.measurable_eval T)
    (ContinuousMap.continuous_postcomp _).measurable]
  change ((strictPhysicalPathLaw θ (positiveLogChamberHomeomorph n x) :
    Measure (Path (StrictWPlus n))).map ((Subtype.val : StrictWPlus n → WPlus n) ∘
      (fun p : Path (StrictWPlus n) => p T))) = _
  rw [← Measure.map_map measurable_subtype_coe (ContinuousMap.measurable_eval T),
    strictPhysicalPathLaw_terminal]

end GLNSpde
