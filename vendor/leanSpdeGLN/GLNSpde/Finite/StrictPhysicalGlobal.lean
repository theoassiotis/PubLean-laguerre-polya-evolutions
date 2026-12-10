module

public import GLNSpde.Finite.LogDoobGlobalMarkov
public import GLNSpde.Finite.PositiveLogChamber
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! An actual everywhere-strict logarithmic trace, its continuous physical
positive particle paths, and the exact analytic Markov transitions. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open InterlacingDiffusions.Stochastic
open scoped NNReal ENNReal Topology
namespace GLNSpde
open Draft
variable {n : ℕ}

def strictLogPathSet (n : ℕ) : Set (LogRowPath n) := {p | ∀ t : ℝ≥0, StrictMono (p t)}

theorem strictLogPathSet_measurable (n : ℕ) : MeasurableSet (strictLogPathSet n) := by
  have he : strictLogPathSet n = ⋂ k : ℕ, {p : LogRowPath n | ∀ t : ℝ≥0, t ≤ k → StrictMono (p t)} := by
    ext p
    simp only [strictLogPathSet, mem_ofPred_eq, mem_iInter]
    constructor
    · intro hp k t _
      exact hp t
    · intro hp t
      obtain ⟨k, hk⟩ := exists_nat_ge t
      exact hp k t hk
  rw [he]
  exact MeasurableSet.iInter fun k => measurableSet_strictOrderedPathWindow k

abbrev StrictLogPathSpace (n : ℕ) := strictLogPathSet n

def strictLogPathMeasure (θ : ℝ) (x : StrictY n) : Measure (StrictLogPathSpace n) :=
  (globalLogDoobLaw θ x).comap Subtype.val

theorem strictLogPathMeasure_preserving (θ : ℝ) (x : StrictY n) :
    MeasurePreserving (Subtype.val : StrictLogPathSpace n → LogRowPath n)
      (strictLogPathMeasure θ x) (globalLogDoobLaw θ x) :=
  fullMeasureTrace_inclusion _ _ (strictLogPathSet_measurable n) (globalLogDoobLaw_strict θ x)

instance strictLogPathMeasure_probability (θ : ℝ) (x : StrictY n) :
    IsProbabilityMeasure (strictLogPathMeasure θ x) :=
  (strictLogPathMeasure_preserving θ x).hasLaw.isProbabilityMeasure

def strictLogPathFiltration (n : ℕ) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (StrictLogPathSpace n)) :=
  traceFiltration (logRowPathNaturalFiltration n) (strictLogPathSet n)

/-- The actual increasing logarithmic row is strict at every time and on
every sample of the trace. -/
def strictLogPathEval (t : ℝ≥0) (ω : StrictLogPathSpace n) : StrictY n :=
  ⟨ω.val t, ω.property t⟩

def strictLogPath (ω : StrictLogPathSpace n) : Path (StrictY n) :=
  ⟨fun t => strictLogPathEval t ω, ω.val.continuous.subtype_mk _⟩

theorem strictLogPathValEval_adapted :
    StronglyAdapted (strictLogPathFiltration n) (fun t (ω : StrictLogPathSpace n) => ω.val t) := by
  intro t
  exact (logRowPathNaturalFiltration_adapted t).comp_measurable
    (comap_measurable (Subtype.val : StrictLogPathSpace n → LogRowPath n))

theorem strictLogPathEval_adapted : StronglyAdapted (strictLogPathFiltration n) (strictLogPathEval (n := n)) := by
  intro t
  letI : MeasurableSpace (StrictLogPathSpace n) := strictLogPathFiltration n t
  have hm : Measurable (fun ω : StrictLogPathSpace n => ω.val t) :=
    ((logRowPathNaturalFiltration_adapted t).comp_measurable
      (comap_measurable (Subtype.val : StrictLogPathSpace n → LogRowPath n))).measurable
  exact (hm.subtype_mk (h := fun ω => ω.property t)).stronglyMeasurable

theorem strictLogPath_measurable : Measurable (strictLogPath (n := n)) :=
  ContinuousMap.measurable_iff_eval.mpr fun t =>
    ((strictLogPathEval_adapted t).mono ((strictLogPathFiltration n).le t)).measurable

theorem strictLogPath_initial (θ : ℝ) (x : StrictY n) :
    ∀ᵐ ω ∂strictLogPathMeasure θ x, strictLogPathEval 0 ω = x := by
  have h : ∀ᵐ p ∂(strictLogPathMeasure θ x).map (Subtype.val : StrictLogPathSpace n → LogRowPath n),
      p 0 = x.val := by
    rw [(strictLogPathMeasure_preserving θ x).map_eq]
    exact globalLogDoobLaw_initial θ x
  filter_upwards [ae_of_ae_map measurable_subtype_coe.aemeasurable h] with ω hω
  exact Subtype.ext hω



def strictLogPathLaw (θ : ℝ) (x : StrictY n) : PathLaw (StrictY n) :=
  ⟨(strictLogPathMeasure θ x).map strictLogPath, by infer_instance⟩

theorem strictLogPathLaw_start (θ : ℝ) (x : StrictY n) : startsAt (strictLogPathLaw θ x) x := by
  apply (ae_map_iff strictLogPath_measurable.aemeasurable
    (measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const)).mpr
  exact strictLogPath_initial θ x

theorem strictLogPathEval_terminal (θ : ℝ) (x : StrictY n) (T : ℝ≥0) :
    (strictLogPathMeasure θ x).map (strictLogPathEval T) = glLogDoobKernel θ n T x := by
  apply (MeasurableEmbedding.subtype_coe (measurableSet_strictChamber n)).map_injective
  have hm : Measurable (strictLogPathEval (n := n) T) :=
    ((strictLogPathEval_adapted T).mono ((strictLogPathFiltration n).le T)).measurable
  rw [Measure.map_map measurable_subtype_coe hm]
  have he : (Subtype.val : StrictY n → Fin n → ℝ) ∘ strictLogPathEval T =
      (fun p : LogRowPath n => p T) ∘ (Subtype.val : StrictLogPathSpace n → LogRowPath n) := rfl
  rw [he, ← Measure.map_map (ContinuousMap.measurable_eval T) measurable_subtype_coe,
    (strictLogPathMeasure_preserving θ x).map_eq, globalLogDoobLaw_terminal]

theorem strictLogPathLaw_terminal (θ : ℝ) (x : StrictY n) (T : ℝ≥0) :
    (strictLogPathLaw θ x : Measure (Path (StrictY n))).map (fun p => p T) = glLogDoobKernel θ n T x := by
  change ((strictLogPathMeasure θ x).map strictLogPath).map _ = _
  rw [Measure.map_map (ContinuousMap.measurable_eval T) strictLogPath_measurable]
  exact strictLogPathEval_terminal θ x T

theorem strictLogPathMeasure_clipped (θ : ℝ) (x : StrictY n) (T : ℝ≥0) :
    (strictLogPathMeasure θ x).map (fun ω => clipContinuousPath T ω.val) =
      constructedLogDoobStoppedLaw θ x T := by
  have h := globalLogDoobLaw_clipped θ x T
  rw [← (strictLogPathMeasure_preserving θ x).map_eq,
    Measure.map_map (clipContinuousPath_continuous T).measurable measurable_subtype_coe] at h
  exact h

theorem strictLogPathMeasure_lintegral_window (θ : ℝ) (x : StrictY n) (T : ℝ≥0)
    {H : LogRowPath n → ℝ≥0∞} (hH : Measurable[logRowPathNaturalFiltration n T] H) :
    (∫⁻ ω, H ω.val ∂strictLogPathMeasure θ x) =
      ∫⁻ ω, H (constructedIndependentLogBrownianPath θ x.val ω) ∂constructedLogDoobMeasure θ x T := by
  rw [(strictLogPathMeasure_preserving θ x).lintegral_comp
    (hH.mono ((logRowPathNaturalFiltration n).le T) le_rfl)]
  exact globalLogDoobLaw_lintegral θ x T hH

/-- The strict trace has exactly the checked logarithmic transition kernel,
for every nonnegative measurable test and every earlier trace-past event. -/
theorem strictLogPath_markov (θ : ℝ) (x : StrictY n) {s T : ℝ≥0} (hsT : s ≤ T)
    {A : Set (StrictLogPathSpace n)} (hA : MeasurableSet[strictLogPathFiltration n s] A)
    {f : StrictY n → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω in A, f (strictLogPathEval T ω) ∂strictLogPathMeasure θ x) =
      ∫⁻ ω in A, (∫⁻ y, f y ∂glLogDoobKernel θ n (T-s) (strictLogPathEval s ω))
        ∂strictLogPathMeasure θ x := by
  obtain ⟨F, hF, hFe⟩ := (MeasurableEmbedding.subtype_coe (measurableSet_strictChamber n)).exists_measurable_extend
    hf (fun _ => inferInstance)
  have he (z : StrictY n) : F z.val = f z := congrFun hFe z
  rcases hA with ⟨A₀, hA₀, rfl⟩
  have hA₀m : MeasurableSet A₀ := (logRowPathNaturalFiltration n).le s _ hA₀
  have hMP := strictLogPathMeasure_preserving θ x
  have hL := hMP.setLIntegral_comp_preimage hA₀m (hF.comp (ContinuousMap.measurable_eval T))
  have hR := hMP.setLIntegral_comp_preimage hA₀m
    ((measurable_globalLogDoobAction θ (T-s) hF).comp (ContinuousMap.measurable_eval s))
  have hg := globalLogDoobLaw_markov θ x hsT hA₀ hF
  calc
    _ = ∫⁻ ω in (Subtype.val : StrictLogPathSpace n → LogRowPath n) ⁻¹' A₀,
        F (ω.val T) ∂strictLogPathMeasure θ x := by
      exact lintegral_congr_ae (ae_of_all _ fun ω => (he (strictLogPathEval T ω)).symm)
    _ = ∫⁻ p in A₀, F (p T) ∂globalLogDoobLaw θ x := hL
    _ = ∫⁻ p in A₀, globalLogDoobAction θ (T-s) F (p s) ∂globalLogDoobLaw θ x := hg
    _ = ∫⁻ ω in (Subtype.val : StrictLogPathSpace n → LogRowPath n) ⁻¹' A₀,
        globalLogDoobAction θ (T-s) F (ω.val s) ∂strictLogPathMeasure θ x := hR.symm
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [] with ω
      change globalLogDoobAction θ (T-s) F (strictLogPathEval s ω).val = _
      rw [globalLogDoobAction_chamber θ (T-s) hF (strictLogPathEval s ω)]
      exact lintegral_congr_ae (ae_of_all _ fun y => he y)

/-- Physical decreasing positive row process, obtained by exponentiating
and reversing the actual increasing logarithmic strict row. -/
def strictPhysicalPath (ω : StrictLogPathSpace n) : Path (StrictWPlus n) :=
  (⟨positiveLogChamberHomeomorph n, (positiveLogChamberHomeomorph n).continuous⟩ :
    C(StrictY n, StrictWPlus n)).comp (strictLogPath ω)

theorem strictPhysicalPath_measurable : Measurable (strictPhysicalPath (n := n)) :=
  (ContinuousMap.continuous_postcomp _).measurable.comp strictLogPath_measurable

theorem strictPhysicalPathEval_adapted :
    StronglyAdapted (strictLogPathFiltration n) (fun t (ω : StrictLogPathSpace n) => strictPhysicalPath ω t) := by
  intro t
  letI : MeasurableSpace (StrictLogPathSpace n) := strictLogPathFiltration n t
  exact ((positiveLogChamberHomeomorph n).continuous.measurable.comp
    (strictLogPathEval_adapted t).measurable).stronglyMeasurable

def strictPhysicalPathLaw (θ : ℝ) (x : StrictWPlus n) : PathLaw (StrictWPlus n) :=
  ⟨(strictLogPathMeasure θ ((positiveLogChamberHomeomorph n).symm x)).map strictPhysicalPath,
    by infer_instance⟩

theorem strictPhysicalPathLaw_start (θ : ℝ) (x : StrictWPlus n) : startsAt (strictPhysicalPathLaw θ x) x := by
  apply (ae_map_iff strictPhysicalPath_measurable.aemeasurable
    (measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const)).mpr
  filter_upwards [strictLogPath_initial θ ((positiveLogChamberHomeomorph n).symm x)] with ω hω
  change positiveLogChamberHomeomorph n (strictLogPathEval 0 ω) = x
  rw [hω, Homeomorph.apply_symm_apply]

theorem strictPhysicalPathLaw_terminal (θ : ℝ) (x : StrictWPlus n) (T : ℝ≥0) :
    (strictPhysicalPathLaw θ x : Measure (Path (StrictWPlus n))).map (fun p => p T) =
      glStrictDoobKernel θ n T x := by
  let e := positiveLogChamberHomeomorph n
  have hm : Measurable (strictLogPathEval (n := n) T) :=
    ((strictLogPathEval_adapted T).mono ((strictLogPathFiltration n).le T)).measurable
  change ((strictLogPathMeasure θ (e.symm x)).map strictPhysicalPath).map _ = _
  rw [Measure.map_map (ContinuousMap.measurable_eval T) strictPhysicalPath_measurable]
  change ((strictLogPathMeasure θ (e.symm x)).map (e ∘ strictLogPathEval T)) = _
  rw [← Measure.map_map e.continuous.measurable hm, strictLogPathEval_terminal]
  rw [glStrictDoobKernel, transportKernel, Kernel.map_apply _ e.continuous.measurable, Kernel.comap_apply]

theorem strictPhysicalPath_markov (θ : ℝ) (x : StrictWPlus n) {s T : ℝ≥0} (hsT : s ≤ T)
    {A : Set (StrictLogPathSpace n)} (hA : MeasurableSet[strictLogPathFiltration n s] A)
    {f : StrictWPlus n → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω in A, f (strictPhysicalPath ω T) ∂strictLogPathMeasure θ ((positiveLogChamberHomeomorph n).symm x)) =
      ∫⁻ ω in A, (∫⁻ y, f y ∂glStrictDoobKernel θ n (T-s) (strictPhysicalPath ω s))
        ∂strictLogPathMeasure θ ((positiveLogChamberHomeomorph n).symm x) := by
  let e := positiveLogChamberHomeomorph n
  have h := strictLogPath_markov θ (e.symm x) hsT hA (hf.comp e.continuous.measurable)
  have he (ω : StrictLogPathSpace n) :
      (∫⁻ y, f y ∂glStrictDoobKernel θ n (T-s) (strictPhysicalPath ω s)) =
        ∫⁻ y, f (e y) ∂glLogDoobKernel θ n (T-s) (strictLogPathEval s ω) := by
    change (∫⁻ y, f y ∂transportKernel e (glLogDoobKernel θ n (T-s)) (e (strictLogPathEval s ω))) = _
    rw [transportKernel, Kernel.map_apply _ e.continuous.measurable, Kernel.comap_apply,
      Homeomorph.symm_apply_apply, lintegral_map hf e.continuous.measurable]
  simp_rw [he]
  exact h

/-- A nonnegative Markov integral identity determines the entire finite
terminal measure and hence every integrable real terminal test. -/
theorem setIntegral_kernel_of_setLIntegral {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} [IsFiniteMeasure P]
    (K : Kernel S S) [IsMarkovKernel K] {X Y : Ω → S} (hX : Measurable X) (hY : Measurable Y)
    (A : Set Ω)
    (hNN : ∀ g : S → ℝ≥0∞, Measurable g →
      (∫⁻ ω in A, g (X ω) ∂P) = ∫⁻ ω in A, (∫⁻ y, g y ∂K (Y ω)) ∂P)
    {f : S → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ y, ‖f y‖ ≤ C) :
    (∫ ω in A, f (X ω) ∂P) = ∫ ω in A, (∫ y, f y ∂K (Y ω)) ∂P := by
  let κ := K.comap Y hY
  have he : (P.restrict A).map X = κ ∘ₘ P.restrict A := by
    apply Measure.ext_of_lintegral
    intro g hg
    rw [lintegral_map hg hX, Measure.comp_eq_comp_const_apply,
      Kernel.lintegral_comp κ (Kernel.const Unit (P.restrict A)) () hg]
    exact hNN g hg
  have hi : Integrable f (κ ∘ₘ P.restrict A) := by
    rw [← he]
    exact (integrable_const C).mono' hf.aestronglyMeasurable (ae_of_all _ hC)
  calc
    _ = ∫ y, f y ∂(P.restrict A).map X := (integral_map hX.aemeasurable hf.aestronglyMeasurable).symm
    _ = ∫ y, f y ∂(κ ∘ₘ P.restrict A) := congrArg (fun μ => ∫ y, f y ∂μ) he
    _ = _ := by
      rw [Measure.comp_eq_comp_const_apply] at hi ⊢
      exact Kernel.integral_comp hi

theorem strictLogPath_markov_real (θ : ℝ) (x : StrictY n) {s T : ℝ≥0} (hsT : s ≤ T)
    {A : Set (StrictLogPathSpace n)} (hA : MeasurableSet[strictLogPathFiltration n s] A)
    {f : StrictY n → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ y, ‖f y‖ ≤ C) :
    (∫ ω in A, f (strictLogPathEval T ω) ∂strictLogPathMeasure θ x) =
      ∫ ω in A, (∫ y, f y ∂glLogDoobKernel θ n (T-s) (strictLogPathEval s ω))
        ∂strictLogPathMeasure θ x := by
  have hm (u : ℝ≥0) : Measurable (strictLogPathEval (n := n) u) :=
    ((strictLogPathEval_adapted u).mono ((strictLogPathFiltration n).le u)).measurable
  exact setIntegral_kernel_of_setLIntegral (glLogDoobKernel θ n (T-s)) (hm T) (hm s) A
    (fun g hg => strictLogPath_markov θ x hsT hA hg) hf C hC

/-- The actual logarithmic path probability satisfies the project's exact
canonical Markov-law predicate for the analytic logarithmic kernel. -/
theorem strictLogPathLaw_isMarkov (θ : ℝ) (x : StrictY n) :
    isMarkovLaw (glLogDoobKernel θ n) (strictLogPathLaw θ x) := by
  intro t u f hf hbound
  obtain ⟨C, hC⟩ := hbound
  let μ : Measure (Path (StrictY n)) := strictLogPathLaw θ x
  let G (p : Path (StrictY n)) := ∫ y, f y ∂glLogDoobKernel θ n u (p t)
  have hGa : StronglyMeasurable[pathFiltration t] G :=
    (hf.stronglyMeasurable.integral_kernel (κ := glLogDoobKernel θ n u)).comp_measurable
      (pathFiltration_measurable_eval t t le_rfl)
  have hGi : Integrable G μ :=
    (integrable_const C).mono' (hGa.mono (pathFiltration.le t)).aestronglyMeasurable
      (ae_of_all _ fun p => by
        exact (norm_integral_le_of_norm_le_const (ae_of_all _ fun y => hC y)).trans_eq (by simp))
  have hI : Integrable (fun p : Path (StrictY n) => f (p (t+u))) μ :=
    (integrable_const C).mono' (hf.comp (ContinuousMap.measurable_eval _)).aestronglyMeasurable
      (ae_of_all _ fun p => hC (p (t+u)))
  apply (ae_eq_condExp_of_forall_setIntegral_eq (pathFiltration.le t) hI
    (fun _ _ _ => hGi.integrableOn) _ hGa.aestronglyMeasurable).symm
  intro A hA _
  have hAm : MeasurableSet A := pathFiltration.le t A hA
  change (∫ p in A, G p ∂(strictLogPathMeasure θ x).map strictLogPath) =
    ∫ p in A, f (p (t+u)) ∂(strictLogPathMeasure θ x).map strictLogPath
  rw [setIntegral_map (f := G) (g := strictLogPath) hAm
    (hGa.mono (pathFiltration.le t)).aestronglyMeasurable strictLogPath_measurable.aemeasurable,
    setIntegral_map (f := fun p : Path (StrictY n) => f (p (t+u))) (g := strictLogPath) hAm
      (hf.comp (ContinuousMap.measurable_eval (t+u))).aestronglyMeasurable strictLogPath_measurable.aemeasurable]
  have hFil : (pathFiltration (S := StrictY n) t).comap strictLogPath ≤ strictLogPathFiltration n t :=
    pathFiltration_comap_le (strictLogPathFiltration n) strictLogPath
      (fun r => (strictLogPathEval_adapted r).measurable) t
  have hpre : MeasurableSet[strictLogPathFiltration n t] (strictLogPath ⁻¹' A) :=
    hFil _ ⟨A, hA, rfl⟩
  have hr := strictLogPath_markov_real θ x (le_add_of_nonneg_right (show 0 ≤ u from bot_le)) hpre hf C hC
  change (∫ ω in strictLogPath ⁻¹' A,
    (∫ y, f y ∂glLogDoobKernel θ n u (strictLogPathEval t ω)) ∂strictLogPathMeasure θ x) =
      ∫ ω in strictLogPath ⁻¹' A, f (strictLogPathEval (t+u) ω) ∂strictLogPathMeasure θ x
  simpa only [add_tsub_cancel_left] using hr.symm

/-- The actual physical strict path law has exactly the analytic
`glStrictDoobKernel` Markov transitions in the project's source-facing
canonical Markov-law predicate. -/
theorem strictPhysicalPathLaw_isMarkov (θ : ℝ) (x : StrictWPlus n) :
    isMarkovLaw (glStrictDoobKernel θ n) (strictPhysicalPathLaw θ x) := by
  let e := positiveLogChamberHomeomorph n
  let Q (p : Path (StrictY n)) := (⟨e, e.continuous⟩ : C(StrictY n, StrictWPlus n)).comp p
  have hQ : Measurable Q := (ContinuousMap.continuous_postcomp _).measurable
  have hLaw : strictPhysicalPathLaw θ x = (strictLogPathLaw θ (e.symm x)).map Q := by
    apply ProbabilityMeasure.toMeasure_injective
    change (strictLogPathMeasure θ (e.symm x)).map strictPhysicalPath =
      ((strictLogPathMeasure θ (e.symm x)).map strictLogPath).map Q
    rw [Measure.map_map hQ strictLogPath_measurable]
    rfl
  rw [hLaw]
  exact isMarkovLaw_map_homeomorph e (strictLogPathLaw_isMarkov θ (e.symm x))

end GLNSpde
