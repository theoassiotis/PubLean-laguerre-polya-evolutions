module

public import LaguerrePolyaEvolutions.Statements
public import LaguerrePolyaEvolutions.RightContinuousMartingales
public import InterlacingDiffusions.Stochastic.CompletionBrownian
import LaguerrePolyaEvolutions.EvaluationCalculus
import GLNSpde.Entire.HPLimitTransfer

/-! Measure completion, null augmentation and right continuation for the
weak-solution filtrations. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open GLNSpde.Draft InterlacingDiffusions.Stochastic
open scoped Topology

namespace LaguerrePolyaEvolutions

private theorem measurePreserving_completion_id {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) :
    @MeasurePreserving (NullMeasurableSpace Ω P) Ω
      (NullMeasurableSpace.instMeasurableSpace (μ := P)) m
      (fun ω => ω) P.completion P := by
  have hm : @Measurable (NullMeasurableSpace Ω P) Ω
      (NullMeasurableSpace.instMeasurableSpace (μ := P)) m (fun ω => ω) :=
    (measurable_id.nullMeasurable (μ := P)).measurable'
  refine ⟨hm, ?_⟩
  ext A hA
  rw [Measure.map_apply hm hA]
  rfl

/-- Completion of the sample space preserves the law of an originally
measurable random variable. -/
theorem map_completion_of_measurable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) {X : Ω → S} (hX : Measurable X) :
    P.completion.map (fun ω : NullMeasurableSpace Ω P => X ω) = P.map X := by
  have h := measurePreserving_completion_id P
  exact (Measure.map_map hX h.measurable).symm.trans (congrArg (Measure.map X) h.map_eq)

/-- The original filtration on the completed sample space preserves true
martingales, since the original event integrals are unchanged. -/
theorem martingale_completionFiltration {Ω E : Type*} {m : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsFiniteMeasure P] {F : Filtration Time m}
    {M : Time → Ω → E} (hM : Martingale M F P) :
    Martingale (fun t (ω : NullMeasurableSpace Ω P) => M t ω)
      (completionFiltration F P) P.completion := by
  let : IsFiniteMeasure P.completion := ⟨by
    change P univ < ⊤
    exact measure_lt_top P univ⟩
  let G := completionFiltration F P
  have h := measurePreserving_completion_id P
  have ha : StronglyAdapted G (fun t (ω : NullMeasurableSpace Ω P) => M t ω) := hM.stronglyAdapted
  have hi (t : Time) : Integrable (fun ω : NullMeasurableSpace Ω P => M t ω) P.completion :=
    h.integrable_comp_of_integrable (hM.integrable t)
  have he (t : Time) {A : Set Ω} (hA : MeasurableSet A) :
      (∫ ω in A, M t ω ∂P.completion) = ∫ ω in A, M t ω ∂P := by
    have hm : AEStronglyMeasurable (M t) (P.completion.map
        (fun ω : NullMeasurableSpace Ω P => (ω : Ω))) := by
      rw [h.map_eq]
      exact (hM.integrable t).aestronglyMeasurable
    have hmap := setIntegral_map hA hm h.measurable.aemeasurable
    rw [h.map_eq] at hmap
    exact hmap.symm
  refine ⟨ha, fun s t hst => (ae_eq_condExp_of_forall_setIntegral_eq (G.le s) (hi t)
    (fun _ _ _ => (hi s).integrableOn) ?_ (ha s).aestronglyMeasurable).symm⟩
  intro A hA _
  have hA' : MeasurableSet[F s] A := hA
  rw [he s (F.le s A hA'), he t (F.le s A hA')]
  exact hM.setIntegral_eq hst hA'

/-- A test event in the null-augmented filtration agrees almost surely with
an event in the original filtration, so true martingales are preserved. -/
theorem martingale_nullAugmentedFiltration {Ω E : Type*} {m : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsFiniteMeasure P] [P.IsComplete] {F : Filtration Time m}
    {M : Time → Ω → E} (hM : Martingale M F P) :
    Martingale M (nullAugmentedFiltration F P) P := by
  let G := nullAugmentedFiltration F P
  have ha : StronglyAdapted G M := fun t => (hM.stronglyMeasurable t).mono
    (le_nullAugmentedFiltration F P t)
  refine ⟨ha, fun s t hst => (ae_eq_condExp_of_forall_setIntegral_eq (G.le s) (hM.integrable t)
    (fun _ _ _ => (hM.integrable s).integrableOn) ?_ (ha s).aestronglyMeasurable).symm⟩
  intro A hA _
  obtain ⟨B, hB, hAB⟩ := hA
  simp only [setIntegral_congr_set hAB]
  exact hM.setIntegral_eq hst hB

theorem isLocalMartingale_completionFiltration {Ω : Type} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {F : Filtration Time m} {M : Process Ω ℝ}
    (hM : isLocalMartingale P F M) :
    isLocalMartingale P.completion (completionFiltration F P)
      (fun t (ω : NullMeasurableSpace Ω P) => M t ω) := by
  obtain ⟨τ, hτ, hEx, hstop⟩ := hM
  exact ⟨τ, hτ, hEx, fun n => martingale_completionFiltration (hstop n)⟩

theorem isLocalMartingale_nullAugmentedFiltration {Ω : Type} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] [P.IsComplete] {F : Filtration Time m}
    {M : Process Ω ℝ} (hM : isLocalMartingale P F M) :
    isLocalMartingale P (nullAugmentedFiltration F P) M := by
  obtain ⟨τ, hτ, hEx, hstop⟩ := hM
  exact ⟨τ, fun n t => le_nullAugmentedFiltration F P t _ (hτ n t), hEx,
    fun n => martingale_nullAugmentedFiltration (hstop n)⟩

/-- The usual augmentation is the right continuation of the null-augmented
filtration on the completed sample space. -/
noncomputable def usualAugmentedFiltration {Ω : Type*} {m : MeasurableSpace Ω}
    (F : Filtration Time m) (P : Measure Ω) :
    Filtration Time (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P)) :=
  (nullAugmentedFiltration (completionFiltration F P) P.completion).rightCont

theorem le_usualAugmentedFiltration {Ω : Type*} {m : MeasurableSpace Ω}
    (F : Filtration Time m) (P : Measure Ω) (t : Time) :
    F t ≤ usualAugmentedFiltration F P t :=
  (le_nullAugmentedFiltration (completionFiltration F P) P.completion t).trans
    ((nullAugmentedFiltration (completionFiltration F P) P.completion).le_rightCont t)

theorem usualConditions_usualAugmentedFiltration {Ω : Type} {m : MeasurableSpace Ω}
    (F : Filtration Time m) (P : Measure Ω) :
    UsualConditions P.completion (usualAugmentedFiltration F P) := by
  let G := nullAugmentedFiltration (completionFiltration F P) P.completion
  refine ⟨(Filtration.rightCont_self G).le, fun A N hAN _ hN => ?_⟩
  exact G.le_rightCont 0 A (nullAugmentedFiltration_null_initial (completionFiltration F P)
    P.completion A (measure_mono_null hAN hN))

/-- A uniformly bounded continuous true martingale remains a martingale
after measure completion, null augmentation and right continuation. -/
theorem martingale_usualAugmentedFiltration_of_ae_uniformBound
    {Ω E : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration Time m}
    {M : Time → Ω → E} (hM : Martingale M F P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (C : ℝ)
    (hb : ∀ᵐ ω ∂P, ∀ t : Time, ‖M t ω‖ ≤ C) :
    Martingale (fun t (ω : NullMeasurableSpace Ω P) => M t ω)
      (usualAugmentedFiltration F P) P.completion := by
  let : IsProbabilityMeasure P.completion := completion_probability P
  exact martingale_rightCont_of_ae_uniformBound
    (martingale_nullAugmentedFiltration (martingale_completionFiltration hM)) hc C hb

/-- A continuous strongly adapted real local martingale remains a local
martingale on the usual augmentation. -/
theorem isLocalMartingale_usualAugmentedFiltration {Ω : Type} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration Time m} {M : Process Ω ℝ}
    (hM : isLocalMartingale P F M) (ha : StronglyAdapted F M)
    (hc : ∀ ω, Continuous (fun t => M t ω)) :
    isLocalMartingale P.completion (usualAugmentedFiltration F P)
      (fun t (ω : NullMeasurableSpace Ω P) => M t ω) := by
  let : IsProbabilityMeasure P.completion := completion_probability P
  exact isLocalMartingale_rightCont
    (isLocalMartingale_nullAugmentedFiltration (isLocalMartingale_completionFiltration hM))
    (fun t => (ha t).mono (le_nullAugmentedFiltration (completionFiltration F P) P.completion t)) hc

/-- The usual augmentation preserves the real and imaginary local
martingales of a continuous strongly adapted complex process. -/
theorem isComplexLocalMartingale_usualAugmentedFiltration {Ω : Type} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration Time m} {M : Process Ω ℂ}
    (hM : isComplexLocalMartingale P F M) (ha : StronglyAdapted F M)
    (hc : ∀ ω, Continuous (fun t => M t ω)) :
    isComplexLocalMartingale P.completion (usualAugmentedFiltration F P)
      (fun t (ω : NullMeasurableSpace Ω P) => M t ω) :=
  ⟨isLocalMartingale_usualAugmentedFiltration hM.1
      (fun t => (Complex.continuous_re.measurable.comp (ha t).measurable).stronglyMeasurable)
      (fun ω => Complex.continuous_re.comp (hc ω)),
    isLocalMartingale_usualAugmentedFiltration hM.2
      (fun t => (Complex.continuous_im.measurable.comp (ha t).measurable).stronglyMeasurable)
      (fun ω => Complex.continuous_im.comp (hc ω))⟩

set_option maxHeartbeats 800000 in
/-- Realize a canonical raw SPDE law on the usual augmentation. Continuity
of the observation and drift evaluations makes the concrete residuals
adapted and continuous on all canonical paths. -/
theorem admitsLaw_of_solvesSPDE {S : Type} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    {value : S → Entire} {L : Drift} {c : ℝ} {g : S} {μ : PathLaw S}
    (hvalue : Continuous value) (hL : ∀ z : ℂ, Continuous (fun s => L (value s).1 z))
    (hμ : solvesSPDE value μ L c) (h0 : startsAt μ g) :
    AdmitsLaw value L (fun f z w => (c : ℂ) * Q f z w) g μ := by
  obtain ⟨M, _, hEq, hLoc, hBracket⟩ := hμ
  let P := (μ : Measure (Path S))
  let F := pathFiltration (S := S)
  let R (z : ℂ) : Process (Path S) ℂ := residual value L id z
  let B (z w : ℂ) (t : Time) (p : Path S) : ℂ :=
    R z t p * R w t p - timeIntegral (fun r => (c : ℂ) * Q (value (p r)) z w) t
  have hEval (z : ℂ) : Continuous (fun s => (value s).1 z) :=
    (continuous_eval_const z).comp (continuous_subtype_val.comp hvalue)
  have hQ (z w : ℂ) : Continuous (fun s => (c : ℂ) * Q (value s) z w) :=
    continuous_const.mul (GLNSpde.continuous_covariationDensity_entire.comp
      (hvalue.prodMk (continuous_const (y := (z, w)))))
  have hRc (z : ℂ) (p : Path S) : Continuous (fun t => R z t p) :=
    (((hEval z).comp p.continuous).sub continuous_const).sub
      ((GLNSpde.continuous_path_timeIntegral (hL z)).comp (continuous_const.prodMk continuous_id))
  have hRm (z : ℂ) (t : Time) : Measurable[F t] (R z t) :=
    (((hEval z).measurable.comp (GLNSpde.pathFiltration_measurable_eval t t le_rfl)).sub
      ((hEval z).measurable.comp (GLNSpde.pathFiltration_measurable_eval 0 t bot_le))).sub
        (GLNSpde.pathFiltration_measurable_timeIntegral (hL z) t)
  have hBc (z w : ℂ) (p : Path S) : Continuous (fun t => B z w t p) := by
    have hIntegrand : Continuous (fun r : ℝ => (c : ℂ) * Q (value (p r.toNNReal)) z w) :=
      (hQ z w).comp (p.continuous.comp continuous_real_toNNReal)
    have hPrimitive : Continuous (fun t : Time =>
        timeIntegral (fun r => (c : ℂ) * Q (value (p r)) z w) t) := by
      unfold timeIntegral
      exact (intervalIntegral.continuous_primitive
        (fun s t => hIntegrand.intervalIntegrable s t) 0).comp NNReal.continuous_coe
    exact ((hRc z p).mul (hRc w p)).sub hPrimitive
  have hBm (z w : ℂ) (t : Time) : Measurable[F t] (B z w t) :=
    ((hRm z t).mul (hRm w t)).sub (GLNSpde.pathFiltration_measurable_timeIntegral (hQ z w) t)
  have hmatch : ∀ᵐ p ∂P, ∀ (t : Time) (z : ℂ), (M p t).1 z = R z t p := by
    filter_upwards [hEq] with p hp
    intro t z
    dsimp [R, residual]
    rw [hp t z]
    ring
  have hLR (z : ℂ) : isComplexLocalMartingale P F (R z) :=
    GLNSpde.hp_isComplexLocalMartingale_congr (hLoc z) (hRm z) (hRc z)
      (hmatch.mono fun _ hp t => hp t z)
  have hLB (z w : ℂ) : isComplexLocalMartingale P F (B z w) :=
    GLNSpde.hp_isComplexLocalMartingale_congr (hBracket z w) (hBm z w) (hBc z w)
      (hmatch.mono fun _ hp t => by simp only [hp t z, hp t w, B, Q])
  let Pc : ProbabilityMeasure (NullMeasurableSpace (Path S) P) :=
    ⟨P.completion, completion_probability P⟩
  let G := usualAugmentedFiltration F P
  let X : NullMeasurableSpace (Path S) P → Path S := fun p => p
  refine ⟨NullMeasurableSpace (Path S) P, inferInstance, Pc, G, X, ?_, h0, ?_⟩
  · refine ⟨usualConditions_usualAugmentedFiltration F P,
      (measurePreserving_completion_id P).measurable, ?_, ?_, ?_⟩
    · intro t
      rw [← BorelSpace.measurable_eq (α := S)]
      exact (GLNSpde.pathFiltration_measurable_eval t t le_rfl).mono
        (le_usualAugmentedFiltration F P t) le_rfl
    · intro z
      exact ⟨ae_of_all _ (hRc z), isComplexLocalMartingale_usualAugmentedFiltration
        (hLR z) (fun t => (hRm z t).stronglyMeasurable) (hRc z)⟩
    · intro z w
      exact isComplexLocalMartingale_usualAugmentedFiltration
        (hLB z w) (fun t => (hBm z w t).stronglyMeasurable) (hBc z w)
  · exact (measurePreserving_completion_id P).map_eq

/-- The positive raw SPDE law supplies the receiving weak law for either
positive drift branch. -/
theorem positive_admitsLaw_of_solvesSPDE (θ : ℝ) (branch : PositiveBranch)
    {g : EPlus} {μ : PathLaw EPlus}
    (hμ : solvesSPDE Subtype.val μ (positiveDrift θ branch) 1) (h0 : startsAt μ g) :
    AdmitsLaw Subtype.val (positiveDrift θ branch) Q g μ := by
  have hL (z : ℂ) : Continuous (fun s : EPlus => positiveDrift θ branch s.val.1 z) := by
    simp_rw [← positiveEntireDrift_apply]
    exact (continuous_eval_const z).comp (continuous_subtype_val.comp
      ((positiveEntireDrift θ branch).continuous.comp continuous_subtype_val))
  simpa using admitsLaw_of_solvesSPDE continuous_subtype_val hL hμ h0

/-- The signed raw SPDE law supplies the receiving weak law with its
complex-bilinear bracket scale of two. -/
theorem signed_admitsLaw_of_solvesSPDE (a b : ℝ) {g : E} {μ : PathLaw E}
    (hμ : solvesSPDE Subtype.val μ (signedDrift a b) 2) (h0 : startsAt μ g) :
    AdmitsLaw Subtype.val (signedDrift a b) QHP g μ := by
  have hL (z : ℂ) : Continuous (fun s : E => signedDrift a b s.val.1 z) := by
    simp_rw [← signedEntireDrift_apply]
    exact (continuous_eval_const z).comp (continuous_subtype_val.comp
      ((signedEntireDrift a b).continuous.comp continuous_subtype_val))
  have hQ : (fun (f : Entire) (z w : ℂ) => ((2 : ℝ) : ℂ) * Q f z w) = QHP := by
    funext f z w
    simp [QHP]
  rw [← hQ]
  exact admitsLaw_of_solvesSPDE continuous_subtype_val hL hμ h0

/-- The pinned raw GL SPDE uses the drift of the positive GL branch. -/
theorem gl_admitsLaw_of_solvesSPDE (θ : ℝ) {g : EPlus} {μ : PathLaw EPlus}
    (hμ : solvesSPDE Subtype.val μ (glDrift θ) 1) (h0 : startsAt μ g) :
    AdmitsLaw Subtype.val (positiveDrift θ .gl) Q g μ := by
  refine positive_admitsLaw_of_solvesSPDE θ .gl ?_ h0
  have hD : positiveDrift θ .gl = glDrift θ := by
    funext f z
    simp [positiveDrift, PositiveBranch.kappa]
  simpa only [hD] using hμ

/-- The pinned raw Rider–Valkó drift has receiving parameter `θ = -ν`. -/
theorem riderValko_admitsLaw_of_solvesSPDE (ν : ℝ) {g : EPlus} {μ : PathLaw EPlus}
    (hμ : solvesSPDE Subtype.val μ (rvDrift ν) 1) (h0 : startsAt μ g) :
    AdmitsLaw Subtype.val (positiveDrift (-ν) .riderValko) Q g μ := by
  refine positive_admitsLaw_of_solvesSPDE (-ν) .riderValko ?_ h0
  have hD : positiveDrift (-ν) .riderValko = rvDrift ν := by
    funext f z
    simp only [positiveDrift, PositiveBranch.kappa, glDrift, rvDrift, Complex.ofReal_neg]
    ring
  simpa only [hD] using hμ

/-- The pinned raw Hua–Pickrell drift uses the real and imaginary parts of
its parameter in the receiving equation. -/
theorem huaPickrell_admitsLaw_of_solvesSPDE (s : ℂ) {g : E} {μ : PathLaw E}
    (hμ : solvesSPDE Subtype.val μ (hpDrift s) 2) (h0 : startsAt μ g) :
    AdmitsLaw Subtype.val (signedDrift s.re s.im) QHP g μ := by
  rcases s with ⟨a, b⟩
  exact signed_admitsLaw_of_solvesSPDE a b hμ h0

end LaguerrePolyaEvolutions
