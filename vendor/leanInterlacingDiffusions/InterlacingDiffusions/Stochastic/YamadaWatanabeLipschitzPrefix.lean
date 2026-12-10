module

public import InterlacingDiffusions.Stochastic.YamadaWatanabePrefixExtension
public import InterlacingDiffusions.Stochastic.ReflectedLipschitzGlobalExistence
import Mathlib.Tactic

/-! Actual Lipschitz reflected existence feeds the prefix YW interface.
Only the finite-prefix stochastic equation returned by the Picard constructor
is used. The original reflected path remains bounded by its frozen walls;
the separately constructed auxiliary semimartingale may run freely. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}

/-- Package actual reflected data with a prefix-only terminal equation. No
state equation after T is required. The supplied bounded noise is identified
with the actual canonical integral by its true Brownian terminal identities. -/
def reflectedPrefixEquationOfData (b σ : ℝ → ℝ) (hbc : Continuous b) (hσc : Continuous σ)
    (Cσ : ℝ≥0) (hσb : ∀ x, ‖σ x‖ ≤ (Cσ : ℝ))
    (l u : Ω → C(ℝ≥0, ℝ)) (T : ℝ≥0) (D : Ω → Reflection.GlobalData)
    (hwall : ∀ ω, (D ω).lower = Reflection.stoppedContinuous (l ω) T ∧
      (D ω).upper = Reflection.stoppedContinuous (u ω) T)
    (hXa : StronglyAdapted ℱ (additiveReflectedPath D))
    (hnet : StronglyAdapted ℱ (fun t ω => additiveReflectedLower D ω t - additiveReflectedUpper D ω t))
    (J : ℝ≥0 → Ω → ℝ) (hJc : ∀ᵐ ω ∂P, Continuous (fun t => J t ω))
    (hrec : ∀ᵐ ω ∂P, ∀ t, t ≤ T → additiveReflectedPath D t ω - additiveReflectedPath D 0 ω -
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b (additiveReflectedPath D r.toNNReal ω)) -
      (additiveReflectedLower D ω t - additiveReflectedUpper D ω t) = J t ω)
    (hJI : ∀ t, t ≤ T → ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun s ω => σ (additiveReflectedPath D s ω)) t ∧
          J t =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H) :
    ReflectedPrefixEquation P B hB ℱ hBa hind σ b l u (fun _ => T) := by
  let X := additiveReflectedPath D
  let K := fun t ω => σ (X t ω)
  let a := fun t ω => b (X t ω)
  have hXc (ω) : Continuous (fun t => X t ω) := (Reflection.globalMap (D ω)).continuous
  have hKa : StronglyAdapted ℱ K := fun t => hσc.comp_stronglyMeasurable (hXa t)
  have hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω) := Eventually.of_forall fun ω => hσc.comp (hXc ω)
  have hcan := continuousLocalIto_bounded_prefix_terminal_agreement (hB := hB) (hBa := hBa) (hind := hind)
    K hKa hKc Cσ (Eventually.of_forall fun _ t => hσb _) J hJc T hJI
  refine {
    path := X
    noise := K
    drift := a
    lowerPush := additiveReflectedLower D
    upperPush := additiveReflectedUpper D
    adapted := hXa
    continuous_path := Eventually.of_forall hXc
    continuous_lower := Eventually.of_forall fun ω => (Reflection.globalSolution (D ω)).continuous_lower
    continuous_upper := Eventually.of_forall fun ω => (Reflection.globalSolution (D ω)).continuous_upper
    lower_zero := Eventually.of_forall fun ω => (Reflection.globalSolution (D ω)).lower_zero
    upper_zero := Eventually.of_forall fun ω => (Reflection.globalSolution (D ω)).upper_zero
    regulator_adapted := hnet
    lower_bound := ?_
    upper_bound := ?_
    lower_contact := ?_
    upper_contact := ?_
    noise_adapted := hKa
    noise_continuous := hKc
    drift_adapted := fun t => hbc.comp_stronglyMeasurable (hXa t)
    drift_continuous := Eventually.of_forall fun ω => hbc.comp (hXc ω)
    drift_integrable := Eventually.of_forall fun ω s t =>
      ((hbc.comp (hXc ω)).comp continuous_real_toNNReal).intervalIntegrable s t
    noise_prefix := Eventually.of_forall fun _ _ _ => rfl
    drift_prefix := Eventually.of_forall fun _ _ _ => rfl
    integral_equation := ?_ }
  · exact Eventually.of_forall fun ω t ht => by
      have h := (Reflection.globalSolution (D ω)).lower_bound t
      change (D ω).lower t ≤ X t ω at h
      simpa only [(hwall ω).1, Reflection.stoppedContinuous_apply, min_eq_left ht] using h
  · exact Eventually.of_forall fun ω t ht => by
      have h := (Reflection.globalSolution (D ω)).upper_bound t
      change X t ω ≤ (D ω).upper t at h
      simpa only [(hwall ω).2, Reflection.stoppedContinuous_apply, min_eq_left ht] using h
  · apply Eventually.of_forall
    intro ω
    have hc := Reflection.TwoWallSolution.ae_lower_contact (Reflection.globalSolution (D ω))
    change ∀ᵐ t ∂(additiveReflectedLower D ω).measure, X t ω = (D ω).lower t at hc
    filter_upwards [ae_restrict_of_ae hc, ae_restrict_mem measurableSet_Iic] with t ht hmem
    exact ht.trans ((congrArg (fun f : C(ℝ≥0, ℝ) => f t) (hwall ω).1).trans
      (congrArg (fun s => l ω s) (min_eq_left hmem)))
  · apply Eventually.of_forall
    intro ω
    have hc := Reflection.TwoWallSolution.ae_upper_contact (Reflection.globalSolution (D ω))
    change ∀ᵐ t ∂(additiveReflectedUpper D ω).measure, X t ω = (D ω).upper t at hc
    filter_upwards [ae_restrict_of_ae hc, ae_restrict_mem measurableSet_Iic] with t ht hmem
    exact ht.trans ((congrArg (fun f : C(ℝ≥0, ℝ) => f t) (hwall ω).2).trans
      (congrArg (fun s => u ω s) (min_eq_left hmem)))
  · filter_upwards [hcan, hrec] with ω hc hr t ht
    exact (hr t ht).trans (hc t ht).symm


/-- A genuine bounded Lipschitz constructor in the actual prefix-equation
interface. All Picard convergence and canonical integral identifications are
supplied by checked proofs, with no global SDER continuation hypothesis. -/
theorem exists_bounded_lipschitz_reflected_prefix_equation {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (b σ : ℝ → ℝ) (Lb Lσ Cb Cσ : ℝ≥0)
    (hbL : LipschitzWith Lb b) (hσL : LipschitzWith Lσ σ)
    (hb : ∀ z, ‖b z‖ ≤ (Cb : ℝ)) (hσ : ∀ z, ‖σ z‖ ≤ (Cσ : ℝ))
    (ξ : Ω → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ) (hξ2 : MemLp ξ 2 P)
    (l u : Ω → C(ℝ≥0, ℝ))
    (hl : Adapted ℱ (fun t ω => l ω t)) (hu : Adapted ℱ (fun t ω => u ω t))
    (T : ℝ≥0) (hsep : ∀ ω t, t ≤ T → l ω t < u ω t)
    (hinitL : ∀ ω, l ω 0 ≤ ξ ω) (hinitU : ∀ ω, ξ ω ≤ u ω 0)
    (C : Ω → ℝ) (hC2 : MemLp C 2 P)
    (hwallBound : ∀ ω t, t ≤ T → ‖l ω t‖ + ‖u ω t‖ ≤ C ω) :
    ∃ S : ReflectedPrefixEquation P B hB ℱ hBa hind σ b l u (fun _ => T),
      (∀ ω, S.path 0 ω = ξ ω) ∧
      (∀ ω t, ‖S.path t ω‖ ≤ C ω) ∧
      (∀ ω t, ‖S.noise t ω‖ ≤ (Cσ : ℝ)) := by
  obtain ⟨D, I, hwall, hXa, hnet, hinit, _, _, hIc, _, hrec, hraw⟩ :=
    exists_bounded_lipschitz_reflected_on_arbitrary_prefix hB ℱ hBa hind hnull b σ Lb Lσ Cb Cσ
      hbL hσL hb hσ ξ hξa hξ2 l u hl hu T hsep hinitL hinitU C hC2 hwallBound
  have heq : ∀ᵐ ω ∂P, ∀ t, t ≤ T → additiveReflectedPath D t ω - additiveReflectedPath D 0 ω -
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b (additiveReflectedPath D r.toNNReal ω)) -
      (additiveReflectedLower D ω t - additiveReflectedUpper D ω t) = I t ω := by
    filter_upwards [hrec] with ω hr t ht
    rw [hinit ω]
    linarith only [hr t ht]
  let S := reflectedPrefixEquationOfData (hB := hB) b σ hbL.continuous hσL.continuous Cσ hσ l u T D hwall hXa hnet I hIc heq hraw
  refine ⟨S, hinit, ?_, fun ω t => hσ _⟩
  intro ω t
  change ‖additiveReflectedPath D t ω‖ ≤ C ω
  have hL := (Reflection.globalSolution (D ω)).lower_bound t
  have hU := (Reflection.globalSolution (D ω)).upper_bound t
  change (D ω).lower t ≤ additiveReflectedPath D t ω at hL
  change additiveReflectedPath D t ω ≤ (D ω).upper t at hU
  rw [(hwall ω).1] at hL
  rw [(hwall ω).2] at hU
  have hbound := hwallBound ω (min t T) (min_le_right _ _)
  simp only [Reflection.stoppedContinuous_apply] at hL hU
  rw [Real.norm_eq_abs]
  apply (abs_le.mpr ⟨?_, ?_⟩).trans hbound
  · have h := neg_abs_le (l ω (min t T))
    have hn := norm_nonneg (u ω (min t T))
    simp only [Real.norm_eq_abs] at hn hbound ⊢
    linarith
  · have h := le_abs_self (u ω (min t T))
    have hn := norm_nonneg (l ω (min t T))
    simp only [Real.norm_eq_abs] at hn hbound ⊢
    linarith


/-- Direct Picard-to-YW integration on any finite prefix. The actual
semimartingale continuation is constructed; deterministic path bounds are
claimed only through the prefix, as required by approximate YW comparison. -/
theorem exists_bounded_lipschitz_reflected_prefix_solution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (b σ : ℝ → ℝ) (Lb Lσ Cb Cσ : ℝ≥0)
    (hbL : LipschitzWith Lb b) (hσL : LipschitzWith Lσ σ)
    (hb : ∀ z, ‖b z‖ ≤ (Cb : ℝ)) (hσ : ∀ z, ‖σ z‖ ≤ (Cσ : ℝ))
    (ξ : Ω → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ) (hξ2 : MemLp ξ 2 P)
    (l u : Ω → C(ℝ≥0, ℝ))
    (hl : Adapted ℱ (fun t ω => l ω t)) (hu : Adapted ℱ (fun t ω => u ω t))
    (T : ℝ≥0) (hsep : ∀ ω t, t ≤ T → l ω t < u ω t)
    (hinitL : ∀ ω, l ω 0 ≤ ξ ω) (hinitU : ∀ ω, ξ ω ≤ u ω 0)
    (C : Ω → ℝ) (hC2 : MemLp C 2 P)
    (hwallBound : ∀ ω t, t ≤ T → ‖l ω t‖ + ‖u ω t‖ ≤ C ω) :
    ∃ S : ReflectedPrefixSolution P B hB ℱ hBa hind σ b l u (fun _ => T),
      (S.path 0 =ᵐ[P] ξ) ∧
      (∀ᵐ ω ∂P, ∀ t, t ≤ T → ‖S.path t ω‖ ≤ C ω) ∧
      (∀ ω t, ‖S.noise t ω‖ ≤ (Cσ : ℝ)) := by
  obtain ⟨S, hinit, hbound, hnoise⟩ :=
    exists_bounded_lipschitz_reflected_prefix_equation hB ℱ hBa hind hnull b σ Lb Lσ Cb Cσ
      hbL hσL hb hσ ξ hξa hξ2 l u hl hu T hsep hinitL hinitU C hC2 hwallBound
  refine ⟨S.toPrefixSolution, ?_, ?_, hnoise⟩
  · filter_upwards [S.auxiliaryPath_zero] with ω h
    exact h.trans (hinit ω)
  · filter_upwards [S.auxiliaryPath_prefix] with ω h t ht
    change ‖S.auxiliaryPath t ω‖ ≤ C ω
    rw [h t ht]
    exact hbound ω t

end InterlacingDiffusions.Stochastic
