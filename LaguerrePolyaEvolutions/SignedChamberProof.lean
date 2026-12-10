module

public import LaguerrePolyaEvolutions.SignedAveragedRegularity
public import LaguerrePolyaEvolutions.SignedBackwardItoInput
import LaguerrePolyaEvolutions.BackwardDuality

/-! Equation (42) of Assiotis–Li, arXiv:2611.08073v1. The averaged equation on the
original past event and an initial-size cutoff gives the backward expectation
on the supplied signed-dual law. Bounded convergence removes the initial cutoff. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology
open GLNSpde GLNSpde.Draft InterlacingDiffusions.Analysis

namespace LaguerrePolyaEvolutions

/-- The initial cutoff in the signed chamber calculation. -/
def signedInitialSizeCutoff {Ω : Type} (X : Ω → Path E) (K : ℕ) : Set Ω :=
  {ω | signedSize (X ω 0) ≤ (K : ℝ)}

/-- The signed moment input used by (48)–(49), on every finite horizon and every
initial cutoff. -/
def SignedProductHorizonEnvelopes (a b : ℝ) : Prop :=
  ∀ {Ω : Type} [m : MeasurableSpace Ω] (P : ProbabilityMeasure Ω) (F : Filtration Time m)
    (X : Ω → Path E), WeakSolution Subtype.val (signedDrift a b) QHP P F X →
    ∀ (H : Time) (K : ℕ),
      Nonempty (SignedHorizonSizeEnvelope (P : Measure Ω) (signedInitialSizeCutoff X K) X H)

private theorem signedEventProfile_backwards_fubini
    {Ω : Type} [MeasurableSpace Ω] {n : ℕ} (b : ℝ) (μ : PathLaw (Fin n → ℝ))
    (T r : Time) (P : Measure Ω) [IsFiniteMeasure P] (A : Set Ω)
    (X : Ω → Path E) (hX : Measurable X) :
    (∫ p, signedDualWeight b p T * signedEventProfile P A X r 0 (p T)
      ∂(μ : Measure (Path (Fin n → ℝ)))) =
      ∫ ω in A, signedDualAction b μ T (X ω r) ∂P := by
  have hXr : Measurable (fun ω => X ω r) := (ContinuousMap.measurable_eval r).comp hX
  have hbound : ∀ᵐ p ∂(μ : Measure (Path (Fin n → ℝ))), ∀ g : E,
      ‖signedDualWeight b p T * signedProductProbe g (p T)‖ ≤ 1 :=
    Eventually.of_forall fun p g => by
      rw [mul_comm]
      exact norm_signedDualAction_integrand_le_one b T g p
  have h := setIntegral_dual_expectation P (μ : Measure (Path (Fin n → ℝ))) A hXr
    (ContinuousMap.measurable_eval T) (continuous_signedDualWeight b T).measurable
    continuous_signedProductProbe_joint.measurable hbound
  simpa only [signedEventProfile, Real.toNNReal_zero, add_zero, signedDualAction,
    mul_comm (signedDualWeight b _ _)] using h

/-- The backward signed Itô theorem and product-space Fubini give the signed
chamber identity from the interior averaged jets and their forward equation. -/
theorem setIntegral_signedChamber_of_averagedJets
    {Ω : Type} [MeasurableSpace Ω] {n : ℕ} {a : ℝ} {ℓ : Fin (n + 1)}
    {u : Fin n → ℝ} {μ : PathLaw (Fin n → ℝ)} (hμ : SignedDualLawSpec a ℓ u μ)
    (b : ℝ) {r t : Time} (hrt : r ≤ t) (P : Measure Ω) [IsFiniteMeasure P] (A : Set Ω)
    (X : Ω → Path E) (hX : Measurable X)
    (Jr : C12JetsOn (Ioo (0 : ℝ) ((t - r : Time) : ℝ) ×ˢ signedDualChamber ℓ)
      (fun q v => (signedEventProfile P A X r q v).re))
    (Ji : C12JetsOn (Ioo (0 : ℝ) ((t - r : Time) : ℝ) ×ˢ signedDualChamber ℓ)
      (fun q v => (signedEventProfile P A X r q v).im))
    (hU : ContinuousOn (uncurry (signedEventProfile P A X r))
      (Icc (0 : ℝ) ((t - r : Time) : ℝ) ×ˢ signedDualChamber ℓ))
    (hPDE : ∀ q v, q ∈ Ioo (0 : ℝ) ((t - r : Time) : ℝ) → v ∈ signedDualChamber ℓ →
      (⟨Jr.time q v, Ji.time q v⟩ : ℂ) =
        signedDualGenerator a v
          (fun i => ⟨Jr.partial i q v, Ji.partial i q v⟩)
          (fun i => ⟨Jr.secondPartial i i q v, Ji.secondPartial i i q v⟩) +
          signedDualPotential b v * signedEventProfile P A X r q v) :
    (∫ ω in A, signedProductProbe (X ω t) u ∂P) =
      ∫ ω in A, signedDualAction b μ (t - r) (X ω r) ∂P := by
  have h := (hμ.backward_on_chamber b (t - r) Jr Ji hU
    (fun q v _ _ => norm_signedEventProfile_le P A X r q v) hPDE).2
  have ht : r + (t - r) = t := add_tsub_cancel_of_le hrt
  rw [show (∫ ω in A, signedProductProbe (X ω t) u ∂P) =
    signedEventProfile P A X r ((t - r : Time) : ℝ) u by
      simp only [signedEventProfile, Real.toNNReal_coe, ht], ← h]
  exact signedEventProfile_backwards_fubini b μ (t - r) r P A X hX

set_option maxSynthPendingDepth 4 in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- On an original measurable cutoff, the signed averaged equation yields the
weighted dual expectation for every original past event. -/
theorem setIntegral_signedChamber_on_initial_event {a b : ℝ}
    (hLM : SignedProductResidualLocalMartingale a b)
    {Ω : Type} [m : MeasurableSpace Ω] (P : ProbabilityMeasure Ω) (F : Filtration Time m)
    (X : Ω → Path E) (hX : WeakSolution Subtype.val (signedDrift a b) QHP P F X)
    {n : ℕ} (hn : 0 < n) {ℓ : Fin (n + 1)} {u : Fin n → ℝ} {μ : PathLaw (Fin n → ℝ)}
    (hμ : SignedDualLawSpec a ℓ u μ) {r t : Time} (hrt : r ≤ t)
    {A B : Set Ω} (hA : MeasurableSet[F r] A) (hB : MeasurableSet[F 0] B)
    (env : SignedHorizonSizeEnvelope (P : Measure Ω) B X t) :
    (∫ ω in A ∩ B, signedProductProbe (X ω t) u ∂(P : Measure Ω)) =
      ∫ ω in A ∩ B, signedDualAction b μ (t - r) (X ω r) ∂(P : Measure Ω) := by
  let T := t - r
  have hT : r + T = t := add_tsub_cancel_of_le hrt
  let env' : SignedHorizonSizeEnvelope (P : Measure Ω) B X (r + T) := hT.symm ▸ env
  let Jr := signedEventRealJets hLM P F X hX hn ℓ r T hA hB env'
  let Ji := signedEventImagJets hLM P F X hX hn ℓ r T hA hB env'
  apply setIntegral_signedChamber_of_averagedJets hμ b hrt (P : Measure Ω) (A ∩ B) X hX.2.1 Jr Ji
  · exact continuousOn_signedEventProfile (P : Measure Ω) A B X hX.2.1 r T ℓ env'
  · intro q v hq _
    exact signedEventJets_forwardEquation hLM P F X hX hn ℓ r T hA hB env' q hq.2.le v

/-- The original signed product local martingale and the cutoff moment
envelopes imply the signed chamber identity (42) for a supplied law family. -/
theorem signedChamberDuality_of_productResidualLocalMartingale {a b : ℝ} (L : SignedDualLawFamily a)
    (hLM : SignedProductResidualLocalMartingale a b) (hEnv : SignedProductHorizonEnvelopes a b) :
    SignedChamberDuality a b L := by
  intro Ω m P F X hX n hn ℓ u hu r t hrt A hA
  let μ := L.law hn ℓ u hu
  let B := signedInitialSizeCutoff X
  have hX0 : Measurable[F 0] (fun ω => X ω 0) := by
    rw [BorelSpace.measurable_eq (α := E)]
    exact hX.2.2.1 0
  have hB (K : ℕ) : MeasurableSet[F 0] (B K) :=
    measurableSet_le (measurable_signedSize.comp hX0) measurable_const
  have hexhaust : ∀ᵐ ω ∂(P : Measure Ω), ∀ᶠ K in atTop, ω ∈ B K := by
    apply Eventually.of_forall
    intro ω
    obtain ⟨K, hK⟩ := exists_nat_ge (signedSize (X ω 0))
    filter_upwards [eventually_ge_atTop K] with j hj
    exact hK.trans (Nat.cast_le.mpr hj)
  have hf : Measurable (fun ω => signedProductProbe (X ω t) u) :=
    (continuous_signedProductProbe u).measurable.comp ((ContinuousMap.measurable_eval t).comp hX.2.1)
  have hg : Measurable (fun ω => signedDualAction b μ (t - r) (X ω r)) :=
    (measurable_signedDualAction b μ (t - r)).comp ((ContinuousMap.measurable_eval r).comp hX.2.1)
  apply setIntegral_eq_of_cutoff_tests (P : Measure Ω) A (fun K => F.le 0 _ (hB K)) hexhaust hf hg
    (fun ω => norm_signedProductProbe_le_one (X ω t) u)
    (fun ω => norm_signedDualAction_le_one b μ (t - r) (X ω r))
  intro K
  obtain ⟨env⟩ := hEnv P F X hX t K
  exact setIntegral_signedChamber_on_initial_event hLM P F X hX hn
    (L.spec hn ℓ u hu) hrt hA (hB K) env

end LaguerrePolyaEvolutions
